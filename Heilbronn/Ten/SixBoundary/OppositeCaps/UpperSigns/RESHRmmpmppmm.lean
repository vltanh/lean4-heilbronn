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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RESHBoundsRmmpmp

/-! The scalar contradiction of the RE/SH route Rmmpmppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmpmppmm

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

def facts : List SFact := [Bracket.fact (9,3,6) true, Bracket.fact (8,9,6) false, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,9) true, Bracket.fact (6,2,8) true, Bracket.fact (3,7,9) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,4) true, Bracket.fact (6,0,8) true, Bracket.fact (3,7,5) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : BoundsRmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((335946814859/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-122229675663/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-61207803483/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-141763479/3150050000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((84591359207/6902500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((553119982439/13805000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-522443578729/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((7845571/125500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,7,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,2,8) true) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,4) true) :: (Bracket.fact (6,0,8) true) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (2,7,5) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 3, false, false⟩, ⟨3, .hull 5, .central false, .hull 4, false, true⟩, ⟨4, .central false, .hull 3, .hull 4, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨3, .hull 6, .central false, .hull 4, false, true⟩, ⟨6, .hull 5, .central true, .hull 3, false, true⟩]) ht8 (by rfl)
  let tb18 := (Bracket.fact (6,9,2) true) :: (Bracket.fact (6,9,0) true) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩]) ht16 (by rfl)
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
  have hf19 : SFact.Holds W (Bracket.fact (9,3,6) true) := by
    have hp : InTriangle (W 7) (W 3) (W 9) (W 1) := ⟨Bracket.read_sound (b := (3,9,7)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (9,1,7)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (1,3,7)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 3) (W 9) (W 1) := by
      intro hq
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (9,3,6) true
    change 0 < sarea (W 9) (W 3) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (9,3,6) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨169, false, (5893741286667/10040000000000)⟩, ⟨158, false, (52600782937/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (173091646807217/251000000000000)⟩, ⟨69, false, (23683761681/31500500000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (460531675513/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (356937257574347/2761000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (77908353192783/251000000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (122229675663/1000000000000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (75752365192783/251000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,9) true (5893741286667/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((5893741286667/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (52600782937/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((52600782937/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (43898356731/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((43898356731/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (539877/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((539877/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (49064331/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((49064331/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (539877/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((539877/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (6243328316693/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((6243328316693/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (173091646807217/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((173091646807217/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (23683761681/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((23683761681/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (52600782937/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((52600782937/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (52743206361/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52743206361/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (460531675513/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((460531675513/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (143931611/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((143931611/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (460123/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-460123/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (356937257574347/2761000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-356937257574347/2761000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (77908353192783/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-77908353192783/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (460123/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-460123/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (122229675663/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-122229675663/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (75752365192783/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-75752365192783/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,2,4,9⟩
def clause : Clause := [[(-1,[25, 459]), (1,[45, 259]), (-1,[59, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [[(-1,[12, 145]), (1,[14, 125]), (-1,[15, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 9 4 5 1 7
def clause : Clause := [[(-1,[145, 279]), (-1,[157, 249]), (-1,[147, 259]), (1,[457, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 4 1 6 8 9
def clause : Clause := [[(1,[168, 349]), (-1,[689, 134]), (-1,[189, 346]), (-1,[169, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 4 1 0 2 7 9
def clause : Clause := [[(1,[27, 149]), (-1,[279, 14]), (-1,[79, 124]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 1 0 3 7 9
def clause : Clause := [[(1,[37, 149]), (-1,[379, 14]), (-1,[79, 134]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(1,[257, 149]), (-1,[579, 124]), (-1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 6 0 2 5 9
def clause : Clause := [[(1,[25, 469]), (-1,[259, 46]), (-1,[59, 246]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 6 8 0 3 4 9
def clause : Clause := [[(-1,[34, 689]), (1,[349, 68]), (-1,[49, 368]), (-1,[39, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(-1,[134, 689]), (1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 7 9 2 4 5 1
def clause : Clause := [[(-1,[245, 179]), (-1,[145, 279]), (1,[125, 479]), (-1,[124, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (4,6,8,9)
def clause : Clause := [[(-1,[468]), (1,[489]), (-1,[469]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.supportPent (0,3,8,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.supportPent (5,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.supportPent (1,2,3,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.supportPent (8,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := earSupportTerms (0,1,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := earSupportTerms (0,7,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨3,0,6,8,9⟩
def clause : Clause := [[(1,[36, 389]), (-1,[38, 369]), (-1,[39, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨7,4,5,1,8⟩
def clause : Clause := [[(1,[457, 178]), (-1,[147, 578]), (-1,[478, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨9,0,2,3,7⟩
def clause : Clause := [[(1,[29, 379]), (-1,[39, 279]), (-1,[79, 239])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 4 1 2 3 6 9
def clause : Clause := [[(-1,[236, 149]), (-1,[369, 124]), (1,[269, 134]), (-1,[239, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 5 1 3 6 8 9
def clause : Clause := [[(-1,[368, 159]), (-1,[689, 135]), (-1,[389, 156]), (1,[369, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(-1,[35, 167]), (1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(-1,[34, 678]), (1,[347, 68]), (-1,[47, 368]), (-1,[37, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 6 8 3 4 1 7
def clause : Clause := [[(-1,[134, 678]), (-1,[147, 368]), (-1,[137, 468]), (1,[347, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.supportPent (9,6,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.supportPent (9,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.supportPent (0,3,8,6,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.supportPent (7,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨3,0,2,4,8⟩
def clause : Clause := [[(-1,[23, 348]), (-1,[34, 238]), (1,[38, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨3,1,6,8,9⟩
def clause : Clause := [[(1,[136, 389]), (-1,[138, 369]), (-1,[139, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨1,4,5,7,8⟩
def clause : Clause := [[(1,[145, 178]), (-1,[147, 158]), (-1,[148, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨7,0,2,4,9⟩
def clause : Clause := [[(1,[27, 479]), (-1,[47, 279]), (-1,[79, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨9,0,2,4,5⟩
def clause : Clause := [[(-1,[29, 459]), (1,[49, 259]), (-1,[59, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨9,0,2,7,8⟩
def clause : Clause := [[(1,[29, 789]), (-1,[79, 289]), (-1,[89, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 3 4 1 6 7 8
def clause : Clause := [[(-1,[167, 348]), (-1,[678, 134]), (-1,[178, 346]), (1,[168, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 3 7 0 2 4 6
def clause : Clause := [[(-1,[24, 367]), (-1,[246, 37]), (-1,[46, 237]), (1,[26, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 6 8 2 3 4 1
def clause : Clause := [[(-1,[234, 168]), (1,[134, 268]), (-1,[124, 368]), (-1,[123, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.supportPent (7,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 0 4 3 6 8 9
def clause : Clause := [[(-1,[368, 49]), (-1,[689, 34]), (-1,[389, 46]), (1,[369, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C87

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,3,8,6,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,2,3,6,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C34.terms (by simpa [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C35.terms (by
      have h := p.upper_area.1
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 1 4 8 3 false (38/125) (66/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,1,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 7 4 8 3 false (38/125) (66/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,7,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,7,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (7,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (7,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,6,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,3,8,6,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    signed_clause hs C87.terms (by simpa [C87.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [24, 64, 52], ⟨27, false, (387433/1000000)⟩⟩, ⟨.polynomial 1, [74, 65, 43], ⟨39, true, (308229/1000000)⟩⟩, ⟨.polynomial 2, [8, 39, 36], ⟨457, false, (353877/1000000)⟩⟩, ⟨.polynomial 3, [84, 72, 82, 77, 28], ⟨13, true, (54497/500000)⟩⟩, ⟨.polynomial 4, [85, 71, 80, 78, 24], ⟨25, true, (25939/125000)⟩⟩, ⟨.polynomial 5, [86, 51, 79, 66, 26], ⟨235, true, (62871/500000)⟩⟩, ⟨.polynomial 6, [1, 44, 73, 66, 25], ⟨259, true, (70391/500000)⟩⟩, ⟨.polynomial 7, [86, 47, 76, 66, 18], ⟨14, true, (91931/500000)⟩⟩]
def state0 : List Endpoint := [⟨14, true, (91931/500000)⟩, ⟨259, true, (70391/500000)⟩, ⟨235, true, (62871/500000)⟩, ⟨25, true, (25939/125000)⟩, ⟨13, true, (54497/500000)⟩, ⟨457, false, (353877/1000000)⟩, ⟨39, true, (308229/1000000)⟩, ⟨27, false, (387433/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [67, 42, 64, 45, 14], ⟨127, true, (13273/100000)⟩⟩, ⟨.polynomial 9, [60, 43, 56, 46, 15], ⟨137, true, (170503/1000000)⟩⟩, ⟨.polynomial 10, [50, 62, 44, 67, 47, 3, 20], ⟨457, true, (57249/500000)⟩⟩, ⟨.polynomial 11, [39, 62, 40, 61, 42, 59, 19], ⟨168, true, (22917/200000)⟩⟩, ⟨.polynomial 12, [64, 4, 76, 71, 88, 49, 15], ⟨27, true, (79497/500000)⟩⟩, ⟨.polynomial 13, [55, 5, 77, 64, 11, 50, 16], ⟨37, true, (164029/1000000)⟩⟩, ⟨.polynomial 14, [46, 73, 66, 54, 7, 51, 17], ⟨257, true, (151573/1000000)⟩⟩, ⟨.polynomial 15, [8, 86, 82, 73, 91, 54, 40], ⟨469, true, (94183/1000000)⟩⟩]
def state1 : List Endpoint := [⟨469, true, (94183/1000000)⟩, ⟨257, true, (151573/1000000)⟩, ⟨37, true, (164029/1000000)⟩, ⟨27, true, (79497/500000)⟩, ⟨168, true, (22917/200000)⟩, ⟨457, true, (57249/500000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨127, true, (13273/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [63, 87, 85, 66, 12, 55, 38], ⟨146, true, (12171/125000)⟩⟩, ⟨.polynomial 17, [92, 45, 87, 61, 15, 53, 25], ⟨68, true, (12507/125000)⟩⟩, ⟨.polynomial 18, [69, 46, 63, 2, 66, 49, 22], ⟨369, true, (102919/1000000)⟩⟩, ⟨.polynomial 19, [100, 51, 13, 83, 93, 71, 44], ⟨379, true, (100873/1000000)⟩⟩, ⟨.polynomial 20, [80, 50, 60, 72, 79, 52, 31], ⟨479, true, (11281/100000)⟩⟩, ⟨.polynomial 21, [8, 85, 73], ⟨29, true, (172497/500000)⟩⟩, ⟨.polynomial 22, [8, 86, 2], ⟨39, true, (178951/500000)⟩⟩, ⟨.polynomial 23, [94, 5, 59], ⟨48, true, (35757/125000)⟩⟩]
def state2 : List Endpoint := [⟨48, true, (35757/125000)⟩, ⟨39, true, (178951/500000)⟩, ⟨29, true, (172497/500000)⟩, ⟨479, true, (11281/100000)⟩, ⟨379, true, (100873/1000000)⟩, ⟨369, true, (102919/1000000)⟩, ⟨68, true, (12507/125000)⟩, ⟨146, true, (12171/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [9, 15, 58], ⟨125, true, (377303/1000000)⟩⟩, ⟨.polynomial 25, [16, 77, 55], ⟨129, true, (31873/100000)⟩⟩, ⟨.polynomial 26, [15, 63, 60], ⟨145, true, (150249/500000)⟩⟩, ⟨.polynomial 27, [64, 6, 57], ⟨149, true, (29881/100000)⟩⟩, ⟨.polynomial 28, [64, 12, 56], ⟨489, true, (280183/1000000)⟩⟩, ⟨.polynomial 29, [5, 55], ⟨248, true, (18623/200000)⟩⟩, ⟨.polynomial 30, [7, 45], ⟨36, true, (47431/500000)⟩⟩, ⟨.polynomial 31, [91, 36], ⟨258, true, (172377/1000000)⟩⟩]
def state3 : List Endpoint := [⟨258, true, (172377/1000000)⟩, ⟨36, true, (47431/500000)⟩, ⟨248, true, (18623/200000)⟩, ⟨489, true, (280183/1000000)⟩, ⟨149, true, (29881/100000)⟩, ⟨145, true, (150249/500000)⟩, ⟨129, true, (31873/100000)⟩, ⟨125, true, (377303/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [6, 32], ⟨126, true, (135833/1000000)⟩⟩, ⟨.polynomial 33, [68, 38], ⟨578, true, (172377/1000000)⟩⟩, ⟨.polynomial 34, [103], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 35, [8], ⟨134, false, (349751/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,3, true⟩, [62, 94, 107, 114, 117, 59], ⟨36, false, (295523/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [63, 95, 108, 115, 104, 30, 75], ⟨569, true, (124509/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,4, true⟩, [62, 90, 102, 25, 118, 55], ⟨47, false, (103771/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,4, true⟩, [63, 91, 103, 26, 65, 51], ⟨247, false, (352049/500000)⟩⟩]
def state4 : List Endpoint := [⟨247, false, (352049/500000)⟩, ⟨47, false, (103771/200000)⟩, ⟨569, true, (124509/1000000)⟩, ⟨36, false, (295523/500000)⟩, ⟨134, false, (349751/500000)⟩, ⟨13, true, (279/1000)⟩, ⟨578, true, (172377/1000000)⟩, ⟨126, true, (135833/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [63, 90, 111, 9, 109, 87, 13], ⟨156, true, (309679/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [64, 91, 112, 10, 107, 31, 78], ⟨167, true, (50861/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [58, 76, 108, 110, 122, 102, 101], ⟨247, true, (152261/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [59, 77, 109, 111, 121, 98, 10], ⟨267, true, (19807/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [60, 78, 110, 112, 115, 83, 27], ⟨467, true, (18723/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [59, 84, 100, 103, 97, 24, 77], ⟨679, true, (95671/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [6, 1, 2, 104, 45, 7], ⟨67, false, (8657/20000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [57, 77, 99, 38, 107, 20, 85], ⟨457, true, (39369/250000)⟩⟩]
def state5 : List Endpoint := [⟨457, true, (39369/250000)⟩, ⟨67, false, (8657/20000)⟩, ⟨679, true, (95671/1000000)⟩, ⟨467, true, (18723/200000)⟩, ⟨267, true, (19807/200000)⟩, ⟨247, true, (152261/500000)⟩, ⟨167, true, (50861/500000)⟩, ⟨156, true, (309679/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨457, true, (39369/250000)⟩, ⟨67, false, (8657/20000)⟩, ⟨679, true, (95671/1000000)⟩, ⟨467, true, (18723/200000)⟩, ⟨247, true, (152261/500000)⟩, ⟨167, true, (50861/500000)⟩, ⟨156, true, (309679/1000000)⟩, ⟨569, true, (124509/1000000)⟩, ⟨36, false, (295523/500000)⟩, ⟨134, false, (349751/500000)⟩, ⟨13, true, (279/1000)⟩, ⟨578, true, (172377/1000000)⟩, ⟨258, true, (172377/1000000)⟩, ⟨248, true, (18623/200000)⟩, ⟨489, true, (280183/1000000)⟩, ⟨149, true, (29881/100000)⟩, ⟨129, true, (31873/100000)⟩, ⟨125, true, (377303/1000000)⟩, ⟨29, true, (172497/500000)⟩, ⟨479, true, (11281/100000)⟩, ⟨379, true, (100873/1000000)⟩, ⟨369, true, (102919/1000000)⟩, ⟨146, true, (12171/125000)⟩, ⟨469, true, (94183/1000000)⟩, ⟨257, true, (151573/1000000)⟩, ⟨168, true, (22917/200000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨127, true, (13273/100000)⟩, ⟨235, true, (62871/500000)⟩, ⟨457, false, (353877/1000000)⟩, ⟨27, false, (387433/1000000)⟩, ⟨158, false, (52600782937/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (173091646807217/251000000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (460531675513/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (356937257574347/2761000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (75752365192783/251000000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 5, 6, 7, 10, 11, 12, 13, 14, 16, 18, 19, 20, 22, 23, 26, 27, 28, 29, 31, 32, 33, 36, 38, 39, 42, 45, 47, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 78, 80, 81, 82, 84, 85, 86, 87, 89, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 122, 123, 125, 127, 128, 129] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [39, 56, 73, 27, 76, 6, 7], ⟨567, true, (2123/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 6,8, true⟩, [40, 57, 74, 28, 75, 26, 56], ⟨678, true, (12067/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [38, 61, 63, 2, 94, 93, 12], ⟨37, true, (81527/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [39, 62, 64, 3, 85, 31, 84], ⟨237, true, (1233/12500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, true⟩, [40, 63, 65, 4, 47, 46], ⟨247, false, (138663/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [41, 64, 66, 5, 83, 22], ⟨127, true, (2254/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [42, 65, 67, 6, 19, 18, 81], ⟨278, true, (117317/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [43, 66, 68, 7, 45, 16], ⟨347, false, (67441/125000)⟩⟩]
def state6 : List Endpoint := [⟨347, false, (67441/125000)⟩, ⟨278, true, (117317/1000000)⟩, ⟨127, true, (2254/15625)⟩, ⟨247, false, (138663/200000)⟩, ⟨237, true, (1233/12500)⟩, ⟨37, true, (81527/250000)⟩, ⟨678, true, (12067/125000)⟩, ⟨567, true, (2123/15625)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [44, 67, 69, 8, 43, 42], ⟨478, false, (560913/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [42, 65, 28, 70, 104, 103, 27], ⟨27, true, (168449/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [1, 8, 70, 13, 102, 7, 100], ⟨36, true, (33517/200000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [2, 9, 71, 14, 93, 7, 91], ⟨236, true, (18787/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 0,2, false⟩, [44, 67, 35, 72, 107, 105, 30], ⟨26, true, (75729/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,1, true⟩, [45, 68, 36, 73, 91, 88, 29], ⟨126, true, (198721/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,7, true⟩, [46, 69, 37, 74, 18, 7, 87], ⟨267, true, (62259/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [47, 70, 38, 75, 85, 80, 35], ⟨367, true, (29719/250000)⟩⟩]
def state7 : List Endpoint := [⟨367, true, (29719/250000)⟩, ⟨267, true, (62259/500000)⟩, ⟨126, true, (198721/1000000)⟩, ⟨26, true, (75729/500000)⟩, ⟨236, true, (18787/200000)⟩, ⟨36, true, (33517/200000)⟩, ⟨27, true, (168449/1000000)⟩, ⟨478, false, (560913/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 36, [26, 65], ⟨18, true, (89717/500000)⟩⟩, ⟨.polynomial 37, [14, 66], ⟨78, true, (209731/1000000)⟩⟩, ⟨.polynomial 38, [5, 107, 95], ⟨24, true, (168729/500000)⟩⟩, ⟨.polynomial 0, [9, 102, 92], ⟨29, true, (354449/1000000)⟩⟩, ⟨.polynomial 39, [9, 109, 91], ⟨34, true, (70717/200000)⟩⟩, ⟨.polynomial 1, [18, 104, 41], ⟨39, true, (519981/1000000)⟩⟩, ⟨.polynomial 40, [4, 105, 76], ⟨89, true, (395731/1000000)⟩⟩, ⟨.polynomial 41, [100, 8, 26], ⟨247, true, (311133/1000000)⟩⟩]
def state8 : List Endpoint := [⟨247, true, (311133/1000000)⟩, ⟨89, true, (395731/1000000)⟩, ⟨39, true, (519981/1000000)⟩, ⟨34, true, (70717/200000)⟩, ⟨29, true, (354449/1000000)⟩, ⟨24, true, (168729/500000)⟩, ⟨78, true, (209731/1000000)⟩, ⟨18, true, (89717/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 42, [48, 18, 83], ⟨125, true, (388829/1000000)⟩⟩, ⟨.polynomial 43, [96, 9, 28], ⟨347, true, (305491/1000000)⟩⟩, ⟨.polynomial 2, [26, 87, 85], ⟨145, true, (85869/250000)⟩⟩, ⟨.polynomial 44, [30, 87, 25], ⟨478, true, (283151/1000000)⟩⟩, ⟨.polynomial 45, [87, 27, 33], ⟨156, true, (165297/500000)⟩⟩, ⟨.polynomial 4, [125, 115, 9, 120, 77], ⟨25, true, (255247/1000000)⟩⟩, ⟨.polynomial 46, [126, 98, 40, 58, 80], ⟨123, true, (3849/40000)⟩⟩, ⟨.polynomial 47, [127, 95, 9, 111, 80], ⟨239, true, (24757/200000)⟩⟩]
def state9 : List Endpoint := [⟨239, true, (24757/200000)⟩, ⟨123, true, (3849/40000)⟩, ⟨25, true, (255247/1000000)⟩, ⟨156, true, (165297/500000)⟩, ⟨478, true, (283151/1000000)⟩, ⟨145, true, (85869/250000)⟩, ⟨347, true, (305491/1000000)⟩, ⟨125, true, (388829/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 48, [122, 53, 10, 98, 40], ⟨389, true, (24503/250000)⟩⟩, ⟨.polynomial 6, [3, 95, 119, 112, 80], ⟨259, true, (29443/200000)⟩⟩, ⟨.polynomial 49, [44, 7, 122, 106, 71], ⟨14, true, (63949/250000)⟩⟩, ⟨.polynomial 8, [113, 94, 10, 96, 71], ⟨127, true, (146241/1000000)⟩⟩, ⟨.polynomial 50, [97, 47, 8, 95, 65], ⟨178, true, (59857/500000)⟩⟩, ⟨.polynomial 51, [15, 110, 120, 5, 88], ⟨379, true, (52203/500000)⟩⟩, ⟨.polynomial 52, [124, 52, 15, 100, 83], ⟨589, true, (68853/500000)⟩⟩, ⟨.polynomial 12, [112, 4, 122, 117, 19, 100, 72], ⟨27, true, (184383/1000000)⟩⟩]
def state10 : List Endpoint := [⟨27, true, (184383/1000000)⟩, ⟨589, true, (68853/500000)⟩, ⟨379, true, (52203/500000)⟩, ⟨178, true, (59857/500000)⟩, ⟨127, true, (146241/1000000)⟩, ⟨14, true, (63949/250000)⟩, ⟨259, true, (29443/200000)⟩, ⟨389, true, (24503/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨27, true, (184383/1000000)⟩, ⟨589, true, (68853/500000)⟩, ⟨379, true, (52203/500000)⟩, ⟨178, true, (59857/500000)⟩, ⟨127, true, (146241/1000000)⟩, ⟨14, true, (63949/250000)⟩, ⟨259, true, (29443/200000)⟩, ⟨389, true, (24503/250000)⟩, ⟨239, true, (24757/200000)⟩, ⟨123, true, (3849/40000)⟩, ⟨156, true, (165297/500000)⟩, ⟨145, true, (85869/250000)⟩, ⟨347, true, (305491/1000000)⟩, ⟨247, true, (311133/1000000)⟩, ⟨89, true, (395731/1000000)⟩, ⟨34, true, (70717/200000)⟩, ⟨29, true, (354449/1000000)⟩, ⟨24, true, (168729/500000)⟩, ⟨18, true, (89717/500000)⟩, ⟨367, true, (29719/250000)⟩, ⟨267, true, (62259/500000)⟩, ⟨126, true, (198721/1000000)⟩, ⟨26, true, (75729/500000)⟩, ⟨236, true, (18787/200000)⟩, ⟨478, false, (560913/1000000)⟩, ⟨347, false, (67441/125000)⟩, ⟨247, false, (138663/200000)⟩, ⟨37, true, (81527/250000)⟩, ⟨678, true, (12067/125000)⟩, ⟨567, true, (2123/15625)⟩, ⟨457, true, (39369/250000)⟩, ⟨67, false, (8657/20000)⟩, ⟨679, true, (95671/1000000)⟩, ⟨167, true, (50861/500000)⟩, ⟨134, false, (349751/500000)⟩, ⟨13, true, (279/1000)⟩, ⟨578, true, (172377/1000000)⟩, ⟨258, true, (172377/1000000)⟩, ⟨149, true, (29881/100000)⟩, ⟨369, true, (102919/1000000)⟩, ⟨146, true, (12171/125000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨27, false, (387433/1000000)⟩, ⟨158, false, (52600782937/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (173091646807217/251000000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (460531675513/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 16, 17, 19, 20, 21, 23, 24, 25, 26, 27, 28, 31, 32, 35, 37, 38, 39, 40, 41, 42, 45, 49, 50, 51, 52, 55, 61, 62, 66, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 106, 107, 108, 109, 111, 112, 113, 114, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 133, 134, 136] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 53, [23, 38, 39, 82, 8, 40, 34], ⟨269, true, (25011/200000)⟩⟩, ⟨.polynomial 14, [66, 83, 79, 12, 7, 70, 46], ⟨257, true, (40947/250000)⟩⟩, ⟨.polynomial 15, [8, 94, 91, 83, 18, 73, 62], ⟨469, true, (105219/1000000)⟩⟩, ⟨.polynomial 16, [77, 95, 94, 79, 38, 74, 61], ⟨146, true, (57703/500000)⟩⟩, ⟨.polynomial 54, [98, 73, 95, 16, 39, 34, 51], ⟨47, true, (203569/1000000)⟩⟩, ⟨.polynomial 55, [77, 71, 68, 79, 12, 15, 48], ⟨369, true, (54083/500000)⟩⟩, ⟨.polynomial 56, [100, 39, 97, 25, 41, 35, 53], ⟨67, true, (142561/1000000)⟩⟩, ⟨.polynomial 57, [22, 35, 2, 79, 34, 75, 32], ⟨68, true, (154567/1000000)⟩⟩]
def state11 : List Endpoint := [⟨68, true, (154567/1000000)⟩, ⟨67, true, (142561/1000000)⟩, ⟨369, true, (54083/500000)⟩, ⟨47, true, (203569/1000000)⟩, ⟨146, true, (57703/500000)⟩, ⟨469, true, (105219/1000000)⟩, ⟨257, true, (40947/250000)⟩, ⟨269, true, (25011/200000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 58, [85, 36, 77, 80, 49, 76, 33], ⟨168, true, (127749/1000000)⟩⟩, ⟨.polynomial 20, [92, 73, 20, 87, 91, 74, 59], ⟨479, true, (59977/500000)⟩⟩, ⟨.polynomial 21, [10, 96, 88], ⟨29, true, (370383/1000000)⟩⟩, ⟨.polynomial 22, [38, 97, 13], ⟨39, true, (261757/500000)⟩⟩, ⟨.polynomial 23, [104, 4, 80], ⟨48, true, (340567/1000000)⟩⟩, ⟨.polynomial 59, [8, 99, 3], ⟨49, true, (416523/1000000)⟩⟩, ⟨.polynomial 60, [7, 100, 46], ⟨69, true, (10351/31250)⟩⟩, ⟨.polynomial 61, [96, 14, 12], ⟨249, true, (161637/500000)⟩⟩]
def state12 : List Endpoint := [⟨249, true, (161637/500000)⟩, ⟨69, true, (10351/31250)⟩, ⟨49, true, (416523/1000000)⟩, ⟨48, true, (340567/1000000)⟩, ⟨39, true, (261757/500000)⟩, ⟨29, true, (370383/1000000)⟩, ⟨479, true, (59977/500000)⟩, ⟨168, true, (127749/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 24, [14, 20, 83], ⟨125, true, (403029/1000000)⟩⟩, ⟨.polynomial 62, [13, 85, 8], ⟨148, true, (67231/200000)⟩⟩, ⟨.polynomial 63, [85, 54, 21], ⟨158, true, (385091/1000000)⟩⟩, ⟨.polynomial 64, [4, 78], ⟨269, true, (145563/1000000)⟩⟩, ⟨.polynomial 65, [34, 79], ⟨289, true, (173907/1000000)⟩⟩, ⟨.polynomial 66, [48, 52], ⟨36, true, (301/1600)⟩⟩, ⟨.polynomial 67, [35, 46], ⟨278, true, (70269/500000)⟩⟩, ⟨.polynomial 35, [34], ⟨134, false, (164131/250000)⟩⟩]
def state13 : List Endpoint := [⟨134, false, (164131/250000)⟩, ⟨278, true, (70269/500000)⟩, ⟨36, true, (301/1600)⟩, ⟨289, true, (173907/1000000)⟩, ⟨269, true, (145563/1000000)⟩, ⟨158, true, (385091/1000000)⟩, ⟨148, true, (67231/200000)⟩, ⟨125, true, (403029/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [85, 105, 116, 46, 59, 33, 0], ⟨136, false, (17159/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [86, 106, 117, 47, 114, 31, 95], ⟨569, true, (1959/15625)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,4, true⟩, [85, 104, 112, 26, 43, 81], ⟨47, false, (254687/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,8, false⟩, [86, 105, 113, 27, 120, 111, 34], ⟨378, true, (94611/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [87, 106, 114, 28, 16, 36], ⟨379, true, (104979/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [88, 107, 115, 29, 15, 13], ⟨479, true, (119981/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [89, 108, 116, 30, 22, 109, 93], ⟨678, true, (20597/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [85, 98, 119, 121, 48, 114, 113], ⟨247, true, (312759/1000000)⟩⟩]
def state14 : List Endpoint := [⟨247, true, (312759/1000000)⟩, ⟨678, true, (20597/200000)⟩, ⟨479, true, (119981/1000000)⟩, ⟨379, true, (104979/1000000)⟩, ⟨378, true, (94611/1000000)⟩, ⟨47, false, (254687/500000)⟩, ⟨569, true, (1959/15625)⟩, ⟨136, false, (17159/40000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨247, true, (312759/1000000)⟩, ⟨678, true, (20597/200000)⟩, ⟨479, true, (119981/1000000)⟩, ⟨379, true, (104979/1000000)⟩, ⟨378, true, (94611/1000000)⟩, ⟨47, false, (254687/500000)⟩, ⟨569, true, (1959/15625)⟩, ⟨136, false, (17159/40000)⟩, ⟨134, false, (164131/250000)⟩, ⟨278, true, (70269/500000)⟩, ⟨36, true, (301/1600)⟩, ⟨289, true, (173907/1000000)⟩, ⟨269, true, (145563/1000000)⟩, ⟨158, true, (385091/1000000)⟩, ⟨148, true, (67231/200000)⟩, ⟨125, true, (403029/1000000)⟩, ⟨69, true, (10351/31250)⟩, ⟨48, true, (340567/1000000)⟩, ⟨29, true, (370383/1000000)⟩, ⟨369, true, (54083/500000)⟩, ⟨47, true, (203569/1000000)⟩, ⟨146, true, (57703/500000)⟩, ⟨469, true, (105219/1000000)⟩, ⟨257, true, (40947/250000)⟩, ⟨589, true, (68853/500000)⟩, ⟨127, true, (146241/1000000)⟩, ⟨14, true, (63949/250000)⟩, ⟨389, true, (24503/250000)⟩, ⟨239, true, (24757/200000)⟩, ⟨123, true, (3849/40000)⟩, ⟨156, true, (165297/500000)⟩, ⟨145, true, (85869/250000)⟩, ⟨347, true, (305491/1000000)⟩, ⟨89, true, (395731/1000000)⟩, ⟨34, true, (70717/200000)⟩, ⟨24, true, (168729/500000)⟩, ⟨18, true, (89717/500000)⟩, ⟨367, true, (29719/250000)⟩, ⟨267, true, (62259/500000)⟩, ⟨126, true, (198721/1000000)⟩, ⟨347, false, (67441/125000)⟩, ⟨247, false, (138663/200000)⟩, ⟨167, true, (50861/500000)⟩, ⟨13, true, (279/1000)⟩, ⟨258, true, (172377/1000000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨27, false, (387433/1000000)⟩, ⟨158, false, (52600782937/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (173091646807217/251000000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (460531675513/1000000000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 26, 27, 28, 29, 30, 33, 36, 37, 39, 40, 41, 42, 43, 44, 46, 47, 49, 50, 51, 52, 53, 57, 58, 65, 67, 69, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [57, 69, 88, 90, 92, 73, 21], ⟨467, true, (96157/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [57, 74, 81, 82, 80, 3, 68], ⟨679, true, (48319/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [57, 23, 41, 83, 55, 51], ⟨169, false, (250537/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [44, 2, 41, 84, 49, 8], ⟨67, false, (53017/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [58, 26, 16, 85, 88, 80, 31], ⟨368, true, (93531/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [58, 71, 84, 30, 88, 36, 77], ⟨457, true, (82259/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [59, 72, 85, 31, 86, 36, 12], ⟨567, true, (8767/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [60, 73, 86, 32, 51, 20, 31], ⟨578, true, (91961/500000)⟩⟩]
def state15 : List Endpoint := [⟨578, true, (91961/500000)⟩, ⟨567, true, (8767/62500)⟩, ⟨457, true, (82259/500000)⟩, ⟨368, true, (93531/1000000)⟩, ⟨67, false, (53017/125000)⟩, ⟨169, false, (250537/500000)⟩, ⟨679, true, (48319/500000)⟩, ⟨467, true, (96157/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [48, 7, 45, 85, 51, 34, 96], ⟨16, true, (162019/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [59, 78, 80, 3, 43, 103, 52], ⟨37, true, (335029/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [60, 79, 81, 4, 92, 25], ⟨127, true, (148687/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [61, 80, 82, 5, 63, 19], ⟨347, false, (127839/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [62, 81, 83, 6, 26, 25], ⟨178, true, (62121/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [62, 79, 15, 84, 105, 4, 29], ⟨67, true, (2334/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [63, 80, 16, 85, 31, 50, 47], ⟨78, true, (4889/20000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 0,2, false⟩, [63, 80, 37, 85, 50, 110, 33], ⟨26, true, (162649/1000000)⟩⟩]
def state16 : List Endpoint := [⟨26, true, (162649/1000000)⟩, ⟨78, true, (4889/20000)⟩, ⟨67, true, (2334/15625)⟩, ⟨178, true, (62121/500000)⟩, ⟨347, false, (127839/250000)⟩, ⟨127, true, (148687/1000000)⟩, ⟨37, true, (335029/1000000)⟩, ⟨16, true, (162019/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,9,8), 6, 2,3, false⟩, [64, 81, 38, 86, 101, 100, 44], ⟨236, true, (24277/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,7, true⟩, [65, 82, 39, 87, 17, 26, 96], ⟨267, true, (129509/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [66, 83, 40, 88, 50, 22, 21], ⟨367, true, (6207/50000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [16, 17, 85, 61, 48, 2, 47], ⟨237, true, (101983/1000000)⟩⟩, ⟨.polynomial 38, [4, 112, 101], ⟨24, true, (348649/1000000)⟩⟩, ⟨.polynomial 39, [31, 113, 98], ⟨34, true, (2993/8000)⟩⟩, ⟨.polynomial 1, [12, 108, 25], ⟨39, true, (33313/62500)⟩⟩, ⟨.polynomial 68, [9, 109, 21], ⟨69, true, (169507/500000)⟩⟩]
def state17 : List Endpoint := [⟨69, true, (169507/500000)⟩, ⟨39, true, (33313/62500)⟩, ⟨34, true, (2993/8000)⟩, ⟨24, true, (348649/1000000)⟩, ⟨237, true, (101983/1000000)⟩, ⟨367, true, (6207/50000)⟩, ⟨267, true, (129509/1000000)⟩, ⟨236, true, (24277/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨69, true, (169507/500000)⟩, ⟨39, true, (33313/62500)⟩, ⟨34, true, (2993/8000)⟩, ⟨24, true, (348649/1000000)⟩, ⟨237, true, (101983/1000000)⟩, ⟨367, true, (6207/50000)⟩, ⟨267, true, (129509/1000000)⟩, ⟨78, true, (4889/20000)⟩, ⟨178, true, (62121/500000)⟩, ⟨347, false, (127839/250000)⟩, ⟨127, true, (148687/1000000)⟩, ⟨37, true, (335029/1000000)⟩, ⟨578, true, (91961/500000)⟩, ⟨567, true, (8767/62500)⟩, ⟨457, true, (82259/500000)⟩, ⟨368, true, (93531/1000000)⟩, ⟨67, false, (53017/125000)⟩, ⟨467, true, (96157/1000000)⟩, ⟨678, true, (20597/200000)⟩, ⟨379, true, (104979/1000000)⟩, ⟨136, false, (17159/40000)⟩, ⟨134, false, (164131/250000)⟩, ⟨289, true, (173907/1000000)⟩, ⟨269, true, (145563/1000000)⟩, ⟨148, true, (67231/200000)⟩, ⟨29, true, (370383/1000000)⟩, ⟨369, true, (54083/500000)⟩, ⟨47, true, (203569/1000000)⟩, ⟨146, true, (57703/500000)⟩, ⟨469, true, (105219/1000000)⟩, ⟨257, true, (40947/250000)⟩, ⟨389, true, (24503/250000)⟩, ⟨123, true, (3849/40000)⟩, ⟨18, true, (89717/500000)⟩, ⟨247, false, (138663/200000)⟩, ⟨167, true, (50861/500000)⟩, ⟨13, true, (279/1000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨27, false, (387433/1000000)⟩, ⟨158, false, (52600782937/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (173091646807217/251000000000000)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (460531675513/1000000000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 23, 25, 27, 31, 32, 35, 36, 38, 42, 43, 44, 45, 46, 47, 51, 53, 60, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 115, 116, 117, 118, 120, 121] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 40, [7, 75, 54], ⟨89, true, (8609/20000)⟩⟩, ⟨.polynomial 41, [72, 7, 18], ⟨247, true, (159333/500000)⟩⟩, ⟨.polynomial 69, [73, 25, 31], ⟨249, true, (171891/500000)⟩⟩, ⟨.polynomial 42, [33, 13, 62], ⟨125, true, (16219/40000)⟩⟩, ⟨.polynomial 43, [71, 9, 21], ⟨347, true, (313297/1000000)⟩⟩, ⟨.polynomial 70, [42, 24, 61], ⟨139, true, (184241/500000)⟩⟩, ⟨.polynomial 2, [20, 67, 65], ⟨145, true, (175259/500000)⟩⟩, ⟨.polynomial 45, [66, 20, 42], ⟨156, true, (167497/500000)⟩⟩]
def state18 : List Endpoint := [⟨156, true, (167497/500000)⟩, ⟨145, true, (175259/500000)⟩, ⟨139, true, (184241/500000)⟩, ⟨347, true, (313297/1000000)⟩, ⟨125, true, (16219/40000)⟩, ⟨249, true, (171891/500000)⟩, ⟨247, true, (159333/500000)⟩, ⟨89, true, (8609/20000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 71, [67, 20, 16], ⟨158, true, (100291/250000)⟩⟩, ⟨.polynomial 72, [93, 75, 11, 83, 59], ⟨234, true, (94331/1000000)⟩⟩, ⟨.polynomial 47, [94, 41, 11, 84, 60], ⟨239, true, (31857/250000)⟩⟩, ⟨.polynomial 73, [75, 37, 5, 26, 31], ⟨389, true, (103791/1000000)⟩⟩, ⟨.polynomial 49, [48, 5, 91, 80, 55], ⟨14, true, (129019/500000)⟩⟩, ⟨.polynomial 8, [85, 72, 9, 74, 55], ⟨127, true, (149109/1000000)⟩⟩, ⟨.polynomial 74, [75, 5, 38, 73, 56], ⟨178, true, (127011/1000000)⟩⟩, ⟨.polynomial 75, [42, 84, 90, 13, 53], ⟨479, true, (62679/500000)⟩⟩]
def state19 : List Endpoint := [⟨479, true, (62679/500000)⟩, ⟨178, true, (127011/1000000)⟩, ⟨127, true, (149109/1000000)⟩, ⟨14, true, (129019/500000)⟩, ⟨389, true, (103791/1000000)⟩, ⟨239, true, (31857/250000)⟩, ⟨234, true, (94331/1000000)⟩, ⟨158, true, (100291/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 51, [17, 85, 91, 5, 67], ⟨379, true, (10711/100000)⟩⟩, ⟨.polynomial 76, [42, 79, 95, 14, 65], ⟨259, true, (31227/200000)⟩⟩, ⟨.polynomial 77, [93, 40, 17, 87, 69], ⟨789, true, (19603/200000)⟩⟩, ⟨.polynomial 78, [54, 85, 37, 87, 4, 86, 28], ⟨168, true, (67133/500000)⟩⟩, ⟨.polynomial 79, [23, 25, 91, 31, 100, 24, 29], ⟨26, true, (164119/1000000)⟩⟩, ⟨.polynomial 12, [90, 8, 96, 93, 46, 82, 62], ⟨27, true, (93757/500000)⟩⟩, ⟨.polynomial 14, [79, 94, 91, 15, 4, 83, 63], ⟨257, true, (83269/500000)⟩⟩, ⟨.polynomial 15, [5, 103, 101, 94, 48, 86, 75], ⟨469, true, (108569/1000000)⟩⟩]
def state20 : List Endpoint := [⟨469, true, (108569/1000000)⟩, ⟨257, true, (83269/500000)⟩, ⟨27, true, (93757/500000)⟩, ⟨26, true, (164119/1000000)⟩, ⟨168, true, (67133/500000)⟩, ⟨789, true, (19603/200000)⟩, ⟨259, true, (31227/200000)⟩, ⟨379, true, (10711/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 54, [106, 85, 103, 19, 60, 38, 67], ⟨47, true, (41659/200000)⟩⟩, ⟨.polynomial 55, [40, 83, 80, 90, 13, 17, 64], ⟨369, true, (111061/1000000)⟩⟩, ⟨.polynomial 57, [28, 44, 1, 41, 37, 86, 35], ⟨68, true, (174377/1000000)⟩⟩, ⟨.polynomial 80, [17, 7, 99, 42, 59, 87, 48], ⟨268, true, (98473/1000000)⟩⟩, ⟨.polynomial 58, [96, 46, 89, 43, 65, 88, 37], ⟨168, true, (70343/500000)⟩⟩, ⟨.polynomial 81, [8, 109, 100], ⟨24, true, (350119/1000000)⟩⟩, ⟨.polynomial 21, [8, 105, 99], ⟨29, true, (186757/500000)⟩⟩, ⟨.polynomial 22, [42, 106, 14], ⟨39, true, (535139/1000000)⟩⟩]
def state21 : List Endpoint := [⟨39, true, (535139/1000000)⟩, ⟨29, true, (186757/500000)⟩, ⟨24, true, (350119/1000000)⟩, ⟨168, true, (70343/500000)⟩, ⟨268, true, (98473/1000000)⟩, ⟨68, true, (174377/1000000)⟩, ⟨369, true, (111061/1000000)⟩, ⟨47, true, (41659/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨39, true, (535139/1000000)⟩, ⟨29, true, (186757/500000)⟩, ⟨24, true, (350119/1000000)⟩, ⟨168, true, (70343/500000)⟩, ⟨268, true, (98473/1000000)⟩, ⟨68, true, (174377/1000000)⟩, ⟨369, true, (111061/1000000)⟩, ⟨47, true, (41659/200000)⟩, ⟨469, true, (108569/1000000)⟩, ⟨257, true, (83269/500000)⟩, ⟨27, true, (93757/500000)⟩, ⟨26, true, (164119/1000000)⟩, ⟨789, true, (19603/200000)⟩, ⟨259, true, (31227/200000)⟩, ⟨479, true, (62679/500000)⟩, ⟨127, true, (149109/1000000)⟩, ⟨14, true, (129019/500000)⟩, ⟨389, true, (103791/1000000)⟩, ⟨239, true, (31857/250000)⟩, ⟨156, true, (167497/500000)⟩, ⟨145, true, (175259/500000)⟩, ⟨347, true, (313297/1000000)⟩, ⟨247, true, (159333/500000)⟩, ⟨69, true, (169507/500000)⟩, ⟨34, true, (2993/8000)⟩, ⟨367, true, (6207/50000)⟩, ⟨267, true, (129509/1000000)⟩, ⟨78, true, (4889/20000)⟩, ⟨347, false, (127839/250000)⟩, ⟨37, true, (335029/1000000)⟩, ⟨67, false, (53017/125000)⟩, ⟨467, true, (96157/1000000)⟩, ⟨269, true, (145563/1000000)⟩, ⟨146, true, (57703/500000)⟩, ⟨123, true, (3849/40000)⟩, ⟨18, true, (89717/500000)⟩, ⟨247, false, (138663/200000)⟩, ⟨167, true, (50861/500000)⟩, ⟨13, true, (279/1000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨27, false, (387433/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (173091646807217/251000000000000)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (460531675513/1000000000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 18, 19, 20, 21, 24, 25, 27, 30, 32, 34, 37, 38, 39, 41, 43, 48, 49, 55, 60, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 23, [79, 5, 60], ⟨48, true, (360377/1000000)⟩⟩, ⟨.polynomial 59, [8, 75, 15], ⟨49, true, (426653/1000000)⟩⟩, ⟨.polynomial 82, [29, 76, 14], ⟨89, true, (87093/200000)⟩⟩, ⟨.polynomial 61, [73, 35, 11], ⟨249, true, (86783/250000)⟩⟩, ⟨.polynomial 24, [13, 19, 63], ⟨125, true, (408647/1000000)⟩⟩, ⟨.polynomial 62, [38, 65, 8], ⟨148, true, (87273/250000)⟩⟩, ⟨.polynomial 64, [29, 58], ⟨269, true, (74491/500000)⟩⟩, ⟨.polynomial 83, [34, 47], ⟨278, true, (151871/1000000)⟩⟩]
def state22 : List Endpoint := [⟨278, true, (151871/1000000)⟩, ⟨269, true, (74491/500000)⟩, ⟨148, true, (87273/250000)⟩, ⟨125, true, (408647/1000000)⟩, ⟨249, true, (86783/250000)⟩, ⟨89, true, (87093/200000)⟩, ⟨49, true, (426653/1000000)⟩, ⟨48, true, (360377/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 65, [5, 60], ⟨289, true, (191369/1000000)⟩⟩, ⟨.polynomial 66, [38, 39], ⟨36, true, (1569/8000)⟩⟩, ⟨.polynomial 35, [30], ⟨134, false, (324741/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [65, 81, 90, 22, 49, 45, 0], ⟨136, false, (423831/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [66, 82, 91, 23, 89, 25, 74], ⟨569, true, (126579/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,4, true⟩, [65, 81, 87, 23, 15, 62], ⟨47, false, (507321/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,8, false⟩, [66, 82, 88, 24, 94, 87, 31], ⟨378, true, (6033/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [67, 83, 89, 25, 15, 33], ⟨379, true, (21491/200000)⟩⟩]
def state23 : List Endpoint := [⟨379, true, (21491/200000)⟩, ⟨378, true, (6033/62500)⟩, ⟨47, false, (507321/1000000)⟩, ⟨569, true, (126579/1000000)⟩, ⟨136, false, (423831/1000000)⟩, ⟨134, false, (324741/500000)⟩, ⟨36, true, (1569/8000)⟩, ⟨289, true, (191369/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [68, 84, 90, 26, 14, 12], ⟨479, true, (125493/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [69, 85, 91, 27, 22, 21, 72], ⟨678, true, (21417/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [70, 86, 92, 28, 15, 9], ⟨789, true, (5083/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [67, 82, 88, 89, 87, 2, 76], ⟨679, true, (97381/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [56, 51, 46, 90, 60, 6], ⟨67, false, (422643/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [68, 29, 14, 91, 94, 86, 38], ⟨368, true, (1471/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [68, 78, 90, 37, 94, 42, 84], ⟨457, true, (20709/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [69, 79, 91, 38, 92, 42, 10], ⟨567, true, (141473/1000000)⟩⟩]
def state24 : List Endpoint := [⟨567, true, (141473/1000000)⟩, ⟨457, true, (20709/125000)⟩, ⟨368, true, (1471/15625)⟩, ⟨67, false, (422643/1000000)⟩, ⟨679, true, (97381/1000000)⟩, ⟨789, true, (5083/50000)⟩, ⟨678, true, (21417/200000)⟩, ⟨479, true, (125493/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [52, 55, 49, 90, 107, 26, 34], ⟨26, true, (172609/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [53, 56, 50, 91, 63, 41, 101], ⟨16, true, (168041/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [69, 85, 87, 3, 97, 21], ⟨127, true, (29931/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [70, 86, 88, 4, 72, 16], ⟨347, false, (506741/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [70, 84, 11, 89, 52, 66, 28], ⟨37, true, (339509/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [71, 85, 12, 90, 108, 3, 52], ⟨67, true, (152821/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [72, 86, 13, 91, 29, 65, 27], ⟨78, true, (254707/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,7, true⟩, [72, 86, 39, 91, 53, 23, 99], ⟨267, true, (33073/250000)⟩⟩]
def state25 : List Endpoint := [⟨267, true, (33073/250000)⟩, ⟨78, true, (254707/1000000)⟩, ⟨67, true, (152821/1000000)⟩, ⟨37, true, (339509/1000000)⟩, ⟨347, false, (506741/1000000)⟩, ⟨127, true, (29931/200000)⟩, ⟨16, true, (168041/1000000)⟩, ⟨26, true, (172609/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨267, true, (33073/250000)⟩, ⟨78, true, (254707/1000000)⟩, ⟨67, true, (152821/1000000)⟩, ⟨37, true, (339509/1000000)⟩, ⟨347, false, (506741/1000000)⟩, ⟨127, true, (29931/200000)⟩, ⟨26, true, (172609/1000000)⟩, ⟨567, true, (141473/1000000)⟩, ⟨457, true, (20709/125000)⟩, ⟨368, true, (1471/15625)⟩, ⟨67, false, (422643/1000000)⟩, ⟨679, true, (97381/1000000)⟩, ⟨789, true, (5083/50000)⟩, ⟨678, true, (21417/200000)⟩, ⟨479, true, (125493/1000000)⟩, ⟨379, true, (21491/200000)⟩, ⟨378, true, (6033/62500)⟩, ⟨136, false, (423831/1000000)⟩, ⟨134, false, (324741/500000)⟩, ⟨36, true, (1569/8000)⟩, ⟨289, true, (191369/1000000)⟩, ⟨269, true, (74491/500000)⟩, ⟨148, true, (87273/250000)⟩, ⟨29, true, (186757/500000)⟩, ⟨168, true, (70343/500000)⟩, ⟨369, true, (111061/1000000)⟩, ⟨47, true, (41659/200000)⟩, ⟨469, true, (108569/1000000)⟩, ⟨257, true, (83269/500000)⟩, ⟨389, true, (103791/1000000)⟩, ⟨347, true, (313297/1000000)⟩, ⟨467, true, (96157/1000000)⟩, ⟨146, true, (57703/500000)⟩, ⟨123, true, (3849/40000)⟩, ⟨247, false, (138663/200000)⟩, ⟨167, true, (50861/500000)⟩, ⟨13, true, (279/1000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨27, false, (387433/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (173091646807217/251000000000000)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (460531675513/1000000000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 33, 35, 38, 39, 40, 41, 49, 53, 63, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [39, 53, 27, 58, 30, 16, 15], ⟨367, true, (63459/500000)⟩⟩, ⟨.polynomial 38, [7, 78, 69], ⟨24, true, (358609/1000000)⟩⟩, ⟨.polynomial 39, [21, 79, 66], ⟨34, true, (3057/8000)⟩⟩, ⟨.polynomial 1, [6, 75, 18], ⟨39, true, (134991/250000)⟩⟩, ⟨.polynomial 84, [30, 76, 18], ⟨49, true, (106697/250000)⟩⟩, ⟨.polynomial 68, [7, 77, 16], ⟨69, true, (171601/500000)⟩⟩, ⟨.polynomial 40, [7, 78, 18], ⟨89, true, (449367/1000000)⟩⟩, ⟨.polynomial 41, [75, 7, 38], ⟨247, true, (321449/1000000)⟩⟩]
def state26 : List Endpoint := [⟨247, true, (321449/1000000)⟩, ⟨89, true, (449367/1000000)⟩, ⟨69, true, (171601/500000)⟩, ⟨49, true, (106697/250000)⟩, ⟨39, true, (134991/250000)⟩, ⟨34, true, (3057/8000)⟩, ⟨24, true, (358609/1000000)⟩, ⟨367, true, (63459/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 69, [76, 29, 35], ⟨249, true, (350551/1000000)⟩⟩, ⟨.polynomial 42, [37, 14, 66], ⟨125, true, (409193/1000000)⟩⟩, ⟨.polynomial 43, [74, 9, 41], ⟨347, true, (12643/40000)⟩⟩, ⟨.polynomial 70, [48, 26, 65], ⟨139, true, (185479/500000)⟩⟩, ⟨.polynomial 2, [20, 71, 69], ⟨145, true, (43959/125000)⟩⟩, ⟨.polynomial 45, [70, 20, 48], ⟨156, true, (67239/200000)⟩⟩, ⟨.polynomial 72, [95, 77, 11, 85, 63], ⟨234, true, (47973/500000)⟩⟩, ⟨.polynomial 47, [96, 44, 11, 86, 64], ⟨239, true, (13/100)⟩⟩]
def state27 : List Endpoint := [⟨239, true, (13/100)⟩, ⟨234, true, (47973/500000)⟩, ⟨156, true, (67239/200000)⟩, ⟨145, true, (43959/125000)⟩, ⟨139, true, (185479/500000)⟩, ⟨347, true, (12643/40000)⟩, ⟨125, true, (409193/1000000)⟩, ⟨249, true, (350551/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 73, [78, 41, 4, 25, 33], ⟨389, true, (106769/1000000)⟩⟩, ⟨.polynomial 49, [53, 4, 93, 82, 59], ⟨14, true, (51681/200000)⟩⟩, ⟨.polynomial 85, [54, 40, 0, 80, 36], ⟨18, true, (186961/1000000)⟩⟩, ⟨.polynomial 8, [88, 76, 9, 78, 60], ⟨127, true, (149749/1000000)⟩⟩, ⟨.polynomial 75, [46, 86, 92, 12, 58], ⟨479, true, (3179/25000)⟩⟩, ⟨.polynomial 51, [17, 87, 93, 5, 71], ⟨379, true, (21731/200000)⟩⟩, ⟨.polynomial 76, [45, 82, 97, 13, 69], ⟨259, true, (79373/500000)⟩⟩, ⟨.polynomial 77, [95, 43, 16, 89, 73], ⟨789, true, (20783/200000)⟩⟩]
def state28 : List Endpoint := [⟨789, true, (20783/200000)⟩, ⟨259, true, (79373/500000)⟩, ⟨379, true, (21731/200000)⟩, ⟨479, true, (3179/25000)⟩, ⟨127, true, (149749/1000000)⟩, ⟨18, true, (186961/1000000)⟩, ⟨14, true, (51681/200000)⟩, ⟨389, true, (106769/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 86, [33, 19, 77, 21, 7, 101, 72], ⟨369, true, (56871/500000)⟩⟩, ⟨.polynomial 12, [91, 7, 97, 94, 48, 84, 65], ⟨27, true, (47029/250000)⟩⟩, ⟨.polynomial 14, [81, 95, 92, 13, 3, 85, 66], ⟨257, true, (83593/500000)⟩⟩, ⟨.polynomial 15, [4, 104, 102, 95, 50, 88, 78], ⟨469, true, (109343/1000000)⟩⟩, ⟨.polynomial 54, [107, 87, 104, 17, 64, 36, 70], ⟨47, true, (209547/1000000)⟩⟩, ⟨.polynomial 57, [26, 42, 0, 38, 32, 87, 33], ⟨68, true, (181989/1000000)⟩⟩, ⟨.polynomial 80, [15, 54, 99, 39, 63, 88, 48], ⟨268, true, (101257/1000000)⟩⟩, ⟨.polynomial 58, [96, 44, 90, 40, 68, 89, 35], ⟨168, true, (145803/1000000)⟩⟩]
def state29 : List Endpoint := [⟨168, true, (145803/1000000)⟩, ⟨268, true, (101257/1000000)⟩, ⟨68, true, (181989/1000000)⟩, ⟨47, true, (209547/1000000)⟩, ⟨469, true, (109343/1000000)⟩, ⟨257, true, (83593/500000)⟩, ⟨27, true, (47029/250000)⟩, ⟨369, true, (56871/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 21, [6, 104, 98], ⟨29, true, (93529/250000)⟩⟩, ⟨.polynomial 22, [36, 105, 11], ⟨39, true, (135291/250000)⟩⟩, ⟨.polynomial 23, [111, 4, 92], ⟨48, true, (367989/1000000)⟩⟩, ⟨.polynomial 59, [6, 107, 14], ⟨49, true, (429707/1000000)⟩⟩, ⟨.polynomial 82, [37, 108, 12], ⟨89, true, (225811/500000)⟩⟩, ⟨.polynomial 24, [10, 17, 94], ⟨125, true, (81987/200000)⟩⟩, ⟨.polynomial 62, [70, 96, 6], ⟨148, true, (354209/1000000)⟩⟩, ⟨.polynomial 27, [98, 18, 93], ⟨149, true, (7829/25000)⟩⟩]
def state30 : List Endpoint := [⟨149, true, (7829/25000)⟩, ⟨148, true, (354209/1000000)⟩, ⟨125, true, (81987/200000)⟩, ⟨89, true, (225811/500000)⟩, ⟨49, true, (429707/1000000)⟩, ⟨48, true, (367989/1000000)⟩, ⟨39, true, (135291/250000)⟩, ⟨29, true, (93529/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨149, true, (7829/25000)⟩, ⟨148, true, (354209/1000000)⟩, ⟨125, true, (81987/200000)⟩, ⟨89, true, (225811/500000)⟩, ⟨49, true, (429707/1000000)⟩, ⟨48, true, (367989/1000000)⟩, ⟨39, true, (135291/250000)⟩, ⟨29, true, (93529/250000)⟩, ⟨168, true, (145803/1000000)⟩, ⟨268, true, (101257/1000000)⟩, ⟨68, true, (181989/1000000)⟩, ⟨47, true, (209547/1000000)⟩, ⟨469, true, (109343/1000000)⟩, ⟨257, true, (83593/500000)⟩, ⟨27, true, (47029/250000)⟩, ⟨369, true, (56871/500000)⟩, ⟨259, true, (79373/500000)⟩, ⟨479, true, (3179/25000)⟩, ⟨127, true, (149749/1000000)⟩, ⟨18, true, (186961/1000000)⟩, ⟨14, true, (51681/200000)⟩, ⟨389, true, (106769/1000000)⟩, ⟨239, true, (13/100)⟩, ⟨234, true, (47973/500000)⟩, ⟨156, true, (67239/200000)⟩, ⟨145, true, (43959/125000)⟩, ⟨347, true, (12643/40000)⟩, ⟨247, true, (321449/1000000)⟩, ⟨69, true, (171601/500000)⟩, ⟨34, true, (3057/8000)⟩, ⟨24, true, (358609/1000000)⟩, ⟨367, true, (63459/500000)⟩, ⟨267, true, (33073/250000)⟩, ⟨78, true, (254707/1000000)⟩, ⟨37, true, (339509/1000000)⟩, ⟨347, false, (506741/1000000)⟩, ⟨26, true, (172609/1000000)⟩, ⟨67, false, (422643/1000000)⟩, ⟨467, true, (96157/1000000)⟩, ⟨146, true, (57703/500000)⟩, ⟨123, true, (3849/40000)⟩, ⟨247, false, (138663/200000)⟩, ⟨167, true, (50861/500000)⟩, ⟨13, true, (279/1000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨27, false, (387433/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (173091646807217/251000000000000)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (460531675513/1000000000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 32, 34, 37, 38, 39, 40, 41, 43, 44, 46, 50, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 64, [28, 57], ⟨269, true, (150823/1000000)⟩⟩, ⟨.polynomial 83, [34, 46], ⟨278, true, (158243/1000000)⟩⟩, ⟨.polynomial 65, [5, 59], ⟨289, true, (198469/1000000)⟩⟩, ⟨.polynomial 66, [37, 40], ⟨36, true, (199243/1000000)⟩⟩, ⟨.polynomial 35, [29], ⟨134, false, (81041/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [64, 80, 89, 41, 48, 45, 0], ⟨136, false, (105747/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [65, 81, 90, 42, 88, 22, 73], ⟨569, true, (12693/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,4, true⟩, [64, 80, 86, 21, 37, 61], ⟨47, false, (63243/125000)⟩⟩]
def state31 : List Endpoint := [⟨47, false, (63243/125000)⟩, ⟨569, true, (12693/100000)⟩, ⟨136, false, (105747/250000)⟩, ⟨134, false, (81041/125000)⟩, ⟨36, true, (199243/1000000)⟩, ⟨289, true, (198469/1000000)⟩, ⟨278, true, (158243/1000000)⟩, ⟨269, true, (150823/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 3,8, false⟩, [65, 81, 87, 22, 93, 86, 29], ⟨378, true, (24379/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [66, 82, 88, 23, 15, 31], ⟨379, true, (2177/20000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [67, 83, 89, 24, 20, 19, 70], ⟨678, true, (108771/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [68, 84, 90, 25, 14, 8], ⟨789, true, (13179/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [65, 80, 86, 87, 85, 29, 74], ⟨679, true, (48803/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [54, 51, 45, 88, 58, 5], ⟨67, false, (210821/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [66, 26, 13, 89, 92, 84, 35], ⟨368, true, (4723/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [66, 76, 88, 33, 92, 40, 82], ⟨457, true, (165861/1000000)⟩⟩]
def state32 : List Endpoint := [⟨457, true, (165861/1000000)⟩, ⟨368, true, (4723/50000)⟩, ⟨67, false, (210821/500000)⟩, ⟨679, true, (48803/500000)⟩, ⟨789, true, (13179/125000)⟩, ⟨678, true, (108771/1000000)⟩, ⟨379, true, (2177/20000)⟩, ⟨378, true, (24379/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [67, 77, 89, 34, 90, 40, 9], ⟨567, true, (709/5000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [52, 55, 48, 88, 105, 47, 31], ⟨26, true, (8849/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [53, 56, 49, 89, 61, 38, 99], ⟨16, true, (169721/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [67, 83, 85, 3, 95, 21], ⟨127, true, (149877/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [68, 84, 86, 4, 70, 15], ⟨347, false, (7906/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [68, 82, 38, 87, 50, 64, 27], ⟨37, true, (13677/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [69, 83, 39, 88, 106, 3, 50], ⟨67, true, (15417/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [70, 84, 40, 89, 28, 42, 26], ⟨78, true, (32967/125000)⟩⟩]
def state33 : List Endpoint := [⟨78, true, (32967/125000)⟩, ⟨67, true, (15417/100000)⟩, ⟨37, true, (13677/40000)⟩, ⟨347, false, (7906/15625)⟩, ⟨127, true, (149877/1000000)⟩, ⟨16, true, (169721/1000000)⟩, ⟨26, true, (8849/50000)⟩, ⟨567, true, (709/5000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,9,8), 6, 2,3, false⟩, [70, 84, 36, 89, 47, 102, 46], ⟨236, true, (98331/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,7, true⟩, [71, 85, 37, 90, 52, 23, 98], ⟨267, true, (133729/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [72, 86, 38, 91, 52, 17, 16], ⟨367, true, (128199/1000000)⟩⟩, ⟨.polynomial 38, [9, 111, 102], ⟨24, true, (18149/50000)⟩⟩, ⟨.polynomial 39, [24, 112, 99], ⟨34, true, (385243/1000000)⟩⟩, ⟨.polynomial 1, [7, 108, 19], ⟨39, true, (21751/40000)⟩⟩, ⟨.polynomial 68, [7, 109, 17], ⟨69, true, (43097/125000)⟩⟩, ⟨.polynomial 40, [7, 110, 19], ⟨89, true, (57771/125000)⟩⟩]
def state34 : List Endpoint := [⟨89, true, (57771/125000)⟩, ⟨69, true, (43097/125000)⟩, ⟨39, true, (21751/40000)⟩, ⟨34, true, (385243/1000000)⟩, ⟨24, true, (18149/50000)⟩, ⟨367, true, (128199/1000000)⟩, ⟨267, true, (133729/1000000)⟩, ⟨236, true, (98331/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨89, true, (57771/125000)⟩, ⟨69, true, (43097/125000)⟩, ⟨39, true, (21751/40000)⟩, ⟨34, true, (385243/1000000)⟩, ⟨24, true, (18149/50000)⟩, ⟨367, true, (128199/1000000)⟩, ⟨267, true, (133729/1000000)⟩, ⟨236, true, (98331/1000000)⟩, ⟨78, true, (32967/125000)⟩, ⟨37, true, (13677/40000)⟩, ⟨347, false, (7906/15625)⟩, ⟨127, true, (149877/1000000)⟩, ⟨26, true, (8849/50000)⟩, ⟨567, true, (709/5000)⟩, ⟨457, true, (165861/1000000)⟩, ⟨368, true, (4723/50000)⟩, ⟨67, false, (210821/500000)⟩, ⟨678, true, (108771/1000000)⟩, ⟨379, true, (2177/20000)⟩, ⟨136, false, (105747/250000)⟩, ⟨134, false, (81041/125000)⟩, ⟨289, true, (198469/1000000)⟩, ⟨269, true, (150823/1000000)⟩, ⟨149, true, (7829/25000)⟩, ⟨148, true, (354209/1000000)⟩, ⟨49, true, (429707/1000000)⟩, ⟨29, true, (93529/250000)⟩, ⟨168, true, (145803/1000000)⟩, ⟨47, true, (209547/1000000)⟩, ⟨469, true, (109343/1000000)⟩, ⟨257, true, (83593/500000)⟩, ⟨369, true, (56871/500000)⟩, ⟨389, true, (106769/1000000)⟩, ⟨467, true, (96157/1000000)⟩, ⟨146, true, (57703/500000)⟩, ⟨123, true, (3849/40000)⟩, ⟨247, false, (138663/200000)⟩, ⟨167, true, (50861/500000)⟩, ⟨13, true, (279/1000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨27, false, (387433/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (173091646807217/251000000000000)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (460531675513/1000000000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 21, 22, 26, 27, 29, 31, 32, 33, 36, 39, 40, 43, 44, 45, 47, 53, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 41, [70, 6, 33], ⟨247, true, (161443/500000)⟩⟩, ⟨.polynomial 69, [71, 23, 30], ⟨249, true, (176583/500000)⟩⟩, ⟨.polynomial 42, [32, 13, 61], ⟨125, true, (410063/1000000)⟩⟩, ⟨.polynomial 43, [69, 8, 36], ⟨347, true, (79339/250000)⟩⟩, ⟨.polynomial 70, [43, 22, 60], ⟨139, true, (372353/1000000)⟩⟩, ⟨.polynomial 2, [19, 66, 64], ⟨145, true, (351861/1000000)⟩⟩, ⟨.polynomial 45, [65, 19, 43], ⟨156, true, (168261/500000)⟩⟩, ⟨.polynomial 72, [90, 72, 10, 80, 58], ⟨234, true, (1509/15625)⟩⟩]
def state35 : List Endpoint := [⟨234, true, (1509/15625)⟩, ⟨156, true, (168261/500000)⟩, ⟨145, true, (351861/1000000)⟩, ⟨139, true, (372353/1000000)⟩, ⟨347, true, (79339/250000)⟩, ⟨125, true, (410063/1000000)⟩, ⟨249, true, (176583/500000)⟩, ⟨247, true, (161443/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 47, [91, 40, 10, 81, 59], ⟨239, true, (131371/1000000)⟩⟩, ⟨.polynomial 73, [73, 40, 4, 24, 28], ⟨389, true, (338/3125)⟩⟩, ⟨.polynomial 49, [48, 4, 88, 77, 54], ⟨14, true, (51693/200000)⟩⟩, ⟨.polynomial 85, [49, 35, 0, 75, 31], ⟨18, true, (37901/200000)⟩⟩, ⟨.polynomial 8, [83, 71, 9, 73, 55], ⟨127, true, (149899/1000000)⟩⟩, ⟨.polynomial 75, [41, 81, 87, 12, 53], ⟨479, true, (63903/500000)⟩⟩, ⟨.polynomial 51, [16, 82, 88, 5, 66], ⟨379, true, (21899/200000)⟩⟩, ⟨.polynomial 76, [41, 77, 92, 13, 64], ⟨259, true, (159687/1000000)⟩⟩]
def state36 : List Endpoint := [⟨259, true, (159687/1000000)⟩, ⟨379, true, (21899/200000)⟩, ⟨479, true, (63903/500000)⟩, ⟨127, true, (149899/1000000)⟩, ⟨18, true, (37901/200000)⟩, ⟨14, true, (51693/200000)⟩, ⟨389, true, (338/3125)⟩, ⟨239, true, (131371/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 77, [90, 37, 16, 84, 68], ⟨789, true, (53571/500000)⟩⟩, ⟨.polynomial 86, [32, 42, 72, 20, 7, 96, 67], ⟨369, true, (28711/250000)⟩⟩, ⟨.polynomial 12, [86, 7, 92, 89, 44, 79, 60], ⟨27, true, (18823/100000)⟩⟩, ⟨.polynomial 53, [26, 42, 1, 90, 10, 53, 39], ⟨269, true, (76193/500000)⟩⟩, ⟨.polynomial 14, [77, 91, 88, 14, 4, 81, 62], ⟨257, true, (167381/1000000)⟩⟩, ⟨.polynomial 15, [5, 100, 98, 91, 47, 84, 74], ⟨469, true, (109551/1000000)⟩⟩, ⟨.polynomial 54, [103, 83, 100, 18, 60, 36, 66], ⟨47, true, (42003/200000)⟩⟩, ⟨.polynomial 57, [26, 40, 0, 38, 32, 83, 33], ⟨68, true, (46217/250000)⟩⟩]
def state37 : List Endpoint := [⟨68, true, (46217/250000)⟩, ⟨47, true, (42003/200000)⟩, ⟨469, true, (109551/1000000)⟩, ⟨257, true, (167381/1000000)⟩, ⟨269, true, (76193/500000)⟩, ⟨27, true, (18823/100000)⟩, ⟨369, true, (28711/250000)⟩, ⟨789, true, (53571/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 80, [16, 51, 95, 39, 59, 84, 44], ⟨268, true, (102561/1000000)⟩⟩, ⟨.polynomial 58, [92, 42, 86, 40, 64, 85, 35], ⟨168, true, (36903/250000)⟩⟩, ⟨.polynomial 21, [7, 100, 94], ⟨29, true, (37423/100000)⟩⟩, ⟨.polynomial 22, [36, 101, 12], ⟨39, true, (27221/50000)⟩⟩, ⟨.polynomial 23, [107, 4, 88], ⟨48, true, (92717/250000)⟩⟩, ⟨.polynomial 59, [6, 103, 15], ⟨49, true, (430821/1000000)⟩⟩, ⟨.polynomial 82, [38, 104, 13], ⟨89, true, (231939/500000)⟩⟩, ⟨.polynomial 61, [101, 11, 9], ⟨249, true, (354937/1000000)⟩⟩]
def state38 : List Endpoint := [⟨249, true, (354937/1000000)⟩, ⟨89, true, (231939/500000)⟩, ⟨49, true, (430821/1000000)⟩, ⟨48, true, (92717/250000)⟩, ⟨39, true, (27221/50000)⟩, ⟨29, true, (37423/100000)⟩, ⟨168, true, (36903/250000)⟩, ⟨268, true, (102561/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 24, [11, 19, 91], ⟨125, true, (10257/25000)⟩⟩, ⟨.polynomial 62, [67, 93, 7], ⟨148, true, (178009/500000)⟩⟩, ⟨.polynomial 27, [95, 20, 90], ⟨149, true, (156903/500000)⟩⟩, ⟨.polynomial 83, [43, 75], ⟨278, true, (163853/1000000)⟩⟩, ⟨.polynomial 65, [5, 88], ⟨289, true, (40771/200000)⟩⟩, ⟨.polynomial 66, [46, 53], ⟨36, true, (50249/250000)⟩⟩, ⟨.polynomial 87, [30], ⟨123, true, (1509/15625)⟩⟩, ⟨.polynomial 35, [33], ⟨134, false, (648139/1000000)⟩⟩]
def state39 : List Endpoint := [⟨134, false, (648139/1000000)⟩, ⟨123, true, (1509/15625)⟩, ⟨36, true, (50249/250000)⟩, ⟨289, true, (40771/200000)⟩, ⟨278, true, (163853/1000000)⟩, ⟨149, true, (156903/500000)⟩, ⟨148, true, (178009/500000)⟩, ⟨125, true, (10257/25000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨134, false, (648139/1000000)⟩, ⟨123, true, (1509/15625)⟩, ⟨36, true, (50249/250000)⟩, ⟨289, true, (40771/200000)⟩, ⟨278, true, (163853/1000000)⟩, ⟨149, true, (156903/500000)⟩, ⟨148, true, (178009/500000)⟩, ⟨125, true, (10257/25000)⟩, ⟨249, true, (354937/1000000)⟩, ⟨89, true, (231939/500000)⟩, ⟨49, true, (430821/1000000)⟩, ⟨48, true, (92717/250000)⟩, ⟨39, true, (27221/50000)⟩, ⟨29, true, (37423/100000)⟩, ⟨168, true, (36903/250000)⟩, ⟨268, true, (102561/1000000)⟩, ⟨68, true, (46217/250000)⟩, ⟨47, true, (42003/200000)⟩, ⟨469, true, (109551/1000000)⟩, ⟨257, true, (167381/1000000)⟩, ⟨269, true, (76193/500000)⟩, ⟨27, true, (18823/100000)⟩, ⟨369, true, (28711/250000)⟩, ⟨259, true, (159687/1000000)⟩, ⟨479, true, (63903/500000)⟩, ⟨127, true, (149899/1000000)⟩, ⟨18, true, (37901/200000)⟩, ⟨14, true, (51693/200000)⟩, ⟨389, true, (338/3125)⟩, ⟨239, true, (131371/1000000)⟩, ⟨234, true, (1509/15625)⟩, ⟨156, true, (168261/500000)⟩, ⟨145, true, (351861/1000000)⟩, ⟨347, true, (79339/250000)⟩, ⟨247, true, (161443/500000)⟩, ⟨69, true, (43097/125000)⟩, ⟨34, true, (385243/1000000)⟩, ⟨24, true, (18149/50000)⟩, ⟨367, true, (128199/1000000)⟩, ⟨267, true, (133729/1000000)⟩, ⟨347, false, (7906/15625)⟩, ⟨26, true, (8849/50000)⟩, ⟨467, true, (96157/1000000)⟩, ⟨146, true, (57703/500000)⟩, ⟨247, false, (138663/200000)⟩, ⟨167, true, (50861/500000)⟩, ⟨13, true, (279/1000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨27, false, (387433/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (173091646807217/251000000000000)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (460531675513/1000000000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 39, 41, 43, 44, 45, 46, 50, 52, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [62, 78, 87, 41, 46, 1, 0], ⟨136, false, (422803/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [63, 79, 88, 42, 86, 24, 71], ⟨569, true, (127057/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,4, true⟩, [62, 78, 84, 23, 39, 59], ⟨47, false, (101047/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,8, false⟩, [63, 79, 85, 24, 91, 84, 31], ⟨378, true, (12247/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [64, 80, 86, 25, 16, 33], ⟨379, true, (137/1250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [65, 81, 87, 26, 21, 20, 68], ⟨678, true, (109449/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [66, 82, 88, 27, 15, 9], ⟨789, true, (108293/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [63, 78, 84, 85, 83, 31, 72], ⟨679, true, (97693/1000000)⟩⟩]
def state40 : List Endpoint := [⟨679, true, (97693/1000000)⟩, ⟨789, true, (108293/1000000)⟩, ⟨678, true, (109449/1000000)⟩, ⟨379, true, (137/1250)⟩, ⟨378, true, (12247/125000)⟩, ⟨47, false, (101047/200000)⟩, ⟨569, true, (127057/1000000)⟩, ⟨136, false, (422803/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [52, 50, 47, 86, 56, 5], ⟨67, false, (210563/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [64, 27, 29, 87, 90, 82, 37], ⟨368, true, (5913/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [64, 74, 86, 35, 90, 42, 80], ⟨457, true, (41473/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [65, 75, 87, 36, 88, 42, 9], ⟨567, true, (17737/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [52, 54, 50, 86, 103, 49, 33], ⟨26, true, (89453/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [53, 55, 51, 87, 59, 40, 97], ⟨16, true, (17027/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [65, 81, 83, 3, 93, 21], ⟨127, true, (9371/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [66, 82, 84, 4, 68, 15], ⟨347, false, (25293/50000)⟩⟩]
def state41 : List Endpoint := [⟨347, false, (25293/50000)⟩, ⟨127, true, (9371/62500)⟩, ⟨16, true, (17027/100000)⟩, ⟨26, true, (89453/500000)⟩, ⟨567, true, (17737/125000)⟩, ⟨457, true, (41473/250000)⟩, ⟨368, true, (5913/62500)⟩, ⟨67, false, (210563/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [66, 80, 40, 85, 52, 62, 28], ⟨37, true, (343023/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [67, 81, 41, 86, 104, 3, 52], ⟨67, true, (154663/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [68, 82, 42, 87, 29, 44, 27], ⟨78, true, (26801/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,3, false⟩, [68, 82, 37, 87, 49, 100, 48], ⟨236, true, (49299/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,7, true⟩, [69, 83, 38, 88, 54, 24, 96], ⟨267, true, (67411/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [70, 84, 39, 89, 54, 17, 16], ⟨367, true, (128807/1000000)⟩⟩, ⟨.polynomial 38, [9, 109, 100], ⟨24, true, (182453/500000)⟩⟩, ⟨.polynomial 39, [25, 110, 97], ⟨34, true, (96749/250000)⟩⟩]
def state42 : List Endpoint := [⟨34, true, (96749/250000)⟩, ⟨24, true, (182453/500000)⟩, ⟨367, true, (128807/1000000)⟩, ⟨267, true, (67411/500000)⟩, ⟨236, true, (49299/500000)⟩, ⟨78, true, (26801/100000)⟩, ⟨67, true, (154663/1000000)⟩, ⟨37, true, (343023/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨34, true, (96749/250000)⟩, ⟨24, true, (182453/500000)⟩, ⟨367, true, (128807/1000000)⟩, ⟨267, true, (67411/500000)⟩, ⟨236, true, (49299/500000)⟩, ⟨78, true, (26801/100000)⟩, ⟨67, true, (154663/1000000)⟩, ⟨37, true, (343023/1000000)⟩, ⟨347, false, (25293/50000)⟩, ⟨127, true, (9371/62500)⟩, ⟨26, true, (89453/500000)⟩, ⟨567, true, (17737/125000)⟩, ⟨457, true, (41473/250000)⟩, ⟨368, true, (5913/62500)⟩, ⟨67, false, (210563/500000)⟩, ⟨679, true, (97693/1000000)⟩, ⟨789, true, (108293/1000000)⟩, ⟨678, true, (109449/1000000)⟩, ⟨379, true, (137/1250)⟩, ⟨136, false, (422803/1000000)⟩, ⟨134, false, (648139/1000000)⟩, ⟨123, true, (1509/15625)⟩, ⟨289, true, (40771/200000)⟩, ⟨149, true, (156903/500000)⟩, ⟨148, true, (178009/500000)⟩, ⟨249, true, (354937/1000000)⟩, ⟨49, true, (430821/1000000)⟩, ⟨29, true, (37423/100000)⟩, ⟨168, true, (36903/250000)⟩, ⟨47, true, (42003/200000)⟩, ⟨257, true, (167381/1000000)⟩, ⟨369, true, (28711/250000)⟩, ⟨389, true, (338/3125)⟩, ⟨467, true, (96157/1000000)⟩, ⟨146, true, (57703/500000)⟩, ⟨247, false, (138663/200000)⟩, ⟨167, true, (50861/500000)⟩, ⟨13, true, (279/1000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨27, false, (387433/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (173091646807217/251000000000000)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (460531675513/1000000000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 25, 27, 29, 30, 32, 34, 37, 38, 41, 43, 46, 52, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 1, [7, 73, 18], ⟨39, true, (545623/1000000)⟩⟩, ⟨.polynomial 68, [7, 74, 16], ⟨69, true, (86339/250000)⟩⟩, ⟨.polynomial 40, [7, 75, 18], ⟨89, true, (469303/1000000)⟩⟩, ⟨.polynomial 41, [72, 6, 36], ⟨247, true, (323979/1000000)⟩⟩, ⟨.polynomial 42, [34, 13, 62], ⟨125, true, (410317/1000000)⟩⟩, ⟨.polynomial 43, [70, 7, 38], ⟨347, true, (79491/250000)⟩⟩, ⟨.polynomial 70, [44, 24, 61], ⟨139, true, (373103/1000000)⟩⟩, ⟨.polynomial 2, [19, 67, 65], ⟨145, true, (87973/250000)⟩⟩]
def state43 : List Endpoint := [⟨145, true, (87973/250000)⟩, ⟨139, true, (373103/1000000)⟩, ⟨347, true, (79491/250000)⟩, ⟨125, true, (410317/1000000)⟩, ⟨247, true, (323979/1000000)⟩, ⟨89, true, (469303/1000000)⟩, ⟨69, true, (86339/250000)⟩, ⟨39, true, (545623/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 45, [66, 19, 44], ⟨156, true, (168309/500000)⟩⟩, ⟨.polynomial 72, [91, 73, 9, 81, 59], ⟨234, true, (9693/100000)⟩⟩, ⟨.polynomial 47, [92, 42, 9, 82, 60], ⟨239, true, (5281/40000)⟩⟩, ⟨.polynomial 73, [74, 42, 4, 24, 30], ⟨389, true, (27187/250000)⟩⟩, ⟨.polynomial 49, [49, 4, 89, 78, 55], ⟨14, true, (10339/40000)⟩⟩, ⟨.polynomial 85, [50, 37, 0, 76, 33], ⟨18, true, (9517/50000)⟩⟩, ⟨.polynomial 8, [84, 72, 9, 74, 56], ⟨127, true, (149943/1000000)⟩⟩, ⟨.polynomial 75, [44, 82, 88, 11, 54], ⟨479, true, (6409/50000)⟩⟩]
def state44 : List Endpoint := [⟨479, true, (6409/50000)⟩, ⟨127, true, (149943/1000000)⟩, ⟨18, true, (9517/50000)⟩, ⟨14, true, (10339/40000)⟩, ⟨389, true, (27187/250000)⟩, ⟨239, true, (5281/40000)⟩, ⟨234, true, (9693/100000)⟩, ⟨156, true, (168309/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 51, [15, 83, 89, 5, 67], ⟨379, true, (109901/1000000)⟩⟩, ⟨.polynomial 76, [44, 78, 93, 42, 65], ⟨259, true, (160291/1000000)⟩⟩, ⟨.polynomial 77, [91, 40, 15, 85, 69], ⟨789, true, (109173/1000000)⟩⟩, ⟨.polynomial 86, [32, 45, 73, 19, 7, 97, 68], ⟨369, true, (57679/500000)⟩⟩, ⟨.polynomial 12, [87, 7, 93, 90, 47, 80, 61], ⟨27, true, (47063/250000)⟩⟩, ⟨.polynomial 53, [25, 44, 1, 91, 10, 55, 41], ⟨269, true, (153139/1000000)⟩⟩, ⟨.polynomial 14, [78, 92, 89, 14, 4, 82, 63], ⟨257, true, (16749/100000)⟩⟩, ⟨.polynomial 15, [5, 101, 99, 92, 50, 85, 75], ⟨469, true, (6853/62500)⟩⟩]
def state45 : List Endpoint := [⟨469, true, (6853/62500)⟩, ⟨257, true, (16749/100000)⟩, ⟨269, true, (153139/1000000)⟩, ⟨27, true, (47063/250000)⟩, ⟨369, true, (57679/500000)⟩, ⟨789, true, (109173/1000000)⟩, ⟨259, true, (160291/1000000)⟩, ⟨379, true, (109901/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 54, [104, 84, 101, 18, 61, 36, 67], ⟨47, true, (105109/500000)⟩⟩, ⟨.polynomial 57, [25, 42, 0, 38, 32, 84, 33], ⟨68, true, (18611/100000)⟩⟩, ⟨.polynomial 80, [16, 54, 96, 39, 47, 85, 46], ⟨268, true, (12887/125000)⟩⟩, ⟨.polynomial 58, [93, 44, 87, 40, 65, 86, 35], ⟨168, true, (37073/250000)⟩⟩, ⟨.polynomial 21, [7, 101, 95], ⟨29, true, (93563/250000)⟩⟩, ⟨.polynomial 22, [36, 102, 12], ⟨39, true, (136481/250000)⟩⟩, ⟨.polynomial 23, [108, 4, 89], ⟨48, true, (37211/100000)⟩⟩, ⟨.polynomial 59, [6, 104, 15], ⟨49, true, (215699/500000)⟩⟩]
def state46 : List Endpoint := [⟨49, true, (215699/500000)⟩, ⟨48, true, (37211/100000)⟩, ⟨39, true, (136481/250000)⟩, ⟨29, true, (93563/250000)⟩, ⟨168, true, (37073/250000)⟩, ⟨268, true, (12887/125000)⟩, ⟨68, true, (18611/100000)⟩, ⟨47, true, (105109/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 82, [37, 105, 13], ⟨89, true, (470183/1000000)⟩⟩, ⟨.polynomial 61, [102, 11, 9], ⟨249, true, (355787/1000000)⟩⟩, ⟨.polynomial 24, [11, 19, 92], ⟨125, true, (410433/1000000)⟩⟩, ⟨.polynomial 62, [69, 94, 7], ⟨148, true, (178349/500000)⟩⟩, ⟨.polynomial 27, [96, 20, 91], ⟨149, true, (15709/50000)⟩⟩, ⟨.polynomial 83, [42, 76], ⟨278, true, (41627/250000)⟩⟩, ⟨.polynomial 65, [5, 89], ⟨289, true, (103313/500000)⟩⟩, ⟨.polynomial 66, [46, 53], ⟨36, true, (100907/500000)⟩⟩]
def state47 : List Endpoint := [⟨36, true, (100907/500000)⟩, ⟨289, true, (103313/500000)⟩, ⟨278, true, (41627/250000)⟩, ⟨149, true, (15709/50000)⟩, ⟨148, true, (178349/500000)⟩, ⟨125, true, (410433/1000000)⟩, ⟨249, true, (355787/1000000)⟩, ⟨89, true, (470183/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨36, true, (100907/500000)⟩, ⟨289, true, (103313/500000)⟩, ⟨278, true, (41627/250000)⟩, ⟨149, true, (15709/50000)⟩, ⟨148, true, (178349/500000)⟩, ⟨125, true, (410433/1000000)⟩, ⟨249, true, (355787/1000000)⟩, ⟨89, true, (470183/1000000)⟩, ⟨49, true, (215699/500000)⟩, ⟨48, true, (37211/100000)⟩, ⟨39, true, (136481/250000)⟩, ⟨29, true, (93563/250000)⟩, ⟨168, true, (37073/250000)⟩, ⟨268, true, (12887/125000)⟩, ⟨68, true, (18611/100000)⟩, ⟨47, true, (105109/500000)⟩, ⟨469, true, (6853/62500)⟩, ⟨257, true, (16749/100000)⟩, ⟨269, true, (153139/1000000)⟩, ⟨27, true, (47063/250000)⟩, ⟨369, true, (57679/500000)⟩, ⟨259, true, (160291/1000000)⟩, ⟨479, true, (6409/50000)⟩, ⟨127, true, (149943/1000000)⟩, ⟨18, true, (9517/50000)⟩, ⟨14, true, (10339/40000)⟩, ⟨389, true, (27187/250000)⟩, ⟨239, true, (5281/40000)⟩, ⟨234, true, (9693/100000)⟩, ⟨156, true, (168309/500000)⟩, ⟨145, true, (87973/250000)⟩, ⟨347, true, (79491/250000)⟩, ⟨247, true, (323979/1000000)⟩, ⟨69, true, (86339/250000)⟩, ⟨34, true, (96749/250000)⟩, ⟨24, true, (182453/500000)⟩, ⟨367, true, (128807/1000000)⟩, ⟨267, true, (67411/500000)⟩, ⟨347, false, (25293/50000)⟩, ⟨26, true, (89453/500000)⟩, ⟨467, true, (96157/1000000)⟩, ⟨146, true, (57703/500000)⟩, ⟨247, false, (138663/200000)⟩, ⟨167, true, (50861/500000)⟩, ⟨13, true, (279/1000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨27, false, (387433/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (173091646807217/251000000000000)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (460531675513/1000000000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 36, 38, 40, 41, 42, 43, 48, 50, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 87, [28], ⟨123, true, (9693/100000)⟩⟩, ⟨.polynomial 35, [31], ⟨134, false, (162027/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [62, 78, 87, 41, 46, 1, 0], ⟨136, false, (105683/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [63, 79, 88, 42, 86, 24, 71], ⟨569, true, (127139/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,4, true⟩, [62, 78, 84, 23, 39, 59], ⟨47, false, (504923/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,8, false⟩, [63, 79, 85, 24, 91, 84, 31], ⟨378, true, (98169/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [64, 80, 86, 25, 16, 33], ⟨379, true, (2199/20000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [65, 81, 87, 26, 21, 20, 68], ⟨678, true, (54869/500000)⟩⟩]
def state48 : List Endpoint := [⟨678, true, (54869/500000)⟩, ⟨379, true, (2199/20000)⟩, ⟨378, true, (98169/1000000)⟩, ⟨47, false, (504923/1000000)⟩, ⟨569, true, (127139/1000000)⟩, ⟨136, false, (105683/250000)⟩, ⟨134, false, (162027/250000)⟩, ⟨123, true, (9693/100000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [66, 82, 88, 27, 15, 9], ⟨789, true, (21953/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [63, 78, 84, 85, 83, 31, 72], ⟨679, true, (6109/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [52, 50, 47, 86, 56, 5], ⟨67, false, (420899/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [64, 27, 29, 87, 90, 82, 37], ⟨368, true, (9467/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [64, 74, 86, 35, 90, 42, 80], ⟨457, true, (165897/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [65, 75, 87, 36, 88, 42, 9], ⟨567, true, (8871/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [52, 54, 50, 86, 103, 49, 33], ⟨26, true, (89873/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [53, 55, 51, 87, 59, 40, 97], ⟨16, true, (17049/100000)⟩⟩]
def state49 : List Endpoint := [⟨16, true, (17049/100000)⟩, ⟨26, true, (89873/500000)⟩, ⟨567, true, (8871/62500)⟩, ⟨457, true, (165897/1000000)⟩, ⟨368, true, (9467/100000)⟩, ⟨67, false, (420899/1000000)⟩, ⟨679, true, (6109/62500)⟩, ⟨789, true, (21953/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [65, 81, 83, 3, 93, 21], ⟨127, true, (149963/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [66, 82, 84, 4, 68, 15], ⟨347, false, (6323/12500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [66, 80, 40, 85, 53, 106, 29], ⟨27, true, (188287/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [67, 81, 41, 86, 53, 63, 29], ⟨37, true, (10737/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [68, 82, 42, 87, 105, 4, 53], ⟨67, true, (154869/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [69, 83, 43, 88, 30, 45, 28], ⟨78, true, (134929/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,3, false⟩, [69, 83, 38, 88, 50, 101, 49], ⟨236, true, (98733/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,7, true⟩, [70, 84, 39, 89, 55, 25, 97], ⟨267, true, (33849/250000)⟩⟩]
def state50 : List Endpoint := [⟨267, true, (33849/250000)⟩, ⟨236, true, (98733/1000000)⟩, ⟨78, true, (134929/500000)⟩, ⟨67, true, (154869/1000000)⟩, ⟨37, true, (10737/31250)⟩, ⟨27, true, (188287/1000000)⟩, ⟨347, false, (6323/12500)⟩, ⟨127, true, (149963/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [71, 85, 40, 90, 55, 18, 17], ⟨367, true, (129077/1000000)⟩⟩, ⟨.polynomial 38, [10, 110, 101], ⟨24, true, (182873/500000)⟩⟩, ⟨.polynomial 0, [7, 106, 100], ⟨29, true, (374287/1000000)⟩⟩, ⟨.polynomial 39, [27, 112, 99], ⟨34, true, (193907/500000)⟩⟩, ⟨.polynomial 1, [8, 108, 21], ⟨39, true, (273267/500000)⟩⟩, ⟨.polynomial 68, [8, 109, 19], ⟨69, true, (345613/1000000)⟩⟩, ⟨.polynomial 40, [8, 110, 21], ⟨89, true, (472623/1000000)⟩⟩, ⟨.polynomial 41, [107, 7, 71], ⟨247, true, (324553/1000000)⟩⟩]
def state51 : List Endpoint := [⟨247, true, (324553/1000000)⟩, ⟨89, true, (472623/1000000)⟩, ⟨69, true, (345613/1000000)⟩, ⟨39, true, (273267/500000)⟩, ⟨34, true, (193907/500000)⟩, ⟨29, true, (374287/1000000)⟩, ⟨24, true, (182873/500000)⟩, ⟨367, true, (129077/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨247, true, (324553/1000000)⟩, ⟨89, true, (472623/1000000)⟩, ⟨69, true, (345613/1000000)⟩, ⟨39, true, (273267/500000)⟩, ⟨34, true, (193907/500000)⟩, ⟨29, true, (374287/1000000)⟩, ⟨24, true, (182873/500000)⟩, ⟨367, true, (129077/1000000)⟩, ⟨267, true, (33849/250000)⟩, ⟨236, true, (98733/1000000)⟩, ⟨78, true, (134929/500000)⟩, ⟨37, true, (10737/31250)⟩, ⟨27, true, (188287/1000000)⟩, ⟨347, false, (6323/12500)⟩, ⟨127, true, (149963/1000000)⟩, ⟨26, true, (89873/500000)⟩, ⟨567, true, (8871/62500)⟩, ⟨457, true, (165897/1000000)⟩, ⟨368, true, (9467/100000)⟩, ⟨67, false, (420899/1000000)⟩, ⟨678, true, (54869/500000)⟩, ⟨379, true, (2199/20000)⟩, ⟨136, false, (105683/250000)⟩, ⟨134, false, (162027/250000)⟩, ⟨123, true, (9693/100000)⟩, ⟨289, true, (103313/500000)⟩, ⟨149, true, (15709/50000)⟩, ⟨148, true, (178349/500000)⟩, ⟨249, true, (355787/1000000)⟩, ⟨49, true, (215699/500000)⟩, ⟨168, true, (37073/250000)⟩, ⟨47, true, (105109/500000)⟩, ⟨257, true, (16749/100000)⟩, ⟨369, true, (57679/500000)⟩, ⟨389, true, (27187/250000)⟩, ⟨467, true, (96157/1000000)⟩, ⟨146, true, (57703/500000)⟩, ⟨247, false, (138663/200000)⟩, ⟨167, true, (50861/500000)⟩, ⟨13, true, (279/1000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨27, false, (387433/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (173091646807217/251000000000000)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (460531675513/1000000000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 24, 25, 29, 30, 31, 33, 35, 36, 38, 40, 44, 47, 49, 52, 58, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 42, [32, 14, 60], ⟨125, true, (410453/1000000)⟩⟩, ⟨.polynomial 43, [68, 8, 36], ⟨347, true, (159117/500000)⟩⟩, ⟨.polynomial 70, [42, 23, 59], ⟨139, true, (373453/1000000)⟩⟩, ⟨.polynomial 2, [20, 65, 63], ⟨145, true, (351897/1000000)⟩⟩, ⟨.polynomial 45, [64, 20, 42], ⟨156, true, (168329/500000)⟩⟩, ⟨.polynomial 72, [89, 71, 9, 79, 57], ⟨234, true, (19419/200000)⟩⟩, ⟨.polynomial 47, [90, 40, 9, 80, 58], ⟨239, true, (132327/1000000)⟩⟩, ⟨.polynomial 73, [72, 40, 4, 25, 29], ⟨389, true, (27253/250000)⟩⟩]
def state52 : List Endpoint := [⟨389, true, (27253/250000)⟩, ⟨239, true, (132327/1000000)⟩, ⟨234, true, (19419/200000)⟩, ⟨156, true, (168329/500000)⟩, ⟨145, true, (351897/1000000)⟩, ⟨139, true, (373453/1000000)⟩, ⟨347, true, (159117/500000)⟩, ⟨125, true, (410453/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 49, [47, 4, 87, 76, 53], ⟨14, true, (258477/1000000)⟩⟩, ⟨.polynomial 85, [48, 36, 0, 74, 32], ⟨18, true, (95321/500000)⟩⟩, ⟨.polynomial 8, [82, 70, 9, 72, 54], ⟨127, true, (74983/500000)⟩⟩, ⟨.polynomial 75, [42, 80, 86, 11, 52], ⟨479, true, (128367/1000000)⟩⟩, ⟨.polynomial 51, [15, 81, 87, 5, 65], ⟨379, true, (55049/500000)⟩⟩, ⟨.polynomial 76, [18, 76, 91, 41, 63], ⟨259, true, (80291/500000)⟩⟩, ⟨.polynomial 77, [89, 39, 15, 83, 67], ⟨789, true, (110161/1000000)⟩⟩, ⟨.polynomial 86, [33, 44, 71, 19, 7, 95, 66], ⟨369, true, (115599/1000000)⟩⟩]
def state53 : List Endpoint := [⟨369, true, (115599/1000000)⟩, ⟨789, true, (110161/1000000)⟩, ⟨259, true, (80291/500000)⟩, ⟨379, true, (55049/500000)⟩, ⟨479, true, (128367/1000000)⟩, ⟨127, true, (74983/500000)⟩, ⟨18, true, (95321/500000)⟩, ⟨14, true, (258477/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 53, [25, 42, 0, 88, 9, 52, 39], ⟨269, true, (76747/500000)⟩⟩, ⟨.polynomial 14, [75, 89, 86, 13, 3, 79, 60], ⟨257, true, (167541/1000000)⟩⟩, ⟨.polynomial 15, [4, 98, 96, 89, 23, 82, 72], ⟨469, true, (21939/200000)⟩⟩, ⟨.polynomial 54, [101, 81, 98, 17, 58, 36, 64], ⟨47, true, (42061/200000)⟩⟩, ⟨.polynomial 57, [24, 40, 0, 38, 31, 81, 33], ⟨68, true, (186661/1000000)⟩⟩, ⟨.polynomial 80, [15, 51, 93, 39, 45, 82, 44], ⟨268, true, (20667/200000)⟩⟩, ⟨.polynomial 58, [90, 42, 84, 40, 62, 83, 35], ⟨168, true, (37143/250000)⟩⟩, ⟨.polynomial 22, [34, 98, 10], ⟨39, true, (273341/500000)⟩⟩]
def state54 : List Endpoint := [⟨39, true, (273341/500000)⟩, ⟨168, true, (37143/250000)⟩, ⟨268, true, (20667/200000)⟩, ⟨68, true, (186661/1000000)⟩, ⟨47, true, (42061/200000)⟩, ⟨469, true, (21939/200000)⟩, ⟨257, true, (167541/1000000)⟩, ⟨269, true, (76747/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 23, [104, 3, 85], ⟨48, true, (372661/1000000)⟩⟩, ⟨.polynomial 59, [5, 100, 13], ⟨49, true, (53959/125000)⟩⟩, ⟨.polynomial 82, [36, 101, 11], ⟨89, true, (473019/1000000)⟩⟩, ⟨.polynomial 61, [98, 10, 8], ⟨249, true, (356189/1000000)⟩⟩, ⟨.polynomial 24, [10, 17, 88], ⟨125, true, (410507/1000000)⟩⟩, ⟨.polynomial 62, [65, 90, 6], ⟨148, true, (178489/500000)⟩⟩, ⟨.polynomial 27, [92, 18, 87], ⟨149, true, (314367/1000000)⟩⟩, ⟨.polynomial 83, [41, 72], ⟨278, true, (20957/125000)⟩⟩]
def state55 : List Endpoint := [⟨278, true, (20957/125000)⟩, ⟨149, true, (314367/1000000)⟩, ⟨148, true, (178489/500000)⟩, ⟨125, true, (410507/1000000)⟩, ⟨249, true, (356189/1000000)⟩, ⟨89, true, (473019/1000000)⟩, ⟨49, true, (53959/125000)⟩, ⟨48, true, (372661/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 65, [5, 85], ⟨289, true, (3248/15625)⟩⟩, ⟨.polynomial 66, [44, 52], ⟨36, true, (202221/1000000)⟩⟩, ⟨.polynomial 87, [28], ⟨123, true, (19419/200000)⟩⟩, ⟨.polynomial 35, [31], ⟨134, false, (648103/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [91, 107, 116, 51, 75, 1, 0], ⟨136, false, (211353/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [92, 108, 117, 52, 115, 23, 100], ⟨569, true, (63589/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,4, true⟩, [91, 107, 113, 50, 44, 88], ⟨47, false, (504787/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,8, false⟩, [92, 108, 114, 51, 120, 113, 31], ⟨378, true, (98257/1000000)⟩⟩]
def state56 : List Endpoint := [⟨378, true, (98257/1000000)⟩, ⟨47, false, (504787/1000000)⟩, ⟨569, true, (63589/500000)⟩, ⟨136, false, (211353/500000)⟩, ⟨134, false, (648103/1000000)⟩, ⟨123, true, (19419/200000)⟩, ⟨36, true, (202221/1000000)⟩, ⟨289, true, (3248/15625)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [93, 109, 115, 52, 16, 33], ⟨379, true, (55061/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [94, 110, 116, 53, 20, 19, 97], ⟨678, true, (54933/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [95, 111, 117, 54, 15, 9], ⟨789, true, (110427/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [92, 107, 113, 114, 112, 31, 101], ⟨679, true, (97769/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [81, 79, 52, 115, 85, 5], ⟨67, false, (263/625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [93, 26, 28, 116, 119, 111, 37], ⟨368, true, (47349/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [93, 103, 115, 35, 119, 42, 109], ⟨457, true, (82949/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [94, 104, 116, 36, 117, 42, 9], ⟨567, true, (28391/200000)⟩⟩]
def state57 : List Endpoint := [⟨567, true, (28391/200000)⟩, ⟨457, true, (82949/500000)⟩, ⟨368, true, (47349/500000)⟩, ⟨67, false, (263/625)⟩, ⟨679, true, (97769/1000000)⟩, ⟨789, true, (110427/1000000)⟩, ⟨678, true, (54933/500000)⟩, ⟨379, true, (55061/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨567, true, (28391/200000)⟩, ⟨457, true, (82949/500000)⟩, ⟨368, true, (47349/500000)⟩, ⟨67, false, (263/625)⟩, ⟨679, true, (97769/1000000)⟩, ⟨789, true, (110427/1000000)⟩, ⟨678, true, (54933/500000)⟩, ⟨379, true, (55061/500000)⟩, ⟨378, true, (98257/1000000)⟩, ⟨136, false, (211353/500000)⟩, ⟨134, false, (648103/1000000)⟩, ⟨123, true, (19419/200000)⟩, ⟨36, true, (202221/1000000)⟩, ⟨289, true, (3248/15625)⟩, ⟨278, true, (20957/125000)⟩, ⟨149, true, (314367/1000000)⟩, ⟨148, true, (178489/500000)⟩, ⟨125, true, (410507/1000000)⟩, ⟨249, true, (356189/1000000)⟩, ⟨89, true, (473019/1000000)⟩, ⟨49, true, (53959/125000)⟩, ⟨48, true, (372661/1000000)⟩, ⟨39, true, (273341/500000)⟩, ⟨168, true, (37143/250000)⟩, ⟨47, true, (42061/200000)⟩, ⟨469, true, (21939/200000)⟩, ⟨257, true, (167541/1000000)⟩, ⟨369, true, (115599/1000000)⟩, ⟨479, true, (128367/1000000)⟩, ⟨18, true, (95321/500000)⟩, ⟨14, true, (258477/1000000)⟩, ⟨389, true, (27253/250000)⟩, ⟨239, true, (132327/1000000)⟩, ⟨234, true, (19419/200000)⟩, ⟨347, true, (159117/500000)⟩, ⟨247, true, (324553/1000000)⟩, ⟨69, true, (345613/1000000)⟩, ⟨34, true, (193907/500000)⟩, ⟨29, true, (374287/1000000)⟩, ⟨24, true, (182873/500000)⟩, ⟨367, true, (129077/1000000)⟩, ⟨27, true, (188287/1000000)⟩, ⟨347, false, (6323/12500)⟩, ⟨467, true, (96157/1000000)⟩, ⟨146, true, (57703/500000)⟩, ⟨247, false, (138663/200000)⟩, ⟨167, true, (50861/500000)⟩, ⟨13, true, (279/1000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨27, false, (387433/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (173091646807217/251000000000000)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (460531675513/1000000000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 32, 36, 38, 39, 40, 41, 42, 46, 48, 50, 52, 53, 54, 55, 60, 61, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [42, 43, 40, 75, 91, 39, 41], ⟨26, true, (45029/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [43, 44, 41, 76, 48, 31, 85], ⟨16, true, (85291/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [54, 70, 72, 3, 82, 19], ⟨127, true, (5999/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [55, 71, 73, 4, 57, 13], ⟨347, false, (505837/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [55, 69, 32, 74, 43, 94, 42], ⟨27, true, (94219/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [56, 70, 33, 75, 42, 52, 27], ⟨37, true, (68771/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [57, 71, 34, 76, 93, 4, 42], ⟨67, true, (77481/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [58, 72, 35, 77, 28, 36, 26], ⟨78, true, (270639/1000000)⟩⟩]
def state58 : List Endpoint := [⟨78, true, (270639/1000000)⟩, ⟨67, true, (77481/500000)⟩, ⟨37, true, (68771/200000)⟩, ⟨27, true, (94219/500000)⟩, ⟨347, false, (505837/1000000)⟩, ⟨127, true, (5999/40000)⟩, ⟨16, true, (85291/500000)⟩, ⟨26, true, (45029/250000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(4,9,8), 6, 2,3, false⟩, [58, 72, 33, 77, 41, 89, 40], ⟨236, true, (19759/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,7, true⟩, [59, 73, 34, 78, 44, 23, 86], ⟨267, true, (67829/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [60, 74, 35, 79, 44, 18, 17], ⟨367, true, (323/2500)⟩⟩, ⟨.polynomial 38, [10, 98, 90], ⟨24, true, (91529/250000)⟩⟩, ⟨.polynomial 0, [7, 94, 89], ⟨29, true, (187219/500000)⟩⟩, ⟨.polynomial 39, [25, 100, 88], ⟨34, true, (388221/1000000)⟩⟩, ⟨.polynomial 1, [8, 96, 21], ⟨39, true, (546977/1000000)⟩⟩, ⟨.polynomial 68, [8, 97, 19], ⟨69, true, (345731/1000000)⟩⟩]
def state59 : List Endpoint := [⟨69, true, (345731/1000000)⟩, ⟨39, true, (546977/1000000)⟩, ⟨34, true, (388221/1000000)⟩, ⟨29, true, (187219/500000)⟩, ⟨24, true, (91529/250000)⟩, ⟨367, true, (323/2500)⟩, ⟨267, true, (67829/500000)⟩, ⟨236, true, (19759/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 40, [8, 98, 21], ⟨89, true, (237033/500000)⟩⟩, ⟨.polynomial 41, [96, 7, 60], ⟨247, true, (64963/200000)⟩⟩, ⟨.polynomial 42, [44, 15, 86], ⟨125, true, (102629/250000)⟩⟩, ⟨.polynomial 43, [94, 8, 62], ⟨347, true, (318357/1000000)⟩⟩, ⟨.polynomial 70, [68, 27, 85], ⟨139, true, (2989/8000)⟩⟩, ⟨.polynomial 2, [22, 91, 89], ⟨145, true, (175949/500000)⟩⟩, ⟨.polynomial 45, [90, 22, 68], ⟨156, true, (336677/1000000)⟩⟩, ⟨.polynomial 72, [114, 97, 9, 104, 83], ⟨234, true, (48589/500000)⟩⟩]
def state60 : List Endpoint := [⟨234, true, (48589/500000)⟩, ⟨156, true, (336677/1000000)⟩, ⟨145, true, (175949/500000)⟩, ⟨139, true, (2989/8000)⟩, ⟨347, true, (318357/1000000)⟩, ⟨125, true, (102629/250000)⟩, ⟨247, true, (64963/200000)⟩, ⟨89, true, (237033/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 47, [115, 55, 9, 105, 84], ⟨239, true, (13247/100000)⟩⟩, ⟨.polynomial 73, [98, 52, 4, 27, 34], ⟨389, true, (21827/200000)⟩⟩, ⟨.polynomial 85, [73, 42, 56, 99, 36], ⟨18, true, (47691/250000)⟩⟩, ⟨.polynomial 8, [107, 95, 8, 97, 79], ⟨127, true, (149977/1000000)⟩⟩, ⟨.polynomial 75, [52, 105, 110, 10, 77], ⟨479, true, (128451/1000000)⟩⟩, ⟨.polynomial 51, [14, 106, 111, 4, 90], ⟨379, true, (110193/1000000)⟩⟩, ⟨.polynomial 76, [17, 101, 115, 48, 88], ⟨259, true, (160733/1000000)⟩⟩, ⟨.polynomial 77, [113, 44, 14, 108, 92], ⟨789, true, (110597/1000000)⟩⟩]
def state61 : List Endpoint := [⟨789, true, (110597/1000000)⟩, ⟨259, true, (160733/1000000)⟩, ⟨379, true, (110193/1000000)⟩, ⟨479, true, (128451/1000000)⟩, ⟨127, true, (149977/1000000)⟩, ⟨18, true, (47691/250000)⟩, ⟨389, true, (21827/200000)⟩, ⟨239, true, (13247/100000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨789, true, (110597/1000000)⟩, ⟨259, true, (160733/1000000)⟩, ⟨379, true, (110193/1000000)⟩, ⟨479, true, (128451/1000000)⟩, ⟨127, true, (149977/1000000)⟩, ⟨18, true, (47691/250000)⟩, ⟨389, true, (21827/200000)⟩, ⟨239, true, (13247/100000)⟩, ⟨234, true, (48589/500000)⟩, ⟨156, true, (336677/1000000)⟩, ⟨145, true, (175949/500000)⟩, ⟨347, true, (318357/1000000)⟩, ⟨247, true, (64963/200000)⟩, ⟨69, true, (345731/1000000)⟩, ⟨34, true, (388221/1000000)⟩, ⟨29, true, (187219/500000)⟩, ⟨24, true, (91529/250000)⟩, ⟨367, true, (323/2500)⟩, ⟨267, true, (67829/500000)⟩, ⟨236, true, (19759/200000)⟩, ⟨78, true, (270639/1000000)⟩, ⟨37, true, (68771/200000)⟩, ⟨27, true, (94219/500000)⟩, ⟨347, false, (505837/1000000)⟩, ⟨26, true, (45029/250000)⟩, ⟨457, true, (82949/500000)⟩, ⟨368, true, (47349/500000)⟩, ⟨67, false, (263/625)⟩, ⟨678, true, (54933/500000)⟩, ⟨134, false, (648103/1000000)⟩, ⟨123, true, (19419/200000)⟩, ⟨149, true, (314367/1000000)⟩, ⟨49, true, (53959/125000)⟩, ⟨168, true, (37143/250000)⟩, ⟨14, true, (258477/1000000)⟩, ⟨467, true, (96157/1000000)⟩, ⟨146, true, (57703/500000)⟩, ⟨247, false, (138663/200000)⟩, ⟨167, true, (50861/500000)⟩, ⟨13, true, (279/1000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨27, false, (387433/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (173091646807217/251000000000000)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (460531675513/1000000000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 31, 33, 34, 35, 38, 42, 43, 47, 52, 55, 62, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 86, [26, 32, 56, 14, 6, 79, 51], ⟨369, true, (23143/200000)⟩⟩, ⟨.polynomial 53, [20, 32, 0, 73, 8, 37, 30], ⟨269, true, (76831/500000)⟩⟩, ⟨.polynomial 14, [60, 74, 71, 12, 3, 64, 45], ⟨257, true, (10473/62500)⟩⟩, ⟨.polynomial 15, [4, 82, 80, 74, 18, 67, 57], ⟨469, true, (13717/125000)⟩⟩, ⟨.polynomial 54, [85, 66, 82, 15, 43, 29, 49], ⟨47, true, (42069/200000)⟩⟩, ⟨.polynomial 57, [19, 33, 0, 31, 26, 66, 28], ⟨68, true, (93459/500000)⟩⟩, ⟨.polynomial 80, [14, 39, 78, 32, 36, 67, 35], ⟨268, true, (103441/1000000)⟩⟩, ⟨.polynomial 58, [75, 35, 69, 33, 47, 68, 30], ⟨168, true, (29739/200000)⟩⟩]
def state62 : List Endpoint := [⟨168, true, (29739/200000)⟩, ⟨268, true, (103441/1000000)⟩, ⟨68, true, (93459/500000)⟩, ⟨47, true, (42069/200000)⟩, ⟨469, true, (13717/125000)⟩, ⟨257, true, (10473/62500)⟩, ⟨269, true, (76831/500000)⟩, ⟨369, true, (23143/200000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 22, [29, 82, 10], ⟨39, true, (68381/125000)⟩⟩, ⟨.polynomial 23, [88, 3, 70], ⟨48, true, (186459/500000)⟩⟩, ⟨.polynomial 59, [5, 84, 13], ⟨49, true, (107949/250000)⟩⟩, ⟨.polynomial 82, [31, 85, 11], ⟨89, true, (118559/250000)⟩⟩, ⟨.polynomial 61, [83, 10, 8], ⟨249, true, (178199/500000)⟩⟩, ⟨.polynomial 24, [10, 17, 73], ⟨125, true, (82109/200000)⟩⟩, ⟨.polynomial 27, [76, 17, 71], ⟨149, true, (314451/1000000)⟩⟩, ⟨.polynomial 83, [35, 56], ⟨278, true, (168141/1000000)⟩⟩]
def state63 : List Endpoint := [⟨278, true, (168141/1000000)⟩, ⟨149, true, (314451/1000000)⟩, ⟨125, true, (82109/200000)⟩, ⟨249, true, (178199/500000)⟩, ⟨89, true, (118559/250000)⟩, ⟨49, true, (107949/250000)⟩, ⟨48, true, (186459/500000)⟩, ⟨39, true, (68381/125000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 66, [37, 43], ⟨36, true, (202413/1000000)⟩⟩, ⟨.polynomial 87, [25], ⟨123, true, (48589/500000)⟩⟩, ⟨.polynomial 35, [28], ⟨134, false, (324051/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [74, 90, 98, 43, 58, 1, 0], ⟨136, false, (211347/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [75, 91, 99, 44, 97, 21, 83], ⟨569, true, (63599/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,4, true⟩, [74, 90, 95, 43, 37, 71], ⟨47, false, (504727/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,8, false⟩, [75, 91, 96, 44, 102, 95, 28], ⟨378, true, (49151/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [76, 92, 97, 45, 14, 30], ⟨379, true, (22041/200000)⟩⟩]
def state64 : List Endpoint := [⟨379, true, (22041/200000)⟩, ⟨378, true, (49151/500000)⟩, ⟨47, false, (504727/1000000)⟩, ⟨569, true, (63599/500000)⟩, ⟨136, false, (211347/500000)⟩, ⟨134, false, (324051/500000)⟩, ⟨123, true, (48589/500000)⟩, ⟨36, true, (202413/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [77, 93, 98, 46, 18, 17, 80], ⟨678, true, (4397/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [74, 89, 95, 96, 94, 28, 83], ⟨679, true, (4889/50000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [63, 61, 44, 97, 67, 4], ⟨67, false, (420757/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [75, 23, 25, 98, 100, 93, 33], ⟨368, true, (94711/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [75, 85, 97, 32, 98, 37, 7], ⟨567, true, (35491/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [52, 64, 46, 96, 112, 45, 51], ⟨26, true, (36061/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [53, 65, 47, 97, 69, 64, 106], ⟨16, true, (170623/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [75, 91, 93, 56, 103, 17], ⟨127, true, (74991/500000)⟩⟩]
def state65 : List Endpoint := [⟨127, true, (74991/500000)⟩, ⟨16, true, (170623/1000000)⟩, ⟨26, true, (36061/200000)⟩, ⟨567, true, (35491/250000)⟩, ⟨368, true, (94711/1000000)⟩, ⟨67, false, (420757/1000000)⟩, ⟨679, true, (4889/50000)⟩, ⟨678, true, (4397/40000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [76, 92, 94, 57, 78, 13], ⟨347, false, (126459/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [76, 90, 36, 95, 49, 115, 48], ⟨27, true, (11783/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [77, 91, 37, 96, 48, 73, 25], ⟨37, true, (85997/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [78, 92, 38, 97, 114, 4, 48], ⟨67, true, (38751/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [79, 93, 39, 98, 26, 41, 24], ⟨78, true, (270973/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,3, false⟩, [79, 93, 33, 98, 45, 110, 44], ⟨236, true, (3953/40000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,7, true⟩, [80, 94, 34, 99, 50, 22, 107], ⟨267, true, (67887/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [81, 95, 35, 100, 50, 16, 15], ⟨367, true, (129261/1000000)⟩⟩]
def state66 : List Endpoint := [⟨367, true, (129261/1000000)⟩, ⟨267, true, (67887/500000)⟩, ⟨236, true, (3953/40000)⟩, ⟨78, true, (270973/1000000)⟩, ⟨67, true, (38751/250000)⟩, ⟨37, true, (85997/250000)⟩, ⟨27, true, (11783/62500)⟩, ⟨347, false, (126459/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨367, true, (129261/1000000)⟩, ⟨267, true, (67887/500000)⟩, ⟨236, true, (3953/40000)⟩, ⟨78, true, (270973/1000000)⟩, ⟨67, true, (38751/250000)⟩, ⟨37, true, (85997/250000)⟩, ⟨27, true, (11783/62500)⟩, ⟨347, false, (126459/250000)⟩, ⟨127, true, (74991/500000)⟩, ⟨26, true, (36061/200000)⟩, ⟨567, true, (35491/250000)⟩, ⟨368, true, (94711/1000000)⟩, ⟨67, false, (420757/1000000)⟩, ⟨679, true, (4889/50000)⟩, ⟨678, true, (4397/40000)⟩, ⟨379, true, (22041/200000)⟩, ⟨136, false, (211347/500000)⟩, ⟨134, false, (324051/500000)⟩, ⟨123, true, (48589/500000)⟩, ⟨36, true, (202413/1000000)⟩, ⟨149, true, (314451/1000000)⟩, ⟨249, true, (178199/500000)⟩, ⟨49, true, (107949/250000)⟩, ⟨168, true, (29739/200000)⟩, ⟨47, true, (42069/200000)⟩, ⟨257, true, (10473/62500)⟩, ⟨369, true, (23143/200000)⟩, ⟨389, true, (21827/200000)⟩, ⟨145, true, (175949/500000)⟩, ⟨457, true, (82949/500000)⟩, ⟨14, true, (258477/1000000)⟩, ⟨467, true, (96157/1000000)⟩, ⟨146, true, (57703/500000)⟩, ⟨167, true, (50861/500000)⟩, ⟨13, true, (279/1000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨27, false, (387433/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (173091646807217/251000000000000)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (460531675513/1000000000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 25, 27, 29, 32, 35, 37, 39, 46, 50, 65, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 38, [9, 72, 64], ⟨24, true, (73261/200000)⟩⟩, ⟨.polynomial 0, [7, 68, 63], ⟨29, true, (5852/15625)⟩⟩, ⟨.polynomial 39, [21, 74, 63], ⟨34, true, (388413/1000000)⟩⟩, ⟨.polynomial 1, [8, 70, 18], ⟨39, true, (547193/1000000)⟩⟩, ⟨.polynomial 68, [8, 71, 17], ⟨69, true, (43223/125000)⟩⟩, ⟨.polynomial 41, [69, 6, 36], ⟨247, true, (324931/1000000)⟩⟩, ⟨.polynomial 42, [31, 14, 60], ⟨125, true, (8211/20000)⟩⟩, ⟨.polynomial 43, [68, 7, 38], ⟨347, true, (159209/500000)⟩⟩]
def state67 : List Endpoint := [⟨347, true, (159209/500000)⟩, ⟨125, true, (8211/20000)⟩, ⟨247, true, (324931/1000000)⟩, ⟨69, true, (43223/125000)⟩, ⟨39, true, (547193/1000000)⟩, ⟨34, true, (388413/1000000)⟩, ⟨29, true, (5852/15625)⟩, ⟨24, true, (73261/200000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 70, [43, 23, 59], ⟨139, true, (93427/250000)⟩⟩, ⟨.polynomial 45, [63, 19, 42], ⟨156, true, (168343/500000)⟩⟩, ⟨.polynomial 72, [86, 70, 7, 76, 56], ⟨234, true, (1519/15625)⟩⟩, ⟨.polynomial 47, [87, 38, 7, 77, 57], ⟨239, true, (132539/1000000)⟩⟩, ⟨.polynomial 73, [71, 38, 3, 23, 28], ⟨389, true, (54597/500000)⟩⟩, ⟨.polynomial 8, [78, 67, 6, 69, 52], ⟨127, true, (149983/1000000)⟩⟩, ⟨.polynomial 75, [38, 76, 81, 8, 50], ⟨479, true, (16061/125000)⟩⟩, ⟨.polynomial 51, [11, 77, 82, 3, 62], ⟨379, true, (110239/1000000)⟩⟩]
def state68 : List Endpoint := [⟨379, true, (110239/1000000)⟩, ⟨479, true, (16061/125000)⟩, ⟨127, true, (149983/1000000)⟩, ⟨389, true, (54597/500000)⟩, ⟨239, true, (132539/1000000)⟩, ⟨234, true, (1519/15625)⟩, ⟨156, true, (168343/500000)⟩, ⟨139, true, (93427/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 76, [14, 73, 86, 37, 60], ⟨259, true, (160813/1000000)⟩⟩, ⟨.polynomial 86, [28, 39, 67, 14, 4, 89, 62], ⟨369, true, (115769/1000000)⟩⟩, ⟨.polynomial 53, [20, 38, 0, 83, 6, 50, 35], ⟨269, true, (7687/50000)⟩⟩, ⟨.polynomial 14, [71, 84, 81, 47, 2, 75, 57], ⟨257, true, (167581/1000000)⟩⟩, ⟨.polynomial 15, [3, 92, 90, 84, 18, 78, 68], ⟨469, true, (109759/1000000)⟩⟩, ⟨.polynomial 54, [95, 77, 92, 13, 55, 50, 61], ⟨47, true, (52591/250000)⟩⟩, ⟨.polynomial 57, [19, 36, 0, 33, 27, 77, 29], ⟨68, true, (93519/500000)⟩⟩, ⟨.polynomial 80, [12, 46, 88, 34, 41, 78, 40], ⟨268, true, (103489/1000000)⟩⟩]
def state69 : List Endpoint := [⟨268, true, (103489/1000000)⟩, ⟨68, true, (93519/500000)⟩, ⟨47, true, (52591/250000)⟩, ⟨469, true, (109759/1000000)⟩, ⟨257, true, (167581/1000000)⟩, ⟨269, true, (7687/50000)⟩, ⟨369, true, (115769/1000000)⟩, ⟨259, true, (160813/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨268, true, (103489/1000000)⟩, ⟨68, true, (93519/500000)⟩, ⟨47, true, (52591/250000)⟩, ⟨469, true, (109759/1000000)⟩, ⟨257, true, (167581/1000000)⟩, ⟨269, true, (7687/50000)⟩, ⟨259, true, (160813/1000000)⟩, ⟨379, true, (110239/1000000)⟩, ⟨479, true, (16061/125000)⟩, ⟨127, true, (149983/1000000)⟩, ⟨389, true, (54597/500000)⟩, ⟨239, true, (132539/1000000)⟩, ⟨156, true, (168343/500000)⟩, ⟨347, true, (159209/500000)⟩, ⟨247, true, (324931/1000000)⟩, ⟨69, true, (43223/125000)⟩, ⟨34, true, (388413/1000000)⟩, ⟨29, true, (5852/15625)⟩, ⟨24, true, (73261/200000)⟩, ⟨367, true, (129261/1000000)⟩, ⟨78, true, (270973/1000000)⟩, ⟨37, true, (85997/250000)⟩, ⟨27, true, (11783/62500)⟩, ⟨347, false, (126459/250000)⟩, ⟨26, true, (36061/200000)⟩, ⟨67, false, (420757/1000000)⟩, ⟨134, false, (324051/500000)⟩, ⟨457, true, (82949/500000)⟩, ⟨14, true, (258477/1000000)⟩, ⟨467, true, (96157/1000000)⟩, ⟨167, true, (50861/500000)⟩, ⟨13, true, (279/1000)⟩, ⟨27, false, (387433/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (173091646807217/251000000000000)⟩, ⟨38, false, (460531675513/1000000000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 16, 18, 19, 21, 22, 23, 24, 27, 29, 30, 31, 33, 36, 41, 53, 54, 55, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 22, [21, 59, 7], ⟨39, true, (547227/1000000)⟩⟩, ⟨.polynomial 24, [5, 10, 48], ⟨125, true, (102641/250000)⟩⟩, ⟨.polynomial 83, [22, 34], ⟨278, true, (168349/1000000)⟩⟩, ⟨.polynomial 66, [24, 28], ⟨36, true, (101253/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [46, 60, 68, 28, 66, 10, 54], ⟨569, true, (127209/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,8, false⟩, [46, 59, 64, 27, 70, 63, 15], ⟨378, true, (24581/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [47, 60, 65, 28, 5, 17], ⟨379, true, (22049/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [48, 61, 66, 29, 8, 7, 50], ⟨678, true, (1718/15625)⟩⟩]
def state70 : List Endpoint := [⟨678, true, (1718/15625)⟩, ⟨379, true, (22049/200000)⟩, ⟨378, true, (24581/250000)⟩, ⟨569, true, (127209/1000000)⟩, ⟨36, true, (101253/500000)⟩, ⟨278, true, (168349/1000000)⟩, ⟨125, true, (102641/250000)⟩, ⟨39, true, (547227/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [47, 59, 63, 64, 62, 16, 53], ⟨679, true, (19557/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [47, 12, 14, 65, 67, 61, 19], ⟨368, true, (47359/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [47, 54, 64, 19, 65, 22, 5], ⟨567, true, (8873/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [34, 40, 30, 64, 42, 39, 72], ⟨16, true, (170643/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [47, 59, 61, 39, 69, 10], ⟨127, true, (29997/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [47, 57, 21, 62, 31, 80, 30], ⟨27, true, (5893/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [48, 58, 22, 63, 30, 45, 13], ⟨37, true, (86013/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [49, 59, 23, 64, 79, 3, 30], ⟨67, true, (155023/1000000)⟩⟩]
def state71 : List Endpoint := [⟨67, true, (155023/1000000)⟩, ⟨37, true, (86013/250000)⟩, ⟨27, true, (5893/31250)⟩, ⟨127, true, (29997/200000)⟩, ⟨16, true, (170643/1000000)⟩, ⟨567, true, (8873/62500)⟩, ⟨368, true, (47359/500000)⟩, ⟨679, true, (19557/200000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨67, true, (155023/1000000)⟩, ⟨37, true, (86013/250000)⟩, ⟨27, true, (5893/31250)⟩, ⟨127, true, (29997/200000)⟩, ⟨567, true, (8873/62500)⟩, ⟨368, true, (47359/500000)⟩, ⟨679, true, (19557/200000)⟩, ⟨678, true, (1718/15625)⟩, ⟨379, true, (22049/200000)⟩, ⟨378, true, (24581/250000)⟩, ⟨36, true, (101253/500000)⟩, ⟨278, true, (168349/1000000)⟩, ⟨47, true, (52591/250000)⟩, ⟨469, true, (109759/1000000)⟩, ⟨257, true, (167581/1000000)⟩, ⟨389, true, (54597/500000)⟩, ⟨347, true, (159209/500000)⟩, ⟨247, true, (324931/1000000)⟩, ⟨347, false, (126459/250000)⟩, ⟨134, false, (324051/500000)⟩, ⟨457, true, (82949/500000)⟩, ⟨467, true, (96157/1000000)⟩, ⟨167, true, (50861/500000)⟩, ⟨13, true, (279/1000)⟩, ⟨27, false, (387433/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨38, false, (460531675513/1000000000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 18, 19, 20, 26, 29, 30, 39, 42, 43, 45, 46, 47, 48, 49, 51, 52, 56, 57, 59, 60, 61, 62, 63, 64, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 84] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(4,9,8), 6, 2,7, true⟩, [25, 30, 13, 35, 17, 11, 39], ⟨267, true, (8489/62500)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [26, 31, 14, 36, 17, 10, 9], ⟨367, true, (12929/100000)⟩⟩, ⟨.polynomial 0, [4, 46, 41], ⟨29, true, (23411/62500)⟩⟩, ⟨.polynomial 39, [13, 51, 41], ⟨34, true, (194253/500000)⟩⟩, ⟨.polynomial 1, [5, 48, 12], ⟨39, true, (547297/1000000)⟩⟩, ⟨.polynomial 68, [5, 49, 11], ⟨69, true, (21613/62500)⟩⟩, ⟨.polynomial 41, [47, 5, 27], ⟨247, true, (324981/1000000)⟩⟩, ⟨.polynomial 42, [21, 10, 41], ⟨125, true, (205283/500000)⟩⟩]
def state72 : List Endpoint := [⟨125, true, (205283/500000)⟩, ⟨247, true, (324981/1000000)⟩, ⟨69, true, (21613/62500)⟩, ⟨39, true, (547297/1000000)⟩, ⟨34, true, (194253/500000)⟩, ⟨29, true, (23411/62500)⟩, ⟨367, true, (12929/100000)⟩, ⟨267, true, (8489/62500)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 43, [46, 6, 29], ⟨347, true, (318447/1000000)⟩⟩, ⟨.polynomial 44, [30, 44, 16], ⟨478, true, (299109/1000000)⟩⟩, ⟨.polynomial 45, [44, 14, 32], ⟨156, true, (33669/100000)⟩⟩, ⟨.polynomial 47, [61, 26, 6, 54, 39], ⟨239, true, (33143/250000)⟩⟩, ⟨.polynomial 8, [54, 46, 4, 48, 38], ⟨127, true, (74993/500000)⟩⟩, ⟨.polynomial 75, [25, 52, 57, 6, 37], ⟨479, true, (25701/200000)⟩⟩, ⟨.polynomial 51, [9, 53, 58, 2, 43], ⟨379, true, (110261/1000000)⟩⟩, ⟨.polynomial 54, [64, 51, 62, 6, 38, 35, 42], ⟨47, true, (105187/500000)⟩⟩]
def state73 : List Endpoint := [⟨47, true, (105187/500000)⟩, ⟨379, true, (110261/1000000)⟩, ⟨479, true, (25701/200000)⟩, ⟨127, true, (74993/500000)⟩, ⟨239, true, (33143/250000)⟩, ⟨156, true, (33669/100000)⟩, ⟨478, true, (299109/1000000)⟩, ⟨347, true, (318447/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨47, true, (105187/500000)⟩, ⟨379, true, (110261/1000000)⟩, ⟨479, true, (25701/200000)⟩, ⟨127, true, (74993/500000)⟩, ⟨156, true, (33669/100000)⟩, ⟨478, true, (299109/1000000)⟩, ⟨69, true, (21613/62500)⟩, ⟨34, true, (194253/500000)⟩, ⟨29, true, (23411/62500)⟩, ⟨37, true, (86013/250000)⟩, ⟨368, true, (47359/500000)⟩, ⟨678, true, (1718/15625)⟩, ⟨347, false, (126459/250000)⟩, ⟨134, false, (324051/500000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 5, 6, 10, 12, 13, 17, 21, 23, 34, 35, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 59, 60, 61, 62, 64, 66] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 57, [7, 11, 0, 10, 9, 19, 12], ⟨68, true, (23387/125000)⟩⟩, ⟨.polynomial 22, [10, 26, 2], ⟨39, true, (547313/1000000)⟩⟩, ⟨.polynomial 23, [30, 1, 21], ⟨48, true, (46637/125000)⟩⟩, ⟨.polynomial 25, [6, 25, 18], ⟨129, true, (167993/500000)⟩⟩, ⟨.polynomial 27, [24, 6, 19], ⟨149, true, (62901/200000)⟩⟩]
def state74 : List Endpoint := [⟨149, true, (62901/200000)⟩, ⟨129, true, (167993/500000)⟩, ⟨48, true, (46637/125000)⟩, ⟨39, true, (547313/1000000)⟩, ⟨68, true, (23387/125000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-23411/62500),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-547313/1000000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-46637/125000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((324051/500000),[])]
def factor6 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-62901/200000),[])]
def factor7 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-33669/100000),[])]
def factor8 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-299109/1000000),[])]
def factor9 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-23387/125000),[])]
def factor14 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-21613/62500),[])]
def factor15 : Polynomial := [(1,[5]),(-1,[3])]
def factor16 : Polynomial := [(1,[2]),(-1,[4])]
def factor17 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (4,5,1,8) [6, 7] false
end CoordinateRelation25
def factor25 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), ((32/125),[]), (-1,[11]), (-1,[5, 10]), (1,[3, 10])]
namespace CoordinateRelation26
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation26
def factor26 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor27 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-279/1000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-167993/500000),[])]
def factor31 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor34 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor35 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor36 : Polynomial := [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12]), ((-93/1000),[])]
namespace CoordinateRelation37
def rel : Relation := Relation.quad (4,5,9,8) [6] false
end CoordinateRelation37
def factor37 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (-1,[10, 13]), (1,[3, 10]), (1,[11, 12]), (-1,[11])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state74, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨29, true, (23411/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((23411/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (547313/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((547313/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (46637/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((46637/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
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
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (324051/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((324051/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (62901/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((62901/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (33669/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((33669/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (299109/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((299109/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (23387/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((23387/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (21613/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((21613/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation24.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation24.rel.index facts true).getD [] = (CoordinateRelation24.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.rel.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,1,8) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation25.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation25.rel.index facts true).getD [] = (CoordinateRelation25.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.rel.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation26.terms (by simpa [CoordinateRelation26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (167993/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((167993/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨689, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,8,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,5,9,8) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation37.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation37.rel.index facts true).getD [] = (CoordinateRelation37.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation37.rel.terms) hs (by decide +kernel) hr
    unfold factor37
    norm_num [CoordinateRelation37.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((38091/250000),(88777/200000)), ((15047/62500),(254777/500000)), ((277707/500000),(105821/125000)), ((517959/1000000),(189623/250000)), ((277707/500000),(105821/125000)), ((517959/1000000),(432203/500000)), ((483143/1000000),(846673/1000000)), ((335987/1000000),(618827/1000000)), ((97863/500000),(108013/250000)), ((37957/62500),(41331/50000)), ((757261/1000000),1), ((38091/250000),(181469/500000)), ((160697/1000000),(13027/25000)), ((663/800),1)]

def box0 : Box := [((31/251),(470329/1000000)), ((211541/1000000),(31657/55000)), ((268831/500000),(873751/1000000)), ((496601/1000000),(404873/500000)), ((529671/1000000),(220/251)), ((460123/1000000),(220/251)), ((196679/500000),(220/251)), ((128099/500000),(733331/1000000)), ((166641/1000000),(156321/250000)), ((553123/1000000),(220/251)), ((35877/50000),1), ((139859/1000000),(56479/125000)), ((31/251),(558181/1000000)), ((779133/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(211541/1000000)⟩, ⟨1,2,true,(268831/500000)⟩, ⟨2,3,true,(496601/1000000)⟩, ⟨3,11,true,(139859/1000000)⟩, ⟨4,2,false,(873751/1000000)⟩, ⟨4,10,true,(35877/50000)⟩, ⟨5,3,false,(404873/500000)⟩, ⟨6,13,true,(779133/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmpmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(470329/1000000)), ((211541/1000000),(31657/55000)), ((268831/500000),(873751/1000000)), ((496601/1000000),(404873/500000)), ((529671/1000000),(220/251)), ((460123/1000000),(220/251)), ((84361/200000),(220/251)), ((158517/500000),(337413/500000)), ((167497/1000000),(241067/500000)), ((559201/1000000),(220/251)), ((35877/50000),1), ((139859/1000000),(56479/125000)), ((31/251),(558181/1000000)), ((779133/1000000),1)]
def cutGroup1 : List Cut := [⟨7,7,false,(89731/125000)⟩, ⟨8,8,false,(290819/500000)⟩, ⟨9,9,true,(559201/1000000)⟩, ⟨10,7,false,(337413/500000)⟩, ⟨11,8,true,(167497/1000000)⟩, ⟨12,8,false,(241067/500000)⟩, ⟨13,7,true,(158517/500000)⟩, ⟨14,6,true,(84361/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((70219/500000),(470329/1000000)), ((211541/1000000),(31657/55000)), ((268831/500000),(861051/1000000)), ((496601/1000000),(404873/500000)), ((529671/1000000),(861051/1000000)), ((496601/1000000),(873907/1000000)), ((84361/200000),(220/251)), ((158517/500000),(337413/500000)), ((167497/1000000),(241067/500000)), ((559201/1000000),(220/251)), ((35877/50000),1), ((70219/500000),(56479/125000)), ((63397/500000),(558181/1000000)), ((779133/1000000),1)]
def cutGroup2 : List Cut := [⟨15,5,true,(496601/1000000)⟩, ⟨16,4,false,(873751/1000000)⟩, ⟨17,0,true,(70219/500000)⟩, ⟨18,11,true,(70219/500000)⟩, ⟨19,2,false,(861051/1000000)⟩, ⟨20,4,false,(861051/1000000)⟩, ⟨21,5,false,(873907/1000000)⟩, ⟨22,12,true,(63397/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((8949/62500),(459977/1000000)), ((109093/500000),(540597/1000000)), ((540959/1000000),(861051/1000000)), ((256767/500000),(404873/500000)), ((540959/1000000),(861051/1000000)), ((496601/1000000),(873907/1000000)), ((84361/200000),(220/251)), ((158517/500000),(337413/500000)), ((167497/1000000),(241067/500000)), ((559201/1000000),(220/251)), ((35877/50000),1), ((70219/500000),(399747/1000000)), ((63397/500000),(558181/1000000)), ((779133/1000000),1)]
def cutGroup3 : List Cut := [⟨23,1,false,(540597/1000000)⟩, ⟨24,0,false,(459977/1000000)⟩, ⟨24,4,true,(540959/1000000)⟩, ⟨25,11,false,(399747/1000000)⟩, ⟨26,2,true,(540959/1000000)⟩, ⟨27,0,true,(8949/62500)⟩, ⟨0,1,true,(109093/500000)⟩, ⟨2,3,true,(256767/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((8949/62500),(459977/1000000)), ((109093/500000),(540597/1000000)), ((540959/1000000),(107521/125000)), ((256767/500000),(388331/500000)), ((540959/1000000),(861051/1000000)), ((496601/1000000),(873907/1000000)), ((84361/200000),(220/251)), ((158517/500000),(337413/500000)), ((167497/1000000),(241067/500000)), ((559201/1000000),(220/251)), ((737819/1000000),1), ((18083/125000),(399747/1000000)), ((64287/500000),(535427/1000000)), ((813283/1000000),1)]
def cutGroup4 : List Cut := [⟨28,12,false,(535427/1000000)⟩, ⟨29,12,true,(127271/1000000)⟩, ⟨3,11,true,(18083/125000)⟩, ⟨30,12,true,(64287/500000)⟩, ⟨4,2,false,(107521/125000)⟩, ⟨4,10,true,(737819/1000000)⟩, ⟨5,3,false,(388331/500000)⟩, ⟨6,13,true,(813283/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((8949/62500),(459977/1000000)), ((109093/500000),(540597/1000000)), ((540959/1000000),(107521/125000)), ((256767/500000),(388331/500000)), ((540959/1000000),(861051/1000000)), ((496601/1000000),(436517/500000)), ((84361/200000),(21563/25000)), ((158517/500000),(5121/8000)), ((43989/250000),(88907/200000)), ((592437/1000000),(20903/25000)), ((737819/1000000),1), ((18083/125000),(399747/1000000)), ((64287/500000),(535427/1000000)), ((813283/1000000),1)]
def cutGroup5 : List Cut := [⟨31,5,false,(436517/500000)⟩, ⟨32,6,false,(21563/25000)⟩, ⟨33,9,false,(436517/500000)⟩, ⟨34,9,false,(20903/25000)⟩, ⟨9,9,true,(592437/1000000)⟩, ⟨10,7,false,(5121/8000)⟩, ⟨11,8,true,(43989/250000)⟩, ⟨12,8,false,(88907/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((144863/1000000),(459977/1000000)), ((109093/500000),(540597/1000000)), ((540959/1000000),(426401/500000)), ((256767/500000),(388331/500000)), ((540959/1000000),(426401/500000)), ((256767/500000),(436517/500000)), ((86353/200000),(21563/25000)), ((41363/125000),(5121/8000)), ((43989/250000),(88907/200000)), ((592437/1000000),(20903/25000)), ((737819/1000000),1), ((144863/1000000),(399747/1000000)), ((64287/500000),(535427/1000000)), ((813283/1000000),1)]
def cutGroup6 : List Cut := [⟨13,7,true,(41363/125000)⟩, ⟨14,6,true,(86353/200000)⟩, ⟨15,5,true,(256767/500000)⟩, ⟨16,4,false,(107521/125000)⟩, ⟨17,0,true,(144863/1000000)⟩, ⟨18,11,true,(144863/1000000)⟩, ⟨19,2,false,(426401/500000)⟩, ⟨20,4,false,(426401/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((29309/200000),(454141/1000000)), ((15047/62500),(130257/250000)), ((544369/1000000),(426401/500000)), ((256767/500000),(388331/500000)), ((544369/1000000),(426401/500000)), ((256767/500000),(217897/250000)), ((86353/200000),(21563/25000)), ((41363/125000),(5121/8000)), ((43989/250000),(88907/200000)), ((592437/1000000),(20903/25000)), ((737819/1000000),1), ((144863/1000000),(37589/100000)), ((64287/500000),(535427/1000000)), ((813283/1000000),1)]
def cutGroup7 : List Cut := [⟨21,5,false,(217897/250000)⟩, ⟨23,1,false,(130257/250000)⟩, ⟨24,0,false,(454141/1000000)⟩, ⟨24,4,true,(544369/1000000)⟩, ⟨25,11,false,(37589/100000)⟩, ⟨26,2,true,(544369/1000000)⟩, ⟨27,0,true,(29309/200000)⟩, ⟨0,1,true,(15047/62500)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((29309/200000),(454141/1000000)), ((15047/62500),(130257/250000)), ((549353/1000000),(212783/250000)), ((517959/1000000),(189623/250000)), ((544369/1000000),(426401/500000)), ((256767/500000),(217897/250000)), ((86353/200000),(21563/25000)), ((41363/125000),(5121/8000)), ((43989/250000),(88907/200000)), ((592437/1000000),(20903/25000)), ((757261/1000000),1), ((37987/250000),(37589/100000)), ((160697/1000000),(65737/125000)), ((813283/1000000),1)]
def cutGroup8 : List Cut := [⟨1,2,true,(549353/1000000)⟩, ⟨2,3,true,(517959/1000000)⟩, ⟨28,12,false,(65737/125000)⟩, ⟨3,11,true,(37987/250000)⟩, ⟨30,12,true,(160697/1000000)⟩, ⟨4,2,false,(212783/250000)⟩, ⟨4,10,true,(757261/1000000)⟩, ⟨5,3,false,(189623/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((29309/200000),(454141/1000000)), ((15047/62500),(130257/250000)), ((549353/1000000),(212783/250000)), ((517959/1000000),(189623/250000)), ((544369/1000000),(426401/500000)), ((256767/500000),(216407/250000)), ((86353/200000),(846673/1000000)), ((41363/125000),(618827/1000000)), ((97863/500000),(88907/200000)), ((37957/62500),(41331/50000)), ((757261/1000000),1), ((37987/250000),(37589/100000)), ((160697/1000000),(65737/125000)), ((663/800),1)]
def cutGroup9 : List Cut := [⟨6,5,false,(871333/1000000)⟩, ⟨6,13,true,(663/800)⟩, ⟨31,5,false,(216407/250000)⟩, ⟨32,6,false,(846673/1000000)⟩, ⟨34,9,false,(41331/50000)⟩, ⟨9,9,true,(37957/62500)⟩, ⟨10,7,false,(618827/1000000)⟩, ⟨11,8,true,(97863/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((38091/250000),(454141/1000000)), ((15047/62500),(130257/250000)), ((549353/1000000),(212783/250000)), ((517959/1000000),(189623/250000)), ((544369/1000000),(212783/250000)), ((517959/1000000),(216407/250000)), ((483143/1000000),(846673/1000000)), ((335987/1000000),(618827/1000000)), ((97863/500000),(108013/250000)), ((37957/62500),(41331/50000)), ((757261/1000000),1), ((37987/250000),(37589/100000)), ((160697/1000000),(65737/125000)), ((663/800),1)]
def cutGroup10 : List Cut := [⟨35,6,true,(21711/50000)⟩, ⟨12,8,false,(108013/250000)⟩, ⟨13,7,true,(335987/1000000)⟩, ⟨14,6,true,(55107/125000)⟩, ⟨36,6,true,(483143/1000000)⟩, ⟨15,5,true,(517959/1000000)⟩, ⟨16,4,false,(212783/250000)⟩, ⟨17,0,true,(38091/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((38091/250000),(88777/200000)), ((15047/62500),(254777/500000)), ((549353/1000000),(105821/125000)), ((517959/1000000),(189623/250000)), ((277707/500000),(105821/125000)), ((517959/1000000),(432203/500000)), ((483143/1000000),(846673/1000000)), ((335987/1000000),(618827/1000000)), ((97863/500000),(108013/250000)), ((37957/62500),(41331/50000)), ((757261/1000000),1), ((38091/250000),(181469/500000)), ((160697/1000000),(65737/125000)), ((663/800),1)]
def cutGroup11 : List Cut := [⟨18,11,true,(38091/250000)⟩, ⟨19,2,false,(105821/125000)⟩, ⟨20,4,false,(105821/125000)⟩, ⟨21,5,false,(432203/500000)⟩, ⟨23,1,false,(254777/500000)⟩, ⟨24,0,false,(88777/200000)⟩, ⟨24,4,true,(277707/500000)⟩, ⟨25,11,false,(181469/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨37,12,false,(13027/25000)⟩, ⟨26,2,true,(277707/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state74, e.Holds (areaVars W)) :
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
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : BoundsRmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBEP hBFP hBQS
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
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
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
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  exact coordinate_bounds p hbox hs hstate74


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,3,6) true, Bracket.fact (8,9,6) false, Bracket.fact (7,8,9) true, Bracket.fact (3,7,9) false, Bracket.fact (1,6,4) true, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,6,8) false, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-123116936491/1000000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-22206184911/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-6875104109/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 8 true
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((68789023579/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-41863310579/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-139600325969/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-19750056361/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,4,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((6312233/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-37093423233/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,6) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-954586317/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,1,7) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((9274289303/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,6,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((16771800001/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,6,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-20280493539/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (2,7,8) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-61681/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,5,7) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-14198184413/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb18 := (Bracket.fact (7,8,9) true) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (1,6,4) true) :: tb15
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 3, .hull 4, false, true⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 3, false, true⟩]) ht15 (by rfl)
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
  have hf19 : SFact.Holds W (Bracket.fact (9,3,6) true) := by
    apply Bracket.fact_intro (9,3,6) true
    change 0 < sarea (W 9) (W 3) (W 6)
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,3,6)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,3,6) false) :: tb19
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,6) false hp,ht19⟩
    have hl := p.domain.triangle_checked (t := (3,1,9)) (sg := false) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((42373660063/62500000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb20 := (Bracket.fact (9,3,6) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨169, false, (502953069353/1000000000000)⟩, ⟨158, false, (19788550699/25000000000)⟩, ⟨489, false, (141837114799/250000000000)⟩, ⟨149, false, (482041/1000000)⟩, ⟨148, false, (315918729223/500000000000)⟩, ⟨458, false, (16404971671/50000000000)⟩, ⟨145, false, (482041/1000000)⟩, ⟨135, false, (105821/125000)⟩, ⟨349, false, (185993921691/250000000000)⟩, ⟨134, false, (201394970401/250000000000)⟩, ⟨345, false, (222293/500000)⟩, ⟨129, false, (129879285889/250000000000)⟩, ⟨125, false, (200217730921/250000000000)⟩, ⟨249, false, (40998453853/50000000000)⟩, ⟨248, false, (1797661999/3906250000)⟩, ⟨124, false, (26215843521/31250000000)⟩, ⟨245, false, (298132992571/500000000000)⟩, ⟨239, false, (75727/125000)⟩, ⟨235, false, (75727/125000)⟩, ⟨234, false, (14359580921/31250000000)⟩, ⟨89, false, (211909/250000)⟩, ⟨69, false, (688162849797/1000000000000)⟩, ⟨59, false, (145342237739/250000000000)⟩, ⟨15, false, (37674498241/62500000000)⟩, ⟨49, false, (157777196057/200000000000)⟩, ⟨48, false, (37883/62500)⟩, ⟨39, false, (12452739787/15625000000)⟩, ⟨38, false, (199462951471/500000000000)⟩, ⟨35, false, (105821/125000)⟩, ⟨34, false, (88777652347/125000000000)⟩, ⟨29, false, (51467021851/100000000000)⟩, ⟨28, false, (26524802991/62500000000)⟩, ⟨25, false, (65914945939/100000000000)⟩, ⟨24, false, (302097127639/500000000000)⟩, ⟨23, false, (6722815879/25000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨158, true, (190601197893/500000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (6679701911/62500000000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (277707/500000)⟩, ⟨349, true, (9242069031/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (76970846907/250000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (517959/1000000)⟩, ⟨345, true, (19179/125000)⟩, ⟨289, true, (100551976431/500000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (205939755669/1000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (201867007429/500000000000)⟩, ⟨249, true, (99428685927/250000000000)⟩, ⟨247, true, (19750056361/62500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (517959/1000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (139600325969/1000000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (115904118741/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (36222347653/125000000000)⟩, ⟨37, true, (22206184911/125000000000)⟩, ⟨35, true, (277707/500000)⟩, ⟨34, true, (35542058133/100000000000)⟩, ⟨28, true, (28844828751/250000000000)⟩, ⟨27, true, (63112606307/500000000000)⟩, ⟨26, true, (29455301137/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (36086895121/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,9) true (502953069353/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((502953069353/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (19788550699/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((19788550699/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (141837114799/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((141837114799/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (482041/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((482041/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (315918729223/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((315918729223/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (16404971671/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((16404971671/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (482041/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((482041/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (105821/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((105821/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (185993921691/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((185993921691/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (201394970401/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((201394970401/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (222293/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((222293/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (129879285889/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((129879285889/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (200217730921/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((200217730921/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (40998453853/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((40998453853/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (1797661999/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((1797661999/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (26215843521/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((26215843521/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (298132992571/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((298132992571/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (75727/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((75727/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (75727/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((75727/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (14359580921/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((14359580921/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (211909/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((211909/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (688162849797/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((688162849797/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (145342237739/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((145342237739/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (37674498241/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((37674498241/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (157777196057/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((157777196057/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (37883/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((37883/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (12452739787/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((12452739787/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (199462951471/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((199462951471/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (105821/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((105821/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (88777652347/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((88777652347/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (51467021851/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((51467021851/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (26524802991/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((26524802991/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (65914945939/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((65914945939/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (302097127639/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((302097127639/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (6722815879/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((6722815879/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (190601197893/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-190601197893/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (6679701911/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-6679701911/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (277707/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-277707/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (9242069031/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-9242069031/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (76970846907/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-76970846907/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (517959/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-517959/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (19179/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-19179/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (100551976431/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-100551976431/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (205939755669/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-205939755669/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (201867007429/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-201867007429/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (99428685927/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-99428685927/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,7) true (19750056361/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
              [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-19750056361/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (517959/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-517959/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,7,8) false (139600325969/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
              [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-139600325969/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (115904118741/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-115904118741/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (36222347653/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-36222347653/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (22206184911/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-22206184911/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (277707/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-277707/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (35542058133/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-35542058133/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (28844828751/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-28844828751/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (63112606307/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-63112606307/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,6) true (29455301137/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-29455301137/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (36086895121/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-36086895121/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,2,1,7⟩
def clause : Clause := [[(-1,[25, 157]), (1,[15, 257]), (-1,[57, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [[(-1,[12, 145]), (1,[14, 125]), (-1,[15, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,2,5,8⟩
def clause : Clause := [[(-1,[12, 158]), (-1,[15, 128]), (1,[18, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨7,2,4,5,1⟩
def clause : Clause := [[(-1,[247, 157]), (-1,[257, 147]), (1,[127, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,0,2,4,5⟩
def clause : Clause := [[(-1,[29, 459]), (1,[49, 259]), (-1,[59, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 8 4 5 1 7
def clause : Clause := [[(1,[145, 78]), (-1,[157, 48]), (-1,[147, 58]), (-1,[457, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 9 2 4 5 1
def clause : Clause := [[(-1,[245, 19]), (-1,[145, 29]), (1,[125, 49]), (-1,[124, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 9 4 5 1 7
def clause : Clause := [[(-1,[145, 279]), (-1,[157, 249]), (-1,[147, 259]), (1,[457, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 0 2 7 9
def clause : Clause := [[(1,[27, 149]), (-1,[279, 14]), (-1,[79, 124]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 1 0 3 7 9
def clause : Clause := [[(1,[37, 149]), (-1,[379, 14]), (-1,[79, 134]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 2 3 5 8
def clause : Clause := [[(-1,[235, 148]), (-1,[358, 124]), (1,[258, 134]), (-1,[238, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(1,[257, 149]), (-1,[579, 124]), (-1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 6 0 2 5 9
def clause : Clause := [[(1,[25, 469]), (-1,[259, 46]), (-1,[59, 246]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 7 2 4 1 8
def clause : Clause := [[(-1,[124, 678]), (1,[148, 267]), (-1,[128, 467]), (-1,[248, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 8 0 3 4 9
def clause : Clause := [[(-1,[34, 689]), (1,[349, 68]), (-1,[49, 368]), (-1,[39, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(-1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(-1,[134, 689]), (1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 7 9 0 2 5 8
def clause : Clause := [[(1,[25, 789]), (-1,[258, 79]), (-1,[58, 279]), (-1,[28, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 7 9 2 4 5 1
def clause : Clause := [[(-1,[245, 179]), (-1,[145, 279]), (1,[125, 479]), (-1,[124, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 8 9 0 2 4 6
def clause : Clause := [[(-1,[24, 689]), (-1,[246, 89]), (-1,[46, 289]), (1,[26, 489])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (0,3,8,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (5,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (1,2,3,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := earSupportTerms (0,7,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (4,8,9) 6
def clause : Clause := [[(1,[489]), (-1,[468]), (-1,[689]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨0,3,4,5,1⟩
def clause : Clause := [[(-1,[34, 15]), (1,[35, 14]), (-1,[13, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨2,0,3,4,8⟩
def clause : Clause := [[(-1,[23, 248]), (-1,[24, 238]), (1,[28, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨3,1,6,8,9⟩
def clause : Clause := [[(1,[136, 389]), (-1,[138, 369]), (-1,[139, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(1,[24, 469]), (-1,[46, 249]), (-1,[49, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨7,0,2,3,9⟩
def clause : Clause := [[(1,[27, 379]), (-1,[37, 279]), (-1,[79, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨7,0,2,8,9⟩
def clause : Clause := [[(1,[27, 789]), (-1,[78, 279]), (-1,[79, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨7,4,5,1,8⟩
def clause : Clause := [[(1,[457, 178]), (-1,[147, 578]), (-1,[478, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨9,0,2,4,7⟩
def clause : Clause := [[(1,[29, 479]), (-1,[49, 279]), (-1,[79, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 0 4 3 6 8 9
def clause : Clause := [[(-1,[368, 49]), (-1,[689, 34]), (-1,[389, 46]), (1,[369, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 2 8 3 1 6 9
def clause : Clause := [[(1,[136, 289]), (-1,[169, 238]), (-1,[369, 128]), (-1,[139, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 3 4 1 6 7 8
def clause : Clause := [[(-1,[167, 348]), (-1,[678, 134]), (-1,[178, 346]), (1,[168, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 3 1 0 4 7 8
def clause : Clause := [[(-1,[47, 138]), (-1,[478, 13]), (1,[78, 134]), (-1,[48, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 4 1 2 3 6 9
def clause : Clause := [[(-1,[236, 149]), (-1,[369, 124]), (1,[269, 134]), (-1,[239, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 4 1 3 6 8 9
def clause : Clause := [[(-1,[368, 149]), (-1,[689, 134]), (-1,[389, 146]), (1,[369, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 1 6 2 3 5 8
def clause : Clause := [[(-1,[235, 168]), (-1,[358, 126]), (1,[258, 136]), (-1,[238, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 1 7 0 2 4 5
def clause : Clause := [[(-1,[24, 157]), (-1,[245, 17]), (1,[45, 127]), (-1,[25, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 6 7 0 3 4 1
def clause : Clause := [[(-1,[34, 167]), (1,[134, 67]), (-1,[14, 367]), (-1,[13, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(-1,[34, 678]), (1,[347, 68]), (-1,[47, 368]), (-1,[37, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 6 8 2 3 4 1
def clause : Clause := [[(-1,[234, 168]), (1,[134, 268]), (-1,[124, 368]), (-1,[123, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 6 8 3 4 1 7
def clause : Clause := [[(-1,[134, 678]), (-1,[147, 368]), (-1,[137, 468]), (1,[347, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 7 9 0 2 4 5
def clause : Clause := [[(-1,[24, 579]), (-1,[245, 79]), (-1,[45, 279]), (1,[25, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(1,[247]), (-1,[279]), (-1,[249]), (1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(1,[347]), (-1,[379]), (-1,[349]), (1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.supportPent (0,3,8,6,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C105

namespace C106
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨6,2,3,1,9⟩
def clause : Clause := [[(-1,[236, 169]), (-1,[126, 369]), (1,[269, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨9,0,2,6,7⟩
def clause : Clause := [[(1,[29, 679]), (-1,[69, 279]), (-1,[79, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨9,0,2,7,8⟩
def clause : Clause := [[(1,[29, 789]), (-1,[79, 289]), (-1,[89, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (1,[259, 47]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 2 8 0 3 4 1
def clause : Clause := [[(1,[34, 128]), (-1,[134, 28]), (-1,[14, 238]), (-1,[13, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨3,2,1,6,9⟩
def clause : Clause := [[(-1,[123, 369]), (-1,[236, 139]), (1,[239, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨4,0,2,5,6⟩
def clause : Clause := [[(1,[24, 456]), (-1,[45, 246]), (-1,[46, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨1,4,5,7,8⟩
def clause : Clause := [[(1,[145, 178]), (-1,[147, 158]), (-1,[148, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨6,0,3,8,9⟩
def clause : Clause := [[(-1,[36, 689]), (1,[68, 369]), (-1,[69, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨6,2,3,1,8⟩
def clause : Clause := [[(-1,[236, 168]), (-1,[126, 368]), (1,[268, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 3 7 0 2 4 6
def clause : Clause := [[(-1,[24, 367]), (-1,[246, 37]), (-1,[46, 237]), (1,[26, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.affine (0,2,3,7)
def clause : Clause := [[(-1,[23]), (-1,[37]), (1,[27]), (1,[237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.affine (0,2,3,9)
def clause : Clause := [[(-1,[23]), (-1,[39]), (1,[29]), (1,[239])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(-1,[34]), (-1,[47]), (1,[37]), (1,[347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(1,[136]), (1,[368]), (-1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.supportPent (6,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C136

namespace C137
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨3,0,1,8,9⟩
def clause : Clause := [[(-1,[13, 389]), (-1,[38, 139]), (1,[39, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨4,0,2,6,8⟩
def clause : Clause := [[(1,[24, 468]), (-1,[46, 248]), (-1,[48, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨4,0,3,5,1⟩
def clause : Clause := [[(-1,[34, 145]), (1,[45, 134]), (-1,[14, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨4,2,3,7,8⟩
def clause : Clause := [[(-1,[234, 478]), (-1,[247, 348]), (1,[248, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 5 7 0 3 4 9
def clause : Clause := [[(-1,[34, 579]), (-1,[349, 57]), (1,[49, 357]), (-1,[39, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(-1,[234, 168]), (-1,[348, 126]), (1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(-1,[24]), (-1,[47]), (1,[27]), (1,[247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(1,[136]), (-1,[369]), (-1,[139]), (1,[169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(1,[478]), (-1,[489]), (1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C155

namespace C156
def rel : Relation := Relation.plucker ⟨4,0,2,3,6⟩
def clause : Clause := [[(1,[24, 346]), (-1,[34, 246]), (-1,[46, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(-1,[26, 689]), (1,[68, 269]), (-1,[69, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.plucker ⟨6,3,4,7,8⟩
def clause : Clause := [[(-1,[346, 678]), (1,[367, 468]), (-1,[368, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.plucker ⟨6,3,1,8,9⟩
def clause : Clause := [[(-1,[136, 689]), (-1,[368, 169]), (1,[369, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.plucker ⟨8,0,2,3,4⟩
def clause : Clause := [[(-1,[28, 348]), (1,[38, 248]), (-1,[48, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.plucker ⟨8,0,3,1,6⟩
def clause : Clause := [[(-1,[38, 168]), (-1,[18, 368]), (1,[68, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.plucker ⟨9,0,2,3,7⟩
def clause : Clause := [[(1,[29, 379]), (-1,[39, 279]), (-1,[79, 239])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.plucker ⟨9,0,2,5,7⟩
def clause : Clause := [[(1,[29, 579]), (-1,[59, 279]), (-1,[79, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.six 0 8 3 4 5 1
def clause : Clause := [[(-1,[345, 18]), (-1,[145, 38]), (-1,[135, 48]), (1,[134, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.six 4 1 0 3 8 9
def clause : Clause := [[(-1,[38, 149]), (-1,[389, 14]), (1,[89, 134]), (-1,[39, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.six 4 1 5 7 8 9
def clause : Clause := [[(1,[578, 149]), (-1,[789, 145]), (-1,[589, 147]), (-1,[579, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.six 6 8 2 3 4 7
def clause : Clause := [[(-1,[234, 678]), (1,[347, 268]), (-1,[247, 368]), (-1,[237, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (1,[134, 269]), (-1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(1,[237]), (-1,[279]), (-1,[239]), (1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(1,[268]), (-1,[289]), (1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (1,[36, 347]), (-1,[37, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C174

namespace C175
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C175

namespace C176
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [[(-1,[123, 367]), (-1,[236, 137]), (1,[237, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C176

namespace C177
def rel : Relation := Relation.plucker ⟨3,2,1,6,8⟩
def clause : Clause := [[(-1,[123, 368]), (1,[236, 138]), (-1,[238, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C177

namespace C178
def rel : Relation := Relation.plucker ⟨3,1,6,7,8⟩
def clause : Clause := [[(1,[136, 378]), (-1,[137, 368]), (-1,[138, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C178

namespace C179
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (-1,[14, 347]), (1,[47, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C179

namespace C180
def rel : Relation := Relation.plucker ⟨4,0,3,1,9⟩
def clause : Clause := [[(-1,[34, 149]), (-1,[14, 349]), (1,[49, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C180

namespace C181
def rel : Relation := Relation.plucker ⟨4,2,3,1,9⟩
def clause : Clause := [[(-1,[234, 149]), (-1,[124, 349]), (1,[249, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C181

namespace C182
def rel : Relation := Relation.plucker ⟨4,2,3,6,7⟩
def clause : Clause := [[(-1,[234, 467]), (-1,[246, 347]), (1,[247, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C182

namespace C183
def rel : Relation := Relation.plucker ⟨1,0,4,5,8⟩
def clause : Clause := [[(1,[14, 158]), (-1,[15, 148]), (-1,[18, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C183

namespace C184
def rel : Relation := Relation.plucker ⟨1,0,5,6,8⟩
def clause : Clause := [[(-1,[15, 168]), (1,[16, 158]), (-1,[18, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C184

namespace C185
def rel : Relation := Relation.plucker ⟨6,0,3,1,7⟩
def clause : Clause := [[(-1,[36, 167]), (-1,[16, 367]), (1,[67, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C185

namespace C186
def rel : Relation := Relation.plucker ⟨6,0,3,7,8⟩
def clause : Clause := [[(-1,[36, 678]), (-1,[67, 368]), (1,[68, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C186

namespace C187
def rel : Relation := Relation.plucker ⟨6,3,4,1,7⟩
def clause : Clause := [[(-1,[346, 167]), (1,[136, 467]), (-1,[367, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C187

namespace C188
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (1,[136, 469]), (-1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C188

namespace C189
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(-1,[37, 457]), (1,[47, 357]), (-1,[57, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C189

namespace C190
def rel : Relation := Relation.plucker ⟨7,0,3,4,8⟩
def clause : Clause := [[(-1,[37, 478]), (-1,[47, 378]), (1,[78, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C190

namespace C191
def rel : Relation := Relation.plucker ⟨7,0,3,6,8⟩
def clause : Clause := [[(-1,[37, 678]), (-1,[67, 378]), (1,[78, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C191

namespace C192
def rel : Relation := Relation.plucker ⟨7,0,4,1,8⟩
def clause : Clause := [[(1,[47, 178]), (-1,[17, 478]), (-1,[78, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C192

namespace C193
def rel : Relation := Relation.plucker ⟨7,0,5,1,8⟩
def clause : Clause := [[(-1,[57, 178]), (1,[17, 578]), (-1,[78, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C193

namespace C194
def rel : Relation := Relation.plucker ⟨7,2,3,4,8⟩
def clause : Clause := [[(-1,[237, 478]), (-1,[247, 378]), (1,[278, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C194

namespace C195
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(-1,[347, 157]), (-1,[357, 147]), (1,[137, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C195

namespace C196
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C196

namespace C197
def rel : Relation := Relation.plucker ⟨8,0,3,6,7⟩
def clause : Clause := [[(-1,[38, 678]), (1,[68, 378]), (-1,[78, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C197

namespace C198
def rel : Relation := Relation.plucker ⟨8,2,3,4,7⟩
def clause : Clause := [[(-1,[238, 478]), (1,[248, 378]), (-1,[278, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C198

namespace C199
def rel : Relation := Relation.six 0 3 4 6 7 8
def clause : Clause := [[(-1,[467, 38]), (-1,[678, 34]), (1,[478, 36]), (-1,[468, 37])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C199

namespace C200
def rel : Relation := Relation.six 0 4 3 6 7 8
def clause : Clause := [[(1,[367, 48]), (-1,[678, 34]), (-1,[378, 46]), (-1,[368, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C200

namespace C201
def rel : Relation := Relation.six 0 1 3 4 6 7
def clause : Clause := [[(-1,[346, 17]), (-1,[467, 13]), (-1,[367, 14]), (1,[347, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C201

namespace C202
def rel : Relation := Relation.six 0 6 3 4 1 7
def clause : Clause := [[(1,[134, 67]), (-1,[147, 36]), (-1,[137, 46]), (-1,[347, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C202

namespace C203
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C203

namespace C204
def rel : Relation := Relation.six 0 7 3 1 6 8
def clause : Clause := [[(1,[136, 78]), (-1,[168, 37]), (-1,[368, 17]), (-1,[138, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C204

namespace C205
def rel : Relation := Relation.six 0 7 3 6 8 9
def clause : Clause := [[(-1,[368, 79]), (-1,[689, 37]), (-1,[389, 67]), (1,[369, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C205

namespace C206
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(1,[136, 89]), (-1,[169, 38]), (-1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C206

namespace C207
def rel : Relation := Relation.six 0 8 3 6 7 9
def clause : Clause := [[(1,[367, 89]), (-1,[679, 38]), (-1,[379, 68]), (-1,[369, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C207

namespace C208
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(1,[36, 249]), (-1,[369, 24]), (-1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C208

namespace C209
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(-1,[16, 248]), (-1,[168, 24]), (1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C209

namespace C210
def rel : Relation := Relation.six 2 9 0 4 1 7
def clause : Clause := [[(-1,[14, 279]), (-1,[147, 29]), (-1,[17, 249]), (1,[47, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C210

namespace C211
def rel : Relation := Relation.six 3 1 4 6 8 9
def clause : Clause := [[(-1,[468, 139]), (-1,[689, 134]), (1,[489, 136]), (-1,[469, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C211

namespace C212
def rel : Relation := Relation.six 3 6 0 4 1 7
def clause : Clause := [[(-1,[14, 367]), (-1,[147, 36]), (-1,[17, 346]), (1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C212

namespace C213
def rel : Relation := Relation.six 3 6 0 4 1 9
def clause : Clause := [[(-1,[14, 369]), (-1,[149, 36]), (-1,[19, 346]), (1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C213

namespace C214
def rel : Relation := Relation.six 3 7 0 4 8 9
def clause : Clause := [[(-1,[48, 379]), (-1,[489, 37]), (1,[89, 347]), (-1,[49, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C214

namespace C215
def rel : Relation := Relation.six 3 8 0 4 7 9
def clause : Clause := [[(-1,[47, 389]), (-1,[479, 38]), (-1,[79, 348]), (1,[49, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C215

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause, C177.clause, C178.clause, C179.clause, C180.clause, C181.clause, C182.clause, C183.clause, C184.clause, C185.clause, C186.clause, C187.clause, C188.clause, C189.clause, C190.clause, C191.clause, C192.clause, C193.clause, C194.clause, C195.clause, C196.clause, C197.clause, C198.clause, C199.clause, C200.clause, C201.clause, C202.clause, C203.clause, C204.clause, C205.clause, C206.clause, C207.clause, C208.clause, C209.clause, C210.clause, C211.clause, C212.clause, C213.clause, C214.clause, C215.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,3,8,6,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,2,3,6,9) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C57.terms (by simpa [C57.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C58.terms (by simpa [C58.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C59.terms (by
      have h := p.upper_area.1
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 7 4 8 3 false (38/125) (66/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,7,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,7,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (7,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (7,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,3,8,6,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel false (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    signed_clause hs C155.terms (by
      have h := p.upper_area.2
      norm_num [C155.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel false (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel true (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel true (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel true (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel false (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel false (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel true (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel false (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel false (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel true (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel false (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel true (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel true (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel false (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel false (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel true (by decide) (by decide +kernel)),
    (by rw [← C175.index_eq]; exact equation_clause hs C175.rel false (by decide) (by decide +kernel)),
    (by rw [← C176.index_eq]; exact equation_clause hs C176.rel true (by decide) (by decide +kernel)),
    (by rw [← C177.index_eq]; exact equation_clause hs C177.rel false (by decide) (by decide +kernel)),
    (by rw [← C178.index_eq]; exact equation_clause hs C178.rel true (by decide) (by decide +kernel)),
    (by rw [← C179.index_eq]; exact equation_clause hs C179.rel true (by decide) (by decide +kernel)),
    (by rw [← C180.index_eq]; exact equation_clause hs C180.rel true (by decide) (by decide +kernel)),
    (by rw [← C181.index_eq]; exact equation_clause hs C181.rel true (by decide) (by decide +kernel)),
    (by rw [← C182.index_eq]; exact equation_clause hs C182.rel true (by decide) (by decide +kernel)),
    (by rw [← C183.index_eq]; exact equation_clause hs C183.rel false (by decide) (by decide +kernel)),
    (by rw [← C184.index_eq]; exact equation_clause hs C184.rel true (by decide) (by decide +kernel)),
    (by rw [← C185.index_eq]; exact equation_clause hs C185.rel true (by decide) (by decide +kernel)),
    (by rw [← C186.index_eq]; exact equation_clause hs C186.rel false (by decide) (by decide +kernel)),
    (by rw [← C187.index_eq]; exact equation_clause hs C187.rel true (by decide) (by decide +kernel)),
    (by rw [← C188.index_eq]; exact equation_clause hs C188.rel true (by decide) (by decide +kernel)),
    (by rw [← C189.index_eq]; exact equation_clause hs C189.rel false (by decide) (by decide +kernel)),
    (by rw [← C190.index_eq]; exact equation_clause hs C190.rel true (by decide) (by decide +kernel)),
    (by rw [← C191.index_eq]; exact equation_clause hs C191.rel true (by decide) (by decide +kernel)),
    (by rw [← C192.index_eq]; exact equation_clause hs C192.rel true (by decide) (by decide +kernel)),
    (by rw [← C193.index_eq]; exact equation_clause hs C193.rel false (by decide) (by decide +kernel)),
    (by rw [← C194.index_eq]; exact equation_clause hs C194.rel true (by decide) (by decide +kernel)),
    (by rw [← C195.index_eq]; exact equation_clause hs C195.rel false (by decide) (by decide +kernel)),
    (by rw [← C196.index_eq]; exact equation_clause hs C196.rel true (by decide) (by decide +kernel)),
    (by rw [← C197.index_eq]; exact equation_clause hs C197.rel false (by decide) (by decide +kernel)),
    (by rw [← C198.index_eq]; exact equation_clause hs C198.rel false (by decide) (by decide +kernel)),
    (by rw [← C199.index_eq]; exact equation_clause hs C199.rel true (by decide) (by decide +kernel)),
    (by rw [← C200.index_eq]; exact equation_clause hs C200.rel false (by decide) (by decide +kernel)),
    (by rw [← C201.index_eq]; exact equation_clause hs C201.rel true (by decide) (by decide +kernel)),
    (by rw [← C202.index_eq]; exact equation_clause hs C202.rel true (by decide) (by decide +kernel)),
    (by rw [← C203.index_eq]; exact equation_clause hs C203.rel true (by decide) (by decide +kernel)),
    (by rw [← C204.index_eq]; exact equation_clause hs C204.rel true (by decide) (by decide +kernel)),
    (by rw [← C205.index_eq]; exact equation_clause hs C205.rel true (by decide) (by decide +kernel)),
    (by rw [← C206.index_eq]; exact equation_clause hs C206.rel false (by decide) (by decide +kernel)),
    (by rw [← C207.index_eq]; exact equation_clause hs C207.rel true (by decide) (by decide +kernel)),
    (by rw [← C208.index_eq]; exact equation_clause hs C208.rel true (by decide) (by decide +kernel)),
    (by rw [← C209.index_eq]; exact equation_clause hs C209.rel false (by decide) (by decide +kernel)),
    (by rw [← C210.index_eq]; exact equation_clause hs C210.rel false (by decide) (by decide +kernel)),
    (by rw [← C211.index_eq]; exact equation_clause hs C211.rel true (by decide) (by decide +kernel)),
    (by rw [← C212.index_eq]; exact equation_clause hs C212.rel false (by decide) (by decide +kernel)),
    (by rw [← C213.index_eq]; exact equation_clause hs C213.rel false (by decide) (by decide +kernel)),
    (by rw [← C214.index_eq]; exact equation_clause hs C214.rel false (by decide) (by decide +kernel)),
    (by rw [← C215.index_eq]; exact equation_clause hs C215.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [92, 85, 72], ⟨24, true, (303821/1000000)⟩⟩, ⟨.polynomial 0, [34, 86, 73], ⟨26, false, (83639/200000)⟩⟩, ⟨.polynomial 1, [93, 79, 67], ⟨29, true, (12489/40000)⟩⟩, ⟨.polynomial 1, [33, 80, 68], ⟨27, false, (328671/1000000)⟩⟩, ⟨.polynomial 2, [91, 81, 57], ⟨39, true, (363649/1000000)⟩⟩, ⟨.polynomial 3, [83, 82, 40], ⟨89, true, (407/1250)⟩⟩, ⟨.polynomial 4, [17, 71, 44], ⟨127, false, (166759/500000)⟩⟩, ⟨.polynomial 5, [58, 55, 50], ⟨145, true, (2343/8000)⟩⟩]
def state0 : List Endpoint := [⟨145, true, (2343/8000)⟩, ⟨127, false, (166759/500000)⟩, ⟨89, true, (407/1250)⟩, ⟨39, true, (363649/1000000)⟩, ⟨27, false, (328671/1000000)⟩, ⟨29, true, (12489/40000)⟩, ⟨26, false, (83639/200000)⟩, ⟨24, true, (303821/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 5, [14, 56, 51], ⟨457, false, (296041/1000000)⟩⟩, ⟨.polynomial 6, [104, 92, 102, 97, 41], ⟨13, true, (3679/31250)⟩⟩, ⟨.polynomial 7, [105, 83, 103, 86, 43], ⟨123, true, (94041/1000000)⟩⟩, ⟨.polynomial 8, [106, 70, 100, 86, 38], ⟨234, true, (52269/500000)⟩⟩, ⟨.polynomial 9, [107, 68, 100, 87, 30], ⟨38, true, (99539/1000000)⟩⟩, ⟨.polynomial 9, [108, 69, 101, 88, 40], ⟨235, true, (75581/500000)⟩⟩, ⟨.polynomial 10, [102, 73, 1, 77, 43], ⟨358, true, (11779/125000)⟩⟩, ⟨.polynomial 11, [4, 74, 90, 77, 34], ⟨138, true, (123863/1000000)⟩⟩]
def state1 : List Endpoint := [⟨138, true, (123863/1000000)⟩, ⟨358, true, (11779/125000)⟩, ⟨235, true, (75581/500000)⟩, ⟨38, true, (99539/1000000)⟩, ⟨234, true, (52269/500000)⟩, ⟨123, true, (94041/1000000)⟩, ⟨13, true, (3679/31250)⟩, ⟨457, false, (296041/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 12, [4, 63, 89, 75, 25], ⟨248, true, (12/125)⟩⟩, ⟨.polynomial 13, [111, 60, 99, 86, 40], ⟨257, true, (106829/1000000)⟩⟩, ⟨.polynomial 14, [111, 10, 101, 91, 30], ⟨14, true, (214451/1000000)⟩⟩, ⟨.polynomial 15, [112, 61, 102, 86, 31], ⟨18, true, (116009/1000000)⟩⟩, ⟨.polynomial 16, [1, 63, 103, 68, 26], ⟨17, true, (95201/1000000)⟩⟩, ⟨.polynomial 17, [94, 64, 90, 69, 27], ⟨127, true, (177821/1000000)⟩⟩, ⟨.polynomial 18, [84, 65, 79, 70, 28], ⟨137, true, (41417/200000)⟩⟩, ⟨.polynomial 19, [94, 66, 5, 71, 16], ⟨457, true, (7369/62500)⟩⟩]
def state2 : List Endpoint := [⟨457, true, (7369/62500)⟩, ⟨137, true, (41417/200000)⟩, ⟨127, true, (177821/1000000)⟩, ⟨17, true, (95201/1000000)⟩, ⟨18, true, (116009/1000000)⟩, ⟨14, true, (214451/1000000)⟩, ⟨257, true, (106829/1000000)⟩, ⟨248, true, (12/125)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 20, [99, 68, 88, 83, 38], ⟨389, true, (48511/500000)⟩⟩, ⟨.polynomial 21, [22, 74, 105, 95, 49], ⟨259, true, (22183/125000)⟩⟩, ⟨.polynomial 22, [21, 75, 106, 84, 50], ⟨359, true, (18433/125000)⟩⟩, ⟨.polynomial 23, [107, 71, 21, 76, 51], ⟨589, true, (4283/31250)⟩⟩, ⟨.polynomial 24, [71, 112, 76, 109, 4, 8, 34], ⟨78, true, (171647/1000000)⟩⟩, ⟨.polynomial 25, [103, 108, 21, 26, 102, 109, 41], ⟨49, true, (327019/1000000)⟩⟩, ⟨.polynomial 26, [22, 95, 73, 100, 78, 4, 41], ⟨457, true, (2428/15625)⟩⟩, ⟨.polynomial 27, [96, 12, 108, 104, 28, 79, 34], ⟨27, true, (201541/1000000)⟩⟩]
def state3 : List Endpoint := [⟨27, true, (201541/1000000)⟩, ⟨457, true, (2428/15625)⟩, ⟨49, true, (327019/1000000)⟩, ⟨78, true, (171647/1000000)⟩, ⟨589, true, (4283/31250)⟩, ⟨359, true, (18433/125000)⟩, ⟨259, true, (22183/125000)⟩, ⟨389, true, (48511/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 27, [97, 13, 109, 105, 29, 80, 28], ⟨149, true, (295587/1000000)⟩⟩, ⟨.polynomial 28, [86, 14, 110, 95, 28, 81, 36], ⟨37, true, (105731/500000)⟩⟩, ⟨.polynomial 29, [20, 81, 19, 107, 109, 26, 43], ⟨258, true, (146751/1000000)⟩⟩, ⟨.polynomial 30, [76, 108, 100, 27, 9, 83, 38], ⟨257, true, (190671/1000000)⟩⟩, ⟨.polynomial 31, [10, 121, 116, 108, 33, 88, 68], ⟨469, true, (21691/200000)⟩⟩, ⟨.polynomial 32, [125, 85, 120, 97, 27, 6, 44], ⟨47, true, (46023/250000)⟩⟩, ⟨.polynomial 33, [111, 75, 105, 84, 21, 78, 42], ⟨267, true, (3017/25000)⟩⟩, ⟨.polynomial 34, [128, 75, 9, 93, 34, 84, 47], ⟨68, true, (26153/200000)⟩⟩]
def state4 : List Endpoint := [⟨68, true, (26153/200000)⟩, ⟨267, true, (3017/25000)⟩, ⟨47, true, (46023/250000)⟩, ⟨469, true, (21691/200000)⟩, ⟨257, true, (190671/1000000)⟩, ⟨258, true, (146751/1000000)⟩, ⟨37, true, (105731/500000)⟩, ⟨149, true, (295587/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨68, true, (26153/200000)⟩, ⟨267, true, (3017/25000)⟩, ⟨47, true, (46023/250000)⟩, ⟨469, true, (21691/200000)⟩, ⟨257, true, (190671/1000000)⟩, ⟨258, true, (146751/1000000)⟩, ⟨37, true, (105731/500000)⟩, ⟨149, true, (295587/1000000)⟩, ⟨27, true, (201541/1000000)⟩, ⟨457, true, (2428/15625)⟩, ⟨78, true, (171647/1000000)⟩, ⟨589, true, (4283/31250)⟩, ⟨359, true, (18433/125000)⟩, ⟨259, true, (22183/125000)⟩, ⟨389, true, (48511/500000)⟩, ⟨137, true, (41417/200000)⟩, ⟨127, true, (177821/1000000)⟩, ⟨17, true, (95201/1000000)⟩, ⟨14, true, (214451/1000000)⟩, ⟨138, true, (123863/1000000)⟩, ⟨358, true, (11779/125000)⟩, ⟨235, true, (75581/500000)⟩, ⟨38, true, (99539/1000000)⟩, ⟨234, true, (52269/500000)⟩, ⟨457, false, (296041/1000000)⟩, ⟨145, true, (2343/8000)⟩, ⟨89, true, (407/1250)⟩, ⟨27, false, (328671/1000000)⟩, ⟨26, false, (83639/200000)⟩, ⟨24, true, (303821/1000000)⟩, ⟨169, false, (502953069353/1000000000000)⟩, ⟨158, false, (19788550699/25000000000)⟩, ⟨489, false, (141837114799/250000000000)⟩, ⟨149, false, (482041/1000000)⟩, ⟨148, false, (315918729223/500000000000)⟩, ⟨458, false, (16404971671/50000000000)⟩, ⟨145, false, (482041/1000000)⟩, ⟨135, false, (105821/125000)⟩, ⟨349, false, (185993921691/250000000000)⟩, ⟨345, false, (222293/500000)⟩, ⟨129, false, (129879285889/250000000000)⟩, ⟨125, false, (200217730921/250000000000)⟩, ⟨249, false, (40998453853/50000000000)⟩, ⟨248, false, (1797661999/3906250000)⟩, ⟨124, false, (26215843521/31250000000)⟩, ⟨245, false, (298132992571/500000000000)⟩, ⟨239, false, (75727/125000)⟩, ⟨234, false, (14359580921/31250000000)⟩, ⟨89, false, (211909/250000)⟩, ⟨69, false, (688162849797/1000000000000)⟩, ⟨59, false, (145342237739/250000000000)⟩, ⟨15, false, (37674498241/62500000000)⟩, ⟨49, false, (157777196057/200000000000)⟩, ⟨48, false, (37883/62500)⟩, ⟨39, false, (12452739787/15625000000)⟩, ⟨38, false, (199462951471/500000000000)⟩, ⟨35, false, (105821/125000)⟩, ⟨34, false, (88777652347/125000000000)⟩, ⟨29, false, (51467021851/100000000000)⟩, ⟨28, false, (26524802991/62500000000)⟩, ⟨25, false, (65914945939/100000000000)⟩, ⟨24, false, (302097127639/500000000000)⟩, ⟨23, false, (6722815879/25000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨135, true, (277707/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (76970846907/250000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (517959/1000000)⟩, ⟨345, true, (19179/125000)⟩, ⟨289, true, (100551976431/500000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (205939755669/1000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (99428685927/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (517959/1000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (115904118741/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (36222347653/125000000000)⟩, ⟨35, true, (277707/500000)⟩, ⟨34, true, (35542058133/100000000000)⟩, ⟨28, true, (28844828751/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 21, 24, 25, 26, 27, 28, 31, 32, 34, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 78, 79, 81, 83, 85, 88, 89, 90, 92, 94, 95, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 112, 113, 114, 115, 117, 119, 120, 121, 122, 125, 126, 128, 129, 130, 133, 135] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 35, [79, 63, 7, 73, 74, 68, 38], ⟨168, true, (34143/250000)⟩⟩, ⟨.polynomial 36, [80, 64, 20, 4, 77, 66, 35], ⟨369, true, (27713/200000)⟩⟩, ⟨.polynomial 37, [104, 68, 23, 93, 100, 84, 62], ⟨379, true, (28203/250000)⟩⟩, ⟨.polynomial 38, [8, 94, 97, 85, 103, 69, 63], ⟨789, true, (25599/250000)⟩⟩, ⟨.polynomial 39, [93, 68, 29, 86, 92, 70, 45], ⟨479, true, (25311/200000)⟩⟩, ⟨.polynomial 40, [34, 68, 92, 31, 101, 86, 37], ⟨26, true, (6807/50000)⟩⟩, ⟨.polynomial 41, [0, 102, 93], ⟨24, true, (16107/50000)⟩⟩, ⟨.polynomial 42, [15, 98, 89], ⟨29, true, (387541/1000000)⟩⟩]
def state5 : List Endpoint := [⟨29, true, (387541/1000000)⟩, ⟨24, true, (16107/50000)⟩, ⟨26, true, (6807/50000)⟩, ⟨479, true, (25311/200000)⟩, ⟨789, true, (25599/250000)⟩, ⟨379, true, (28203/250000)⟩, ⟨369, true, (27713/200000)⟩, ⟨168, true, (34143/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 43, [14, 99, 5], ⟨39, true, (208637/500000)⟩⟩, ⟨.polynomial 44, [105, 9, 77], ⟨48, true, (63353/200000)⟩⟩, ⟨.polynomial 45, [12, 101, 5], ⟨49, true, (403647/1000000)⟩⟩, ⟨.polynomial 46, [106, 28, 78], ⟨15, true, (281201/1000000)⟩⟩, ⟨.polynomial 47, [22, 103, 8], ⟨89, true, (367043/1000000)⟩⟩, ⟨.polynomial 48, [17, 29, 80], ⟨125, true, (115373/250000)⟩⟩, ⟨.polynomial 49, [30, 96, 78], ⟨129, true, (363821/1000000)⟩⟩, ⟨.polynomial 50, [30, 12, 79], ⟨139, true, (412897/1000000)⟩⟩]
def state6 : List Endpoint := [⟨139, true, (412897/1000000)⟩, ⟨129, true, (363821/1000000)⟩, ⟨125, true, (115373/250000)⟩, ⟨89, true, (367043/1000000)⟩, ⟨15, true, (281201/1000000)⟩, ⟨49, true, (403647/1000000)⟩, ⟨48, true, (63353/200000)⟩, ⟨39, true, (208637/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 51, [25, 85, 83], ⟨145, true, (21337/62500)⟩⟩, ⟨.polynomial 52, [10, 70], ⟨28, true, (131271/1000000)⟩⟩, ⟨.polynomial 53, [8, 79], ⟨248, true, (1621/12500)⟩⟩, ⟨.polynomial 54, [10, 68], ⟨36, true, (136577/1000000)⟩⟩, ⟨.polynomial 55, [109, 55], ⟨258, true, (94759/500000)⟩⟩, ⟨.polynomial 56, [6, 51], ⟨126, true, (3699/20000)⟩⟩, ⟨.polynomial 57, [45], ⟨123, true, (52269/500000)⟩⟩, ⟨.polynomial 58, [11], ⟨13, true, (281201/1000000)⟩⟩]
def state7 : List Endpoint := [⟨13, true, (281201/1000000)⟩, ⟨123, true, (52269/500000)⟩, ⟨126, true, (3699/20000)⟩, ⟨258, true, (94759/500000)⟩, ⟨36, true, (136577/1000000)⟩, ⟨248, true, (1621/12500)⟩, ⟨28, true, (131271/1000000)⟩, ⟨145, true, (21337/62500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 59, [7], ⟨134, false, (41163/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [86, 112, 121, 19, 1, 2, 0], ⟨136, false, (396483/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [87, 113, 122, 20, 44, 114], ⟨146, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [88, 114, 123, 21, 16, 113], ⟨469, true, (30837/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [89, 115, 124, 22, 121, 41, 98], ⟨569, true, (13463/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,3, true⟩, [87, 111, 120, 37, 131, 83], ⟨37, false, (492147/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,4, true⟩, [88, 112, 121, 38, 23, 82], ⟨47, false, (55697/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,3, true⟩, [89, 113, 122, 39, 93, 77], ⟨237, false, (435469/1000000)⟩⟩]
def state8 : List Endpoint := [⟨237, false, (435469/1000000)⟩, ⟨47, false, (55697/125000)⟩, ⟨37, false, (492147/1000000)⟩, ⟨569, true, (13463/100000)⟩, ⟨469, true, (30837/250000)⟩, ⟨146, true, (22547/200000)⟩, ⟨136, false, (396483/1000000)⟩, ⟨134, false, (41163/62500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 2,4, true⟩, [90, 114, 123, 40, 93, 74], ⟨247, false, (158203/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,1, false⟩, [91, 115, 124, 41, 134, 73], ⟨127, false, (314961/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [92, 116, 125, 42, 132, 55, 46], ⟨357, true, (27731/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [93, 117, 126, 43, 24, 121], ⟨479, true, (36201/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [94, 118, 127, 44, 130, 15, 47], ⟨578, true, (25693/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [95, 119, 128, 45, 24, 118], ⟨789, true, (102663/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [95, 116, 134, 18, 26, 113, 21], ⟨156, true, (164341/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [96, 117, 135, 19, 56, 54, 108], ⟨167, true, (108227/1000000)⟩⟩]
def state9 : List Endpoint := [⟨167, true, (108227/1000000)⟩, ⟨156, true, (164341/500000)⟩, ⟨789, true, (102663/1000000)⟩, ⟨578, true, (25693/125000)⟩, ⟨479, true, (36201/250000)⟩, ⟨357, true, (27731/125000)⟩, ⟨127, false, (314961/1000000)⟩, ⟨247, false, (158203/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨167, true, (108227/1000000)⟩, ⟨156, true, (164341/500000)⟩, ⟨789, true, (102663/1000000)⟩, ⟨578, true, (25693/125000)⟩, ⟨479, true, (36201/250000)⟩, ⟨357, true, (27731/125000)⟩, ⟨127, false, (314961/1000000)⟩, ⟨247, false, (158203/250000)⟩, ⟨237, false, (435469/1000000)⟩, ⟨47, false, (55697/125000)⟩, ⟨37, false, (492147/1000000)⟩, ⟨569, true, (13463/100000)⟩, ⟨469, true, (30837/250000)⟩, ⟨146, true, (22547/200000)⟩, ⟨136, false, (396483/1000000)⟩, ⟨134, false, (41163/62500)⟩, ⟨13, true, (281201/1000000)⟩, ⟨123, true, (52269/500000)⟩, ⟨126, true, (3699/20000)⟩, ⟨258, true, (94759/500000)⟩, ⟨248, true, (1621/12500)⟩, ⟨28, true, (131271/1000000)⟩, ⟨145, true, (21337/62500)⟩, ⟨139, true, (412897/1000000)⟩, ⟨129, true, (363821/1000000)⟩, ⟨125, true, (115373/250000)⟩, ⟨15, true, (281201/1000000)⟩, ⟨48, true, (63353/200000)⟩, ⟨29, true, (387541/1000000)⟩, ⟨24, true, (16107/50000)⟩, ⟨379, true, (28203/250000)⟩, ⟨369, true, (27713/200000)⟩, ⟨168, true, (34143/250000)⟩, ⟨267, true, (3017/25000)⟩, ⟨47, true, (46023/250000)⟩, ⟨257, true, (190671/1000000)⟩, ⟨389, true, (48511/500000)⟩, ⟨137, true, (41417/200000)⟩, ⟨127, true, (177821/1000000)⟩, ⟨17, true, (95201/1000000)⟩, ⟨138, true, (123863/1000000)⟩, ⟨358, true, (11779/125000)⟩, ⟨235, true, (75581/500000)⟩, ⟨38, true, (99539/1000000)⟩, ⟨234, true, (52269/500000)⟩, ⟨457, false, (296041/1000000)⟩, ⟨27, false, (328671/1000000)⟩, ⟨26, false, (83639/200000)⟩, ⟨158, false, (19788550699/25000000000)⟩, ⟨489, false, (141837114799/250000000000)⟩, ⟨149, false, (482041/1000000)⟩, ⟨148, false, (315918729223/500000000000)⟩, ⟨458, false, (16404971671/50000000000)⟩, ⟨145, false, (482041/1000000)⟩, ⟨135, false, (105821/125000)⟩, ⟨345, false, (222293/500000)⟩, ⟨129, false, (129879285889/250000000000)⟩, ⟨248, false, (1797661999/3906250000)⟩, ⟨124, false, (26215843521/31250000000)⟩, ⟨245, false, (298132992571/500000000000)⟩, ⟨239, false, (75727/125000)⟩, ⟨234, false, (14359580921/31250000000)⟩, ⟨89, false, (211909/250000)⟩, ⟨59, false, (145342237739/250000000000)⟩, ⟨15, false, (37674498241/62500000000)⟩, ⟨49, false, (157777196057/200000000000)⟩, ⟨48, false, (37883/62500)⟩, ⟨39, false, (12452739787/15625000000)⟩, ⟨38, false, (199462951471/500000000000)⟩, ⟨35, false, (105821/125000)⟩, ⟨34, false, (88777652347/125000000000)⟩, ⟨29, false, (51467021851/100000000000)⟩, ⟨28, false, (26524802991/62500000000)⟩, ⟨24, false, (302097127639/500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨135, true, (277707/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (76970846907/250000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (517959/1000000)⟩, ⟨345, true, (19179/125000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (205939755669/1000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (99428685927/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (517959/1000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (115904118741/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (36222347653/125000000000)⟩, ⟨35, true, (277707/500000)⟩, ⟨34, true, (35542058133/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 28, 30, 32, 33, 37, 38, 39, 41, 42, 44, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 67, 68, 71, 72, 73, 74, 75, 76, 77, 79, 80, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 103, 104, 106, 107, 108, 109, 110, 111, 112, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 142] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [64, 77, 39, 102, 29, 96, 95], ⟨247, true, (161261/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [64, 77, 99, 103, 104, 83, 13], ⟨467, true, (48927/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [61, 84, 94, 96, 91, 6, 78], ⟨679, true, (101079/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [61, 16, 21, 97, 100, 87, 43], ⟨368, true, (96421/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [11, 2, 37, 98, 50, 13], ⟨67, false, (11313/31250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [61, 80, 94, 43, 101, 27, 85], ⟨457, true, (170761/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [62, 81, 95, 44, 98, 7, 17], ⟨567, true, (149439/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 6,8, true⟩, [63, 82, 96, 45, 97, 39, 81], ⟨678, true, (100799/1000000)⟩⟩]
def state10 : List Endpoint := [⟨678, true, (100799/1000000)⟩, ⟨567, true, (149439/1000000)⟩, ⟨457, true, (170761/1000000)⟩, ⟨67, false, (11313/31250)⟩, ⟨368, true, (96421/1000000)⟩, ⟨679, true, (101079/1000000)⟩, ⟨467, true, (48927/500000)⟩, ⟨247, true, (161261/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [62, 85, 45, 13, 24, 34], ⟨17, true, (99677/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [62, 86, 88, 3, 115, 114, 25], ⟨37, true, (348423/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [63, 87, 89, 4, 54, 52, 27], ⟨237, true, (113533/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, true⟩, [64, 88, 90, 5, 70, 69], ⟨247, false, (126049/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [65, 89, 91, 6, 107, 37], ⟨127, true, (37793/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [66, 90, 92, 7, 33, 32, 104], ⟨278, true, (168239/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [67, 91, 93, 8, 69, 29], ⟨347, false, (122563/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [68, 92, 94, 9, 99, 56, 55], ⟨378, true, (10417/100000)⟩⟩]
def state11 : List Endpoint := [⟨378, true, (10417/100000)⟩, ⟨347, false, (122563/250000)⟩, ⟨278, true, (168239/1000000)⟩, ⟨127, true, (37793/200000)⟩, ⟨247, false, (126049/200000)⟩, ⟨237, true, (113533/1000000)⟩, ⟨37, true, (348423/1000000)⟩, ⟨17, true, (99677/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [69, 93, 95, 10, 68, 67], ⟨478, false, (225669/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,9, true⟩, [70, 94, 96, 11, 97, 67], ⟨479, false, (278099/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [71, 95, 97, 12, 99, 66], ⟨578, false, (29261/62500)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [2, 11, 97, 17, 125, 9, 62], ⟨36, true, (207969/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [3, 12, 98, 18, 64, 9, 117], ⟨236, true, (99807/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 0,2, false⟩, [70, 95, 33, 99, 50, 42, 49], ⟨26, true, (102283/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,1, true⟩, [71, 96, 34, 100, 117, 113, 46], ⟨126, true, (141483/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,7, true⟩, [72, 97, 35, 101, 22, 9, 112], ⟨267, true, (146981/1000000)⟩⟩]
def state12 : List Endpoint := [⟨267, true, (146981/1000000)⟩, ⟨126, true, (141483/500000)⟩, ⟨26, true, (102283/500000)⟩, ⟨236, true, (99807/1000000)⟩, ⟨36, true, (207969/1000000)⟩, ⟨578, false, (29261/62500)⟩, ⟨479, false, (278099/1000000)⟩, ⟨478, false, (225669/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [73, 98, 36, 102, 109, 8, 54], ⟨367, true, (138979/1000000)⟩⟩, ⟨.polynomial 60, [15, 93], ⟨78, true, (60179/250000)⟩⟩, ⟨.polynomial 0, [4, 129, 120], ⟨24, true, (195283/500000)⟩⟩, ⟨.polynomial 61, [7, 130, 113], ⟨34, true, (393969/1000000)⟩⟩, ⟨.polynomial 2, [18, 126, 58], ⟨39, true, (110847/200000)⟩⟩, ⟨.polynomial 62, [63, 127, 33], ⟨49, true, (52737/125000)⟩⟩, ⟨.polynomial 63, [132, 21, 107], ⟨15, true, (285677/1000000)⟩⟩, ⟨.polynomial 3, [5, 129, 33], ⟨89, true, (436379/1000000)⟩⟩]
def state13 : List Endpoint := [⟨89, true, (436379/1000000)⟩, ⟨15, true, (285677/1000000)⟩, ⟨49, true, (52737/125000)⟩, ⟨39, true, (110847/200000)⟩, ⟨34, true, (393969/1000000)⟩, ⟨24, true, (195283/500000)⟩, ⟨78, true, (60179/250000)⟩, ⟨367, true, (138979/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨89, true, (436379/1000000)⟩, ⟨15, true, (285677/1000000)⟩, ⟨49, true, (52737/125000)⟩, ⟨39, true, (110847/200000)⟩, ⟨34, true, (393969/1000000)⟩, ⟨24, true, (195283/500000)⟩, ⟨78, true, (60179/250000)⟩, ⟨367, true, (138979/1000000)⟩, ⟨267, true, (146981/1000000)⟩, ⟨126, true, (141483/500000)⟩, ⟨26, true, (102283/500000)⟩, ⟨236, true, (99807/1000000)⟩, ⟨578, false, (29261/62500)⟩, ⟨479, false, (278099/1000000)⟩, ⟨478, false, (225669/500000)⟩, ⟨347, false, (122563/250000)⟩, ⟨278, true, (168239/1000000)⟩, ⟨127, true, (37793/200000)⟩, ⟨247, false, (126049/200000)⟩, ⟨237, true, (113533/1000000)⟩, ⟨37, true, (348423/1000000)⟩, ⟨678, true, (100799/1000000)⟩, ⟨567, true, (149439/1000000)⟩, ⟨457, true, (170761/1000000)⟩, ⟨67, false, (11313/31250)⟩, ⟨368, true, (96421/1000000)⟩, ⟨679, true, (101079/1000000)⟩, ⟨467, true, (48927/500000)⟩, ⟨167, true, (108227/1000000)⟩, ⟨578, true, (25693/125000)⟩, ⟨127, false, (314961/1000000)⟩, ⟨237, false, (435469/1000000)⟩, ⟨37, false, (492147/1000000)⟩, ⟨469, true, (30837/250000)⟩, ⟨146, true, (22547/200000)⟩, ⟨136, false, (396483/1000000)⟩, ⟨134, false, (41163/62500)⟩, ⟨13, true, (281201/1000000)⟩, ⟨248, true, (1621/12500)⟩, ⟨139, true, (412897/1000000)⟩, ⟨48, true, (63353/200000)⟩, ⟨29, true, (387541/1000000)⟩, ⟨369, true, (27713/200000)⟩, ⟨168, true, (34143/250000)⟩, ⟨257, true, (190671/1000000)⟩, ⟨389, true, (48511/500000)⟩, ⟨137, true, (41417/200000)⟩, ⟨358, true, (11779/125000)⟩, ⟨457, false, (296041/1000000)⟩, ⟨27, false, (328671/1000000)⟩, ⟨26, false, (83639/200000)⟩, ⟨158, false, (19788550699/25000000000)⟩, ⟨489, false, (141837114799/250000000000)⟩, ⟨149, false, (482041/1000000)⟩, ⟨148, false, (315918729223/500000000000)⟩, ⟨458, false, (16404971671/50000000000)⟩, ⟨145, false, (482041/1000000)⟩, ⟨135, false, (105821/125000)⟩, ⟨345, false, (222293/500000)⟩, ⟨129, false, (129879285889/250000000000)⟩, ⟨248, false, (1797661999/3906250000)⟩, ⟨124, false, (26215843521/31250000000)⟩, ⟨245, false, (298132992571/500000000000)⟩, ⟨239, false, (75727/125000)⟩, ⟨234, false, (14359580921/31250000000)⟩, ⟨89, false, (211909/250000)⟩, ⟨59, false, (145342237739/250000000000)⟩, ⟨49, false, (157777196057/200000000000)⟩, ⟨48, false, (37883/62500)⟩, ⟨39, false, (12452739787/15625000000)⟩, ⟨38, false, (199462951471/500000000000)⟩, ⟨35, false, (105821/125000)⟩, ⟨34, false, (88777652347/125000000000)⟩, ⟨29, false, (51467021851/100000000000)⟩, ⟨28, false, (26524802991/62500000000)⟩, ⟨24, false, (302097127639/500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨135, true, (277707/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (517959/1000000)⟩, ⟨345, true, (19179/125000)⟩, ⟨279, true, (93/1000)⟩, ⟨128, true, (205939755669/1000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (99428685927/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (517959/1000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (115904118741/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (36222347653/125000000000)⟩, ⟨35, true, (277707/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 32, 35, 38, 40, 42, 44, 45, 46, 47, 48, 52, 55, 59, 60, 63, 64, 67, 68, 69, 73, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 139] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 64, [44, 17, 79], ⟨125, true, (118159/250000)⟩⟩, ⟨.polynomial 65, [87, 8, 28], ⟨347, true, (329833/1000000)⟩⟩, ⟨.polynomial 5, [25, 83, 81], ⟨145, true, (356761/1000000)⟩⟩, ⟨.polynomial 66, [37, 83, 46], ⟨148, true, (342307/1000000)⟩⟩, ⟨.polynomial 67, [31, 84, 25], ⟨478, true, (291653/1000000)⟩⟩, ⟨.polynomial 68, [85, 38, 81], ⟨489, true, (77337/250000)⟩⟩, ⟨.polynomial 69, [85, 28, 34], ⟨156, true, (175333/500000)⟩⟩, ⟨.polynomial 70, [35, 84, 33], ⟨169, true, (151153/500000)⟩⟩]
def state14 : List Endpoint := [⟨169, true, (151153/500000)⟩, ⟨156, true, (175333/500000)⟩, ⟨489, true, (77337/250000)⟩, ⟨478, true, (291653/1000000)⟩, ⟨148, true, (342307/1000000)⟩, ⟨145, true, (356761/1000000)⟩, ⟨347, true, (329833/1000000)⟩, ⟨125, true, (118159/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 71, [113, 107, 49, 112, 77], ⟨25, true, (60527/200000)⟩⟩, ⟨.polynomial 72, [13, 10, 46, 112, 80], ⟨14, true, (573/2500)⟩⟩, ⟨.polynomial 73, [115, 48, 15, 106, 84], ⟨234, true, (114003/1000000)⟩⟩, ⟨.polynomial 74, [116, 98, 48, 0, 83], ⟨123, true, (112961/1000000)⟩⟩, ⟨.polynomial 9, [117, 59, 116, 108, 82], ⟨235, true, (151449/1000000)⟩⟩, ⟨.polynomial 75, [118, 58, 16, 109, 76], ⟨38, true, (3999/40000)⟩⟩, ⟨.polynomial 75, [119, 59, 17, 110, 84], ⟨239, true, (9489/62500)⟩⟩, ⟨.polynomial 11, [3, 100, 111, 102, 79], ⟨138, true, (31923/250000)⟩⟩]
def state15 : List Endpoint := [⟨138, true, (31923/250000)⟩, ⟨239, true, (9489/62500)⟩, ⟨38, true, (3999/40000)⟩, ⟨235, true, (151449/1000000)⟩, ⟨123, true, (112961/1000000)⟩, ⟨234, true, (114003/1000000)⟩, ⟨14, true, (573/2500)⟩, ⟨25, true, (60527/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 76, [104, 0, 101, 100, 52], ⟨358, true, (4327/40000)⟩⟩, ⟨.polynomial 77, [1, 59, 56, 42, 52], ⟨389, true, (145039/1000000)⟩⟩, ⟨.polynomial 78, [8, 111, 120, 112, 93], ⟨146, true, (23001/200000)⟩⟩, ⟨.polynomial 79, [121, 111, 21, 112, 94], ⟨469, true, (126157/1000000)⟩⟩, ⟨.polynomial 80, [57, 17, 21, 107, 77], ⟨14, true, (29329/100000)⟩⟩, ⟨.polynomial 81, [58, 17, 0, 5, 57], ⟨18, true, (40603/200000)⟩⟩, ⟨.polynomial 16, [1, 101, 23, 103, 78], ⟨17, true, (111699/1000000)⟩⟩, ⟨.polynomial 17, [117, 102, 22, 104, 79], ⟨127, true, (38223/200000)⟩⟩]
def state16 : List Endpoint := [⟨127, true, (38223/200000)⟩, ⟨17, true, (111699/1000000)⟩, ⟨18, true, (40603/200000)⟩, ⟨14, true, (29329/100000)⟩, ⟨469, true, (126157/1000000)⟩, ⟨146, true, (23001/200000)⟩, ⟨389, true, (145039/1000000)⟩, ⟨358, true, (4327/40000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 82, [44, 113, 121, 43, 73], ⟨379, true, (65357/500000)⟩⟩, ⟨.polynomial 83, [31, 114, 122, 41, 74], ⟨789, true, (28929/250000)⟩⟩, ⟨.polynomial 84, [107, 55, 21, 105, 74], ⟨178, true, (4881/31250)⟩⟩, ⟨.polynomial 21, [68, 109, 126, 119, 94], ⟨259, true, (186343/1000000)⟩⟩, ⟨.polynomial 85, [30, 117, 125, 120, 101], ⟨479, true, (74051/500000)⟩⟩, ⟨.polynomial 23, [128, 23, 29, 111, 96], ⟨589, true, (10053/62500)⟩⟩, ⟨.polynomial 86, [55, 32, 106, 34, 12, 132, 98], ⟨369, true, (29963/200000)⟩⟩, ⟨.polynomial 87, [119, 8, 28, 51, 118, 132, 88], ⟨47, true, (223977/1000000)⟩⟩]
def state17 : List Endpoint := [⟨47, true, (223977/1000000)⟩, ⟨369, true, (29963/200000)⟩, ⟨589, true, (10053/62500)⟩, ⟨479, true, (74051/500000)⟩, ⟨259, true, (186343/1000000)⟩, ⟨178, true, (4881/31250)⟩, ⟨789, true, (28929/250000)⟩, ⟨379, true, (65357/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 88, [28, 43, 16, 125, 117, 41, 68], ⟨268, true, (109861/1000000)⟩⟩, ⟨.polynomial 89, [25, 129, 2, 123, 72, 0, 68], ⟨289, true, (52627/200000)⟩⟩, ⟨.polynomial 90, [62, 119, 55, 121, 7, 120, 49], ⟨168, true, (31331/200000)⟩⟩, ⟨.polynomial 91, [3, 19, 30, 72, 75, 81, 71], ⟨78, true, (267549/1000000)⟩⟩, ⟨.polynomial 27, [125, 15, 133, 130, 77, 117, 89], ⟨27, true, (115641/500000)⟩⟩, ⟨.polynomial 27, [126, 16, 134, 131, 78, 118, 86], ⟨149, true, (169603/500000)⟩⟩, ⟨.polynomial 92, [49, 0, 7, 132, 23, 19, 74], ⟨269, true, (24467/125000)⟩⟩, ⟨.polynomial 30, [117, 133, 128, 36, 11, 120, 92], ⟨257, true, (20471/100000)⟩⟩]
def state18 : List Endpoint := [⟨257, true, (20471/100000)⟩, ⟨269, true, (24467/125000)⟩, ⟨149, true, (169603/500000)⟩, ⟨27, true, (115641/500000)⟩, ⟨78, true, (267549/1000000)⟩, ⟨168, true, (31331/200000)⟩, ⟨289, true, (52627/200000)⟩, ⟨268, true, (109861/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨257, true, (20471/100000)⟩, ⟨269, true, (24467/125000)⟩, ⟨149, true, (169603/500000)⟩, ⟨27, true, (115641/500000)⟩, ⟨78, true, (267549/1000000)⟩, ⟨168, true, (31331/200000)⟩, ⟨289, true, (52627/200000)⟩, ⟨589, true, (10053/62500)⟩, ⟨479, true, (74051/500000)⟩, ⟨259, true, (186343/1000000)⟩, ⟨789, true, (28929/250000)⟩, ⟨379, true, (65357/500000)⟩, ⟨127, true, (38223/200000)⟩, ⟨17, true, (111699/1000000)⟩, ⟨18, true, (40603/200000)⟩, ⟨14, true, (29329/100000)⟩, ⟨469, true, (126157/1000000)⟩, ⟨146, true, (23001/200000)⟩, ⟨389, true, (145039/1000000)⟩, ⟨358, true, (4327/40000)⟩, ⟨138, true, (31923/250000)⟩, ⟨239, true, (9489/62500)⟩, ⟨38, true, (3999/40000)⟩, ⟨235, true, (151449/1000000)⟩, ⟨123, true, (112961/1000000)⟩, ⟨234, true, (114003/1000000)⟩, ⟨25, true, (60527/200000)⟩, ⟨156, true, (175333/500000)⟩, ⟨145, true, (356761/1000000)⟩, ⟨347, true, (329833/1000000)⟩, ⟨15, true, (285677/1000000)⟩, ⟨34, true, (393969/1000000)⟩, ⟨24, true, (195283/500000)⟩, ⟨367, true, (138979/1000000)⟩, ⟨267, true, (146981/1000000)⟩, ⟨126, true, (141483/500000)⟩, ⟨26, true, (102283/500000)⟩, ⟨236, true, (99807/1000000)⟩, ⟨578, false, (29261/62500)⟩, ⟨479, false, (278099/1000000)⟩, ⟨478, false, (225669/500000)⟩, ⟨347, false, (122563/250000)⟩, ⟨247, false, (126049/200000)⟩, ⟨37, true, (348423/1000000)⟩, ⟨678, true, (100799/1000000)⟩, ⟨457, true, (170761/1000000)⟩, ⟨67, false, (11313/31250)⟩, ⟨368, true, (96421/1000000)⟩, ⟨679, true, (101079/1000000)⟩, ⟨467, true, (48927/500000)⟩, ⟨167, true, (108227/1000000)⟩, ⟨127, false, (314961/1000000)⟩, ⟨237, false, (435469/1000000)⟩, ⟨37, false, (492147/1000000)⟩, ⟨136, false, (396483/1000000)⟩, ⟨134, false, (41163/62500)⟩, ⟨13, true, (281201/1000000)⟩, ⟨137, true, (41417/200000)⟩, ⟨457, false, (296041/1000000)⟩, ⟨27, false, (328671/1000000)⟩, ⟨26, false, (83639/200000)⟩, ⟨158, false, (19788550699/25000000000)⟩, ⟨489, false, (141837114799/250000000000)⟩, ⟨149, false, (482041/1000000)⟩, ⟨148, false, (315918729223/500000000000)⟩, ⟨458, false, (16404971671/50000000000)⟩, ⟨145, false, (482041/1000000)⟩, ⟨135, false, (105821/125000)⟩, ⟨345, false, (222293/500000)⟩, ⟨129, false, (129879285889/250000000000)⟩, ⟨248, false, (1797661999/3906250000)⟩, ⟨124, false, (26215843521/31250000000)⟩, ⟨245, false, (298132992571/500000000000)⟩, ⟨239, false, (75727/125000)⟩, ⟨234, false, (14359580921/31250000000)⟩, ⟨89, false, (211909/250000)⟩, ⟨59, false, (145342237739/250000000000)⟩, ⟨49, false, (157777196057/200000000000)⟩, ⟨48, false, (37883/62500)⟩, ⟨39, false, (12452739787/15625000000)⟩, ⟨38, false, (199462951471/500000000000)⟩, ⟨35, false, (105821/125000)⟩, ⟨34, false, (88777652347/125000000000)⟩, ⟨29, false, (51467021851/100000000000)⟩, ⟨28, false, (26524802991/62500000000)⟩, ⟨24, false, (302097127639/500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨135, true, (277707/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (517959/1000000)⟩, ⟨345, true, (19179/125000)⟩, ⟨279, true, (93/1000)⟩, ⟨128, true, (205939755669/1000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (517959/1000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (115904118741/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (277707/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 33, 37, 38, 41, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 58, 60, 61, 63, 64, 65, 66, 67, 68, 70, 71, 72, 75, 76, 77, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 144, 145] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 93, [47, 2, 86, 97, 18, 17, 64], ⟨369, true, (77201/500000)⟩⟩, ⟨.polynomial 32, [113, 92, 31, 30, 57, 46, 68], ⟨47, true, (229039/1000000)⟩⟩, ⟨.polynomial 94, [25, 7, 21, 37, 107, 29, 56], ⟨258, true, (43859/200000)⟩⟩, ⟨.polynomial 95, [35, 92, 107, 16, 29, 94, 54], ⟨45, true, (30363/100000)⟩⟩, ⟨.polynomial 96, [35, 54, 19, 37, 60, 53, 59], ⟨67, true, (168409/1000000)⟩⟩, ⟨.polynomial 97, [36, 49, 3, 52, 48, 95, 46], ⟨68, true, (12009/62500)⟩⟩, ⟨.polynomial 98, [31, 11, 109, 53, 30, 96, 61], ⟨268, true, (118897/1000000)⟩⟩, ⟨.polynomial 99, [104, 51, 98, 54, 64, 97, 48], ⟨168, true, (16407/100000)⟩⟩]
def state19 : List Endpoint := [⟨168, true, (16407/100000)⟩, ⟨268, true, (118897/1000000)⟩, ⟨68, true, (12009/62500)⟩, ⟨67, true, (168409/1000000)⟩, ⟨45, true, (30363/100000)⟩, ⟨258, true, (43859/200000)⟩, ⟨47, true, (229039/1000000)⟩, ⟨369, true, (77201/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 100, [40, 96, 112, 114, 4, 107, 47], ⟨25, true, (325449/1000000)⟩⟩, ⟨.polynomial 42, [12, 115, 108], ⟨29, true, (208641/500000)⟩⟩, ⟨.polynomial 43, [53, 116, 21], ⟨39, true, (572137/1000000)⟩⟩, ⟨.polynomial 44, [122, 5, 101], ⟨48, true, (11817/31250)⟩⟩, ⟨.polynomial 45, [10, 118, 20], ⟨49, true, (470141/1000000)⟩⟩, ⟨.polynomial 46, [123, 26, 102], ⟨15, true, (297699/1000000)⟩⟩, ⟨.polynomial 101, [9, 120, 62], ⟨69, true, (45311/125000)⟩⟩, ⟨.polynomial 47, [19, 121, 25], ⟨89, true, (95253/200000)⟩⟩]
def state20 : List Endpoint := [⟨89, true, (95253/200000)⟩, ⟨69, true, (45311/125000)⟩, ⟨15, true, (297699/1000000)⟩, ⟨49, true, (470141/1000000)⟩, ⟨48, true, (11817/31250)⟩, ⟨39, true, (572137/1000000)⟩, ⟨29, true, (208641/500000)⟩, ⟨25, true, (325449/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 102, [118, 17, 32], ⟨249, true, (414893/1000000)⟩⟩, ⟨.polynomial 103, [59, 116, 56], ⟨249, false, (50959/62500)⟩⟩, ⟨.polynomial 48, [18, 30, 107], ⟨125, true, (19553/40000)⟩⟩, ⟨.polynomial 49, [31, 118, 106], ⟨129, true, (75423/200000)⟩⟩, ⟨.polynomial 104, [61, 31, 59], ⟨349, false, (637637/1000000)⟩⟩, ⟨.polynomial 52, [53, 99], ⟨28, true, (31831/200000)⟩⟩, ⟨.polynomial 53, [10, 107], ⟨248, true, (19351/125000)⟩⟩, ⟨.polynomial 105, [66, 69], ⟨36, true, (56281/250000)⟩⟩]
def state21 : List Endpoint := [⟨36, true, (56281/250000)⟩, ⟨248, true, (19351/125000)⟩, ⟨28, true, (31831/200000)⟩, ⟨349, false, (637637/1000000)⟩, ⟨129, true, (75423/200000)⟩, ⟨125, true, (19553/40000)⟩, ⟨249, false, (50959/62500)⟩, ⟨249, true, (414893/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 57, [49], ⟨123, true, (114003/1000000)⟩⟩, ⟨.polynomial 58, [11], ⟨13, true, (297699/1000000)⟩⟩, ⟨.polynomial 59, [54], ⟨134, false, (643239/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [112, 129, 138, 63, 1, 2, 0], ⟨136, false, (381849/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [113, 130, 139, 64, 43, 131], ⟨146, true, (12487/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [114, 131, 140, 65, 16, 12], ⟨469, true, (136227/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [115, 132, 141, 66, 138, 39, 122], ⟨569, true, (135997/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [116, 133, 142, 67, 44, 43, 122], ⟨167, true, (5549/50000)⟩⟩]
def state22 : List Endpoint := [⟨167, true, (5549/50000)⟩, ⟨569, true, (135997/1000000)⟩, ⟨469, true, (136227/1000000)⟩, ⟨146, true, (12487/100000)⟩, ⟨136, false, (381849/1000000)⟩, ⟨134, false, (643239/1000000)⟩, ⟨13, true, (297699/1000000)⟩, ⟨123, true, (114003/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 0,4, true⟩, [115, 131, 138, 35, 64, 109], ⟨47, false, (433211/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,4, true⟩, [116, 132, 139, 36, 118, 15], ⟨247, false, (629859/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [117, 133, 140, 37, 10, 71, 33], ⟨367, true, (29397/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [118, 134, 141, 38, 24, 56], ⟨379, true, (65409/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [119, 135, 142, 39, 23, 19], ⟨479, true, (39981/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [120, 136, 143, 40, 146, 34, 44], ⟨578, true, (113059/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [121, 137, 144, 41, 32, 31, 124], ⟨678, true, (57797/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [122, 138, 145, 42, 23, 45], ⟨789, true, (16701/125000)⟩⟩]
def state23 : List Endpoint := [⟨789, true, (16701/125000)⟩, ⟨678, true, (57797/500000)⟩, ⟨578, true, (113059/500000)⟩, ⟨479, true, (39981/250000)⟩, ⟨379, true, (65409/500000)⟩, ⟨367, true, (29397/200000)⟩, ⟨247, false, (629859/1000000)⟩, ⟨47, false, (433211/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨789, true, (16701/125000)⟩, ⟨678, true, (57797/500000)⟩, ⟨578, true, (113059/500000)⟩, ⟨479, true, (39981/250000)⟩, ⟨379, true, (65409/500000)⟩, ⟨367, true, (29397/200000)⟩, ⟨247, false, (629859/1000000)⟩, ⟨47, false, (433211/1000000)⟩, ⟨167, true, (5549/50000)⟩, ⟨569, true, (135997/1000000)⟩, ⟨469, true, (136227/1000000)⟩, ⟨146, true, (12487/100000)⟩, ⟨136, false, (381849/1000000)⟩, ⟨134, false, (643239/1000000)⟩, ⟨13, true, (297699/1000000)⟩, ⟨123, true, (114003/1000000)⟩, ⟨248, true, (19351/125000)⟩, ⟨28, true, (31831/200000)⟩, ⟨349, false, (637637/1000000)⟩, ⟨129, true, (75423/200000)⟩, ⟨125, true, (19553/40000)⟩, ⟨249, false, (50959/62500)⟩, ⟨89, true, (95253/200000)⟩, ⟨69, true, (45311/125000)⟩, ⟨15, true, (297699/1000000)⟩, ⟨48, true, (11817/31250)⟩, ⟨39, true, (572137/1000000)⟩, ⟨29, true, (208641/500000)⟩, ⟨25, true, (325449/1000000)⟩, ⟨168, true, (16407/100000)⟩, ⟨47, true, (229039/1000000)⟩, ⟨369, true, (77201/500000)⟩, ⟨257, true, (20471/100000)⟩, ⟨269, true, (24467/125000)⟩, ⟨27, true, (115641/500000)⟩, ⟨289, true, (52627/200000)⟩, ⟨127, true, (38223/200000)⟩, ⟨17, true, (111699/1000000)⟩, ⟨18, true, (40603/200000)⟩, ⟨14, true, (29329/100000)⟩, ⟨389, true, (145039/1000000)⟩, ⟨358, true, (4327/40000)⟩, ⟨138, true, (31923/250000)⟩, ⟨239, true, (9489/62500)⟩, ⟨38, true, (3999/40000)⟩, ⟨234, true, (114003/1000000)⟩, ⟨156, true, (175333/500000)⟩, ⟨145, true, (356761/1000000)⟩, ⟨347, true, (329833/1000000)⟩, ⟨34, true, (393969/1000000)⟩, ⟨24, true, (195283/500000)⟩, ⟨267, true, (146981/1000000)⟩, ⟨578, false, (29261/62500)⟩, ⟨479, false, (278099/1000000)⟩, ⟨478, false, (225669/500000)⟩, ⟨347, false, (122563/250000)⟩, ⟨127, false, (314961/1000000)⟩, ⟨237, false, (435469/1000000)⟩, ⟨37, false, (492147/1000000)⟩, ⟨137, true, (41417/200000)⟩, ⟨457, false, (296041/1000000)⟩, ⟨27, false, (328671/1000000)⟩, ⟨26, false, (83639/200000)⟩, ⟨158, false, (19788550699/25000000000)⟩, ⟨489, false, (141837114799/250000000000)⟩, ⟨149, false, (482041/1000000)⟩, ⟨458, false, (16404971671/50000000000)⟩, ⟨145, false, (482041/1000000)⟩, ⟨135, false, (105821/125000)⟩, ⟨345, false, (222293/500000)⟩, ⟨129, false, (129879285889/250000000000)⟩, ⟨248, false, (1797661999/3906250000)⟩, ⟨124, false, (26215843521/31250000000)⟩, ⟨245, false, (298132992571/500000000000)⟩, ⟨239, false, (75727/125000)⟩, ⟨234, false, (14359580921/31250000000)⟩, ⟨89, false, (211909/250000)⟩, ⟨59, false, (145342237739/250000000000)⟩, ⟨49, false, (157777196057/200000000000)⟩, ⟨48, false, (37883/62500)⟩, ⟨39, false, (12452739787/15625000000)⟩, ⟨38, false, (199462951471/500000000000)⟩, ⟨35, false, (105821/125000)⟩, ⟨34, false, (88777652347/125000000000)⟩, ⟨29, false, (51467021851/100000000000)⟩, ⟨28, false, (26524802991/62500000000)⟩, ⟨24, false, (302097127639/500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨135, true, (277707/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (517959/1000000)⟩, ⟨345, true, (19179/125000)⟩, ⟨279, true, (93/1000)⟩, ⟨128, true, (205939755669/1000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (517959/1000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (277707/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 29, 30, 31, 32, 38, 39, 40, 41, 43, 46, 52, 53, 54, 55, 58, 59, 60, 61, 62, 65, 67, 68, 69, 71, 72, 74, 78, 79, 80, 81, 91, 92, 93, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 150, 151, 152, 153] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [77, 89, 107, 110, 111, 94, 10], ⟨467, true, (49957/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [74, 95, 103, 104, 101, 4, 90], ⟨679, true, (51719/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [8, 1, 53, 105, 63, 9], ⟨67, false, (44083/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [24, 13, 36, 106, 109, 99, 43], ⟨368, true, (19787/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,8, false⟩, [74, 92, 104, 40, 110, 46, 44], ⟨378, true, (118353/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [75, 93, 105, 41, 110, 52, 98], ⟨457, true, (21689/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [76, 94, 106, 42, 108, 52, 15], ⟨567, true, (77471/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [62, 6, 12, 104, 21, 46, 44], ⟨16, true, (204049/1000000)⟩⟩]
def state24 : List Endpoint := [⟨16, true, (204049/1000000)⟩, ⟨567, true, (77471/500000)⟩, ⟨457, true, (21689/125000)⟩, ⟨378, true, (118353/1000000)⟩, ⟨368, true, (19787/200000)⟩, ⟨67, false, (44083/125000)⟩, ⟨679, true, (51719/500000)⟩, ⟨467, true, (49957/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [75, 98, 100, 2, 47, 32], ⟨17, true, (114019/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [76, 99, 101, 3, 113, 29], ⟨127, true, (97119/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [77, 100, 102, 4, 79, 23], ⟨347, false, (240407/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [76, 99, 14, 103, 60, 25, 37], ⟨37, true, (369219/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [77, 100, 15, 104, 123, 4, 35], ⟨67, true, (90917/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [78, 101, 16, 105, 38, 51, 35], ⟨78, true, (3619/12500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [79, 102, 17, 106, 59, 29, 57], ⟨237, true, (121299/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [69, 16, 106, 14, 64, 3, 59], ⟨36, true, (230749/1000000)⟩⟩]
def state25 : List Endpoint := [⟨36, true, (230749/1000000)⟩, ⟨237, true, (121299/1000000)⟩, ⟨78, true, (3619/12500)⟩, ⟨67, true, (90917/500000)⟩, ⟨37, true, (369219/1000000)⟩, ⟨347, false, (240407/500000)⟩, ⟨127, true, (97119/500000)⟩, ⟨17, true, (114019/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,9,8), 6, 0,2, false⟩, [80, 103, 26, 107, 66, 33, 43], ⟨26, true, (1197/5000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,3, false⟩, [81, 104, 27, 108, 62, 123, 60], ⟨236, true, (21217/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,1, true⟩, [82, 105, 28, 109, 122, 119, 37], ⟨126, true, (57029/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [83, 106, 29, 110, 67, 14, 23], ⟨367, true, (77531/500000)⟩⟩, ⟨.polynomial 0, [3, 131, 123], ⟨24, true, (2127/5000)⟩⟩, ⟨.polynomial 61, [5, 132, 118], ⟨34, true, (416749/1000000)⟩⟩, ⟨.polynomial 2, [10, 129, 26], ⟨39, true, (593037/1000000)⟩⟩, ⟨.polynomial 62, [53, 130, 26], ⟨49, true, (481963/1000000)⟩⟩]
def state26 : List Endpoint := [⟨49, true, (481963/1000000)⟩, ⟨39, true, (593037/1000000)⟩, ⟨34, true, (416749/1000000)⟩, ⟨24, true, (2127/5000)⟩, ⟨367, true, (77531/500000)⟩, ⟨126, true, (57029/200000)⟩, ⟨236, true, (21217/200000)⟩, ⟨26, true, (1197/5000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨49, true, (481963/1000000)⟩, ⟨39, true, (593037/1000000)⟩, ⟨34, true, (416749/1000000)⟩, ⟨24, true, (2127/5000)⟩, ⟨367, true, (77531/500000)⟩, ⟨126, true, (57029/200000)⟩, ⟨236, true, (21217/200000)⟩, ⟨26, true, (1197/5000)⟩, ⟨237, true, (121299/1000000)⟩, ⟨78, true, (3619/12500)⟩, ⟨67, true, (90917/500000)⟩, ⟨37, true, (369219/1000000)⟩, ⟨347, false, (240407/500000)⟩, ⟨127, true, (97119/500000)⟩, ⟨17, true, (114019/1000000)⟩, ⟨567, true, (77471/500000)⟩, ⟨457, true, (21689/125000)⟩, ⟨368, true, (19787/200000)⟩, ⟨67, false, (44083/125000)⟩, ⟨679, true, (51719/500000)⟩, ⟨467, true, (49957/500000)⟩, ⟨789, true, (16701/125000)⟩, ⟨678, true, (57797/500000)⟩, ⟨578, true, (113059/500000)⟩, ⟨379, true, (65409/500000)⟩, ⟨247, false, (629859/1000000)⟩, ⟨47, false, (433211/1000000)⟩, ⟨167, true, (5549/50000)⟩, ⟨469, true, (136227/1000000)⟩, ⟨146, true, (12487/100000)⟩, ⟨136, false, (381849/1000000)⟩, ⟨134, false, (643239/1000000)⟩, ⟨13, true, (297699/1000000)⟩, ⟨248, true, (19351/125000)⟩, ⟨28, true, (31831/200000)⟩, ⟨349, false, (637637/1000000)⟩, ⟨48, true, (11817/31250)⟩, ⟨29, true, (208641/500000)⟩, ⟨25, true, (325449/1000000)⟩, ⟨168, true, (16407/100000)⟩, ⟨369, true, (77201/500000)⟩, ⟨257, true, (20471/100000)⟩, ⟨269, true, (24467/125000)⟩, ⟨27, true, (115641/500000)⟩, ⟨289, true, (52627/200000)⟩, ⟨389, true, (145039/1000000)⟩, ⟨358, true, (4327/40000)⟩, ⟨578, false, (29261/62500)⟩, ⟨479, false, (278099/1000000)⟩, ⟨478, false, (225669/500000)⟩, ⟨127, false, (314961/1000000)⟩, ⟨237, false, (435469/1000000)⟩, ⟨37, false, (492147/1000000)⟩, ⟨137, true, (41417/200000)⟩, ⟨457, false, (296041/1000000)⟩, ⟨27, false, (328671/1000000)⟩, ⟨26, false, (83639/200000)⟩, ⟨158, false, (19788550699/25000000000)⟩, ⟨489, false, (141837114799/250000000000)⟩, ⟨149, false, (482041/1000000)⟩, ⟨458, false, (16404971671/50000000000)⟩, ⟨145, false, (482041/1000000)⟩, ⟨135, false, (105821/125000)⟩, ⟨345, false, (222293/500000)⟩, ⟨129, false, (129879285889/250000000000)⟩, ⟨248, false, (1797661999/3906250000)⟩, ⟨124, false, (26215843521/31250000000)⟩, ⟨239, false, (75727/125000)⟩, ⟨234, false, (14359580921/31250000000)⟩, ⟨89, false, (211909/250000)⟩, ⟨59, false, (145342237739/250000000000)⟩, ⟨49, false, (157777196057/200000000000)⟩, ⟨48, false, (37883/62500)⟩, ⟨39, false, (12452739787/15625000000)⟩, ⟨38, false, (199462951471/500000000000)⟩, ⟨35, false, (105821/125000)⟩, ⟨34, false, (88777652347/125000000000)⟩, ⟨29, false, (51467021851/100000000000)⟩, ⟨28, false, (26524802991/62500000000)⟩, ⟨24, false, (302097127639/500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨135, true, (277707/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (517959/1000000)⟩, ⟨345, true, (19179/125000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (517959/1000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (277707/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 32, 34, 35, 36, 37, 38, 40, 41, 42, 49, 51, 52, 53, 55, 56, 57, 58, 59, 64, 65, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 63, [102, 14, 83], ⟨15, true, (300019/1000000)⟩⟩, ⟨.polynomial 106, [11, 100, 20], ⟨69, true, (11821/31250)⟩⟩, ⟨.polynomial 3, [11, 101, 23], ⟨89, true, (16129/31250)⟩⟩, ⟨.polynomial 107, [98, 45, 31], ⟨249, true, (424963/1000000)⟩⟩, ⟨.polynomial 64, [45, 17, 87], ⟨125, true, (122987/250000)⟩⟩, ⟨.polynomial 65, [95, 9, 25], ⟨347, true, (43497/125000)⟩⟩, ⟨.polynomial 108, [59, 30, 87], ⟨139, true, (430903/1000000)⟩⟩, ⟨.polynomial 5, [23, 92, 90], ⟨145, true, (44939/125000)⟩⟩]
def state27 : List Endpoint := [⟨145, true, (44939/125000)⟩, ⟨139, true, (430903/1000000)⟩, ⟨347, true, (43497/125000)⟩, ⟨125, true, (122987/250000)⟩, ⟨249, true, (424963/1000000)⟩, ⟨89, true, (16129/31250)⟩, ⟨69, true, (11821/31250)⟩, ⟨15, true, (300019/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 66, [37, 92, 47], ⟨148, true, (19097/50000)⟩⟩, ⟨.polynomial 67, [29, 93, 31], ⟨478, true, (77127/250000)⟩⟩, ⟨.polynomial 68, [94, 38, 90], ⟨489, true, (322227/1000000)⟩⟩, ⟨.polynomial 69, [94, 26, 38], ⟨156, true, (179461/500000)⟩⟩, ⟨.polynomial 70, [39, 93, 31], ⟨169, true, (153709/500000)⟩⟩, ⟨.polynomial 73, [118, 46, 16, 111, 91], ⟨234, true, (127143/1000000)⟩⟩, ⟨.polynomial 74, [119, 105, 46, 0, 90], ⟨123, true, (121117/1000000)⟩⟩, ⟨.polynomial 9, [120, 61, 119, 113, 89], ⟨235, true, (154699/1000000)⟩⟩]
def state28 : List Endpoint := [⟨235, true, (154699/1000000)⟩, ⟨123, true, (121117/1000000)⟩, ⟨234, true, (127143/1000000)⟩, ⟨169, true, (153709/500000)⟩, ⟨156, true, (179461/500000)⟩, ⟨489, true, (322227/1000000)⟩, ⟨478, true, (77127/250000)⟩, ⟨148, true, (19097/50000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 75, [121, 61, 17, 114, 83], ⟨38, true, (113303/1000000)⟩⟩, ⟨.polynomial 75, [122, 62, 18, 115, 91], ⟨239, true, (5377/31250)⟩⟩, ⟨.polynomial 11, [3, 107, 116, 109, 86], ⟨138, true, (129343/1000000)⟩⟩, ⟨.polynomial 76, [111, 0, 108, 107, 50], ⟨358, true, (55577/500000)⟩⟩, ⟨.polynomial 77, [1, 60, 13, 37, 50], ⟨389, true, (20493/125000)⟩⟩, ⟨.polynomial 79, [124, 17, 21, 116, 100], ⟨469, true, (139597/1000000)⟩⟩, ⟨.polynomial 80, [54, 14, 21, 113, 84], ⟨14, true, (61997/200000)⟩⟩, ⟨.polynomial 81, [55, 14, 0, 4, 54], ⟨18, true, (119549/500000)⟩⟩]
def state29 : List Endpoint := [⟨18, true, (119549/500000)⟩, ⟨14, true, (61997/200000)⟩, ⟨469, true, (139597/1000000)⟩, ⟨389, true, (20493/125000)⟩, ⟨358, true, (55577/500000)⟩, ⟨138, true, (129343/1000000)⟩, ⟨239, true, (5377/31250)⟩, ⟨38, true, (113303/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 16, [1, 107, 23, 109, 85], ⟨17, true, (117687/1000000)⟩⟩, ⟨.polynomial 17, [121, 108, 20, 110, 86], ⟨127, true, (194841/1000000)⟩⟩, ⟨.polynomial 109, [32, 13, 31, 66, 56], ⟨269, true, (100353/500000)⟩⟩, ⟨.polynomial 82, [38, 120, 126, 35, 82], ⟨379, true, (27759/200000)⟩⟩, ⟨.polynomial 84, [113, 51, 18, 111, 82], ⟨178, true, (3359/20000)⟩⟩, ⟨.polynomial 85, [29, 122, 128, 25, 106], ⟨479, true, (163879/1000000)⟩⟩, ⟨.polynomial 110, [28, 123, 129, 3, 107], ⟨679, true, (5231/50000)⟩⟩, ⟨.polynomial 111, [130, 75, 28, 124, 108], ⟨789, true, (140811/1000000)⟩⟩]
def state30 : List Endpoint := [⟨789, true, (140811/1000000)⟩, ⟨679, true, (5231/50000)⟩, ⟨479, true, (163879/1000000)⟩, ⟨178, true, (3359/20000)⟩, ⟨379, true, (27759/200000)⟩, ⟨269, true, (100353/500000)⟩, ⟨127, true, (194841/1000000)⟩, ⟨17, true, (117687/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 23, [133, 21, 29, 118, 103], ⟨589, true, (34961/200000)⟩⟩, ⟨.polynomial 86, [50, 33, 113, 35, 12, 136, 105], ⟨369, true, (33553/200000)⟩⟩, ⟨.polynomial 112, [131, 133, 120, 77, 30, 136, 60], ⟨259, true, (100387/500000)⟩⟩, ⟨.polynomial 87, [127, 10, 27, 46, 126, 137, 97], ⟨47, true, (117513/500000)⟩⟩, ⟨.polynomial 113, [23, 22, 2, 132, 29, 131, 66], ⟨249, true, (434871/1000000)⟩⟩, ⟨.polynomial 88, [28, 43, 18, 132, 126, 42, 68], ⟨268, true, (122917/1000000)⟩⟩, ⟨.polynomial 114, [129, 72, 15, 136, 70, 71, 114], ⟨128, true, (221551/1000000)⟩⟩, ⟨.polynomial 89, [26, 137, 5, 0, 32, 1, 69], ⟨289, true, (310917/1000000)⟩⟩]
def state31 : List Endpoint := [⟨289, true, (310917/1000000)⟩, ⟨128, true, (221551/1000000)⟩, ⟨268, true, (122917/1000000)⟩, ⟨249, true, (434871/1000000)⟩, ⟨47, true, (117513/500000)⟩, ⟨259, true, (100387/500000)⟩, ⟨369, true, (33553/200000)⟩, ⟨589, true, (34961/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨289, true, (310917/1000000)⟩, ⟨128, true, (221551/1000000)⟩, ⟨249, true, (434871/1000000)⟩, ⟨47, true, (117513/500000)⟩, ⟨259, true, (100387/500000)⟩, ⟨369, true, (33553/200000)⟩, ⟨589, true, (34961/200000)⟩, ⟨789, true, (140811/1000000)⟩, ⟨679, true, (5231/50000)⟩, ⟨479, true, (163879/1000000)⟩, ⟨178, true, (3359/20000)⟩, ⟨379, true, (27759/200000)⟩, ⟨127, true, (194841/1000000)⟩, ⟨17, true, (117687/1000000)⟩, ⟨18, true, (119549/500000)⟩, ⟨14, true, (61997/200000)⟩, ⟨469, true, (139597/1000000)⟩, ⟨389, true, (20493/125000)⟩, ⟨358, true, (55577/500000)⟩, ⟨138, true, (129343/1000000)⟩, ⟨239, true, (5377/31250)⟩, ⟨38, true, (113303/1000000)⟩, ⟨235, true, (154699/1000000)⟩, ⟨123, true, (121117/1000000)⟩, ⟨234, true, (127143/1000000)⟩, ⟨156, true, (179461/500000)⟩, ⟨478, true, (77127/250000)⟩, ⟨145, true, (44939/125000)⟩, ⟨139, true, (430903/1000000)⟩, ⟨347, true, (43497/125000)⟩, ⟨15, true, (300019/1000000)⟩, ⟨34, true, (416749/1000000)⟩, ⟨24, true, (2127/5000)⟩, ⟨367, true, (77531/500000)⟩, ⟨126, true, (57029/200000)⟩, ⟨236, true, (21217/200000)⟩, ⟨26, true, (1197/5000)⟩, ⟨37, true, (369219/1000000)⟩, ⟨347, false, (240407/500000)⟩, ⟨368, true, (19787/200000)⟩, ⟨67, false, (44083/125000)⟩, ⟨467, true, (49957/500000)⟩, ⟨678, true, (57797/500000)⟩, ⟨578, true, (113059/500000)⟩, ⟨247, false, (629859/1000000)⟩, ⟨167, true, (5549/50000)⟩, ⟨146, true, (12487/100000)⟩, ⟨136, false, (381849/1000000)⟩, ⟨134, false, (643239/1000000)⟩, ⟨13, true, (297699/1000000)⟩, ⟨349, false, (637637/1000000)⟩, ⟨48, true, (11817/31250)⟩, ⟨29, true, (208641/500000)⟩, ⟨25, true, (325449/1000000)⟩, ⟨578, false, (29261/62500)⟩, ⟨479, false, (278099/1000000)⟩, ⟨478, false, (225669/500000)⟩, ⟨127, false, (314961/1000000)⟩, ⟨237, false, (435469/1000000)⟩, ⟨37, false, (492147/1000000)⟩, ⟨137, true, (41417/200000)⟩, ⟨457, false, (296041/1000000)⟩, ⟨27, false, (328671/1000000)⟩, ⟨26, false, (83639/200000)⟩, ⟨158, false, (19788550699/25000000000)⟩, ⟨489, false, (141837114799/250000000000)⟩, ⟨149, false, (482041/1000000)⟩, ⟨458, false, (16404971671/50000000000)⟩, ⟨145, false, (482041/1000000)⟩, ⟨135, false, (105821/125000)⟩, ⟨345, false, (222293/500000)⟩, ⟨129, false, (129879285889/250000000000)⟩, ⟨248, false, (1797661999/3906250000)⟩, ⟨124, false, (26215843521/31250000000)⟩, ⟨239, false, (75727/125000)⟩, ⟨234, false, (14359580921/31250000000)⟩, ⟨89, false, (211909/250000)⟩, ⟨59, false, (145342237739/250000000000)⟩, ⟨49, false, (157777196057/200000000000)⟩, ⟨48, false, (37883/62500)⟩, ⟨39, false, (12452739787/15625000000)⟩, ⟨38, false, (199462951471/500000000000)⟩, ⟨35, false, (105821/125000)⟩, ⟨34, false, (88777652347/125000000000)⟩, ⟨29, false, (51467021851/100000000000)⟩, ⟨28, false, (26524802991/62500000000)⟩, ⟨24, false, (302097127639/500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨135, true, (277707/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (517959/1000000)⟩, ⟨345, true, (19179/125000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (517959/1000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (277707/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 32, 33, 34, 39, 42, 43, 44, 45, 46, 47, 51, 52, 57, 58, 60, 62, 63, 65, 67, 69, 70, 71, 72, 75, 76, 77, 78, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 26, [27, 100, 90, 2, 92, 4, 71], ⟨457, true, (35629/200000)⟩⟩, ⟨.polynomial 90, [46, 97, 43, 99, 11, 98, 39], ⟨168, true, (7139/40000)⟩⟩, ⟨.polynomial 91, [5, 21, 28, 51, 53, 62, 50], ⟨78, true, (15589/50000)⟩⟩, ⟨.polynomial 27, [103, 18, 109, 106, 55, 95, 69], ⟨27, true, (240241/1000000)⟩⟩, ⟨.polynomial 27, [104, 19, 110, 107, 56, 96, 66], ⟨149, true, (176173/500000)⟩⟩, ⟨.polynomial 92, [40, 0, 10, 108, 25, 51, 53], ⟨269, true, (113301/500000)⟩⟩, ⟨.polynomial 30, [95, 109, 106, 33, 10, 98, 72], ⟨257, true, (8321/40000)⟩⟩, ⟨.polynomial 115, [102, 117, 37, 104, 56, 101, 89], ⟨146, true, (126677/1000000)⟩⟩]
def state32 : List Endpoint := [⟨146, true, (126677/1000000)⟩, ⟨257, true, (8321/40000)⟩, ⟨269, true, (113301/500000)⟩, ⟨149, true, (176173/500000)⟩, ⟨27, true, (240241/1000000)⟩, ⟨78, true, (15589/50000)⟩, ⟨168, true, (7139/40000)⟩, ⟨457, true, (35629/200000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 32, [119, 100, 38, 37, 57, 7, 77], ⟨47, true, (246981/1000000)⟩⟩, ⟨.polynomial 94, [31, 7, 27, 43, 114, 34, 56], ⟨258, true, (9709/40000)⟩⟩, ⟨.polynomial 95, [42, 100, 114, 23, 63, 102, 67], ⟨45, true, (81489/250000)⟩⟩, ⟨.polynomial 96, [42, 56, 26, 44, 60, 52, 59], ⟨67, true, (19287/100000)⟩⟩, ⟨.polynomial 97, [43, 54, 3, 51, 49, 103, 50], ⟨68, true, (222427/1000000)⟩⟩, ⟨.polynomial 98, [37, 11, 116, 52, 36, 104, 61], ⟨268, true, (66227/500000)⟩⟩, ⟨.polynomial 35, [112, 101, 9, 53, 42, 105, 64], ⟨168, true, (96531/500000)⟩⟩, ⟨.polynomial 100, [47, 104, 119, 121, 4, 115, 70], ⟨25, true, (86141/250000)⟩⟩]
def state33 : List Endpoint := [⟨25, true, (86141/250000)⟩, ⟨168, true, (96531/500000)⟩, ⟨268, true, (66227/500000)⟩, ⟨68, true, (222427/1000000)⟩, ⟨67, true, (19287/100000)⟩, ⟨45, true, (81489/250000)⟩, ⟨258, true, (9709/40000)⟩, ⟨47, true, (246981/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 42, [12, 122, 116], ⟨29, true, (426241/1000000)⟩⟩, ⟨.polynomial 43, [54, 123, 28], ⟨39, true, (300507/500000)⟩⟩, ⟨.polynomial 44, [128, 5, 109], ⟨48, true, (408427/1000000)⟩⟩, ⟨.polynomial 45, [10, 125, 28], ⟨49, true, (25193/50000)⟩⟩, ⟨.polynomial 46, [129, 33, 110], ⟨15, true, (303687/1000000)⟩⟩, ⟨.polynomial 101, [9, 127, 29], ⟨69, true, (39049/100000)⟩⟩, ⟨.polynomial 47, [19, 128, 29], ⟨89, true, (545591/1000000)⟩⟩, ⟨.polynomial 102, [125, 17, 39], ⟨249, true, (459199/1000000)⟩⟩]
def state34 : List Endpoint := [⟨249, true, (459199/1000000)⟩, ⟨89, true, (545591/1000000)⟩, ⟨69, true, (39049/100000)⟩, ⟨15, true, (303687/1000000)⟩, ⟨49, true, (25193/50000)⟩, ⟨48, true, (408427/1000000)⟩, ⟨39, true, (300507/500000)⟩, ⟨29, true, (426241/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨249, true, (459199/1000000)⟩, ⟨89, true, (545591/1000000)⟩, ⟨69, true, (39049/100000)⟩, ⟨15, true, (303687/1000000)⟩, ⟨49, true, (25193/50000)⟩, ⟨48, true, (408427/1000000)⟩, ⟨39, true, (300507/500000)⟩, ⟨29, true, (426241/1000000)⟩, ⟨25, true, (86141/250000)⟩, ⟨168, true, (96531/500000)⟩, ⟨268, true, (66227/500000)⟩, ⟨68, true, (222427/1000000)⟩, ⟨45, true, (81489/250000)⟩, ⟨258, true, (9709/40000)⟩, ⟨47, true, (246981/1000000)⟩, ⟨146, true, (126677/1000000)⟩, ⟨257, true, (8321/40000)⟩, ⟨269, true, (113301/500000)⟩, ⟨27, true, (240241/1000000)⟩, ⟨457, true, (35629/200000)⟩, ⟨289, true, (310917/1000000)⟩, ⟨128, true, (221551/1000000)⟩, ⟨259, true, (100387/500000)⟩, ⟨369, true, (33553/200000)⟩, ⟨589, true, (34961/200000)⟩, ⟨178, true, (3359/20000)⟩, ⟨379, true, (27759/200000)⟩, ⟨127, true, (194841/1000000)⟩, ⟨17, true, (117687/1000000)⟩, ⟨18, true, (119549/500000)⟩, ⟨14, true, (61997/200000)⟩, ⟨389, true, (20493/125000)⟩, ⟨358, true, (55577/500000)⟩, ⟨239, true, (5377/31250)⟩, ⟨38, true, (113303/1000000)⟩, ⟨234, true, (127143/1000000)⟩, ⟨156, true, (179461/500000)⟩, ⟨347, true, (43497/125000)⟩, ⟨34, true, (416749/1000000)⟩, ⟨24, true, (2127/5000)⟩, ⟨236, true, (21217/200000)⟩, ⟨26, true, (1197/5000)⟩, ⟨37, true, (369219/1000000)⟩, ⟨347, false, (240407/500000)⟩, ⟨67, false, (44083/125000)⟩, ⟨578, true, (113059/500000)⟩, ⟨247, false, (629859/1000000)⟩, ⟨578, false, (29261/62500)⟩, ⟨479, false, (278099/1000000)⟩, ⟨478, false, (225669/500000)⟩, ⟨127, false, (314961/1000000)⟩, ⟨237, false, (435469/1000000)⟩, ⟨37, false, (492147/1000000)⟩, ⟨137, true, (41417/200000)⟩, ⟨457, false, (296041/1000000)⟩, ⟨27, false, (328671/1000000)⟩, ⟨26, false, (83639/200000)⟩, ⟨158, false, (19788550699/25000000000)⟩, ⟨489, false, (141837114799/250000000000)⟩, ⟨149, false, (482041/1000000)⟩, ⟨458, false, (16404971671/50000000000)⟩, ⟨145, false, (482041/1000000)⟩, ⟨135, false, (105821/125000)⟩, ⟨345, false, (222293/500000)⟩, ⟨129, false, (129879285889/250000000000)⟩, ⟨248, false, (1797661999/3906250000)⟩, ⟨124, false, (26215843521/31250000000)⟩, ⟨239, false, (75727/125000)⟩, ⟨234, false, (14359580921/31250000000)⟩, ⟨89, false, (211909/250000)⟩, ⟨59, false, (145342237739/250000000000)⟩, ⟨49, false, (157777196057/200000000000)⟩, ⟨48, false, (37883/62500)⟩, ⟨39, false, (12452739787/15625000000)⟩, ⟨38, false, (199462951471/500000000000)⟩, ⟨35, false, (105821/125000)⟩, ⟨34, false, (88777652347/125000000000)⟩, ⟨29, false, (51467021851/100000000000)⟩, ⟨28, false, (26524802991/62500000000)⟩, ⟨24, false, (302097127639/500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨135, true, (277707/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (517959/1000000)⟩, ⟨345, true, (19179/125000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (517959/1000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (277707/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 23, 24, 25, 28, 29, 30, 34, 35, 36, 37, 38, 39, 41, 42, 44, 45, 48, 49, 53, 55, 56, 59, 60, 61, 62, 64, 67, 68, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 103, [46, 92, 48], ⟨249, false, (407479/500000)⟩⟩, ⟨.polynomial 48, [17, 28, 84], ⟨125, true, (247933/500000)⟩⟩, ⟨.polynomial 49, [29, 94, 83], ⟨129, true, (380841/1000000)⟩⟩, ⟨.polynomial 104, [46, 29, 51], ⟨349, false, (310059/500000)⟩⟩, ⟨.polynomial 51, [23, 89, 87], ⟨145, true, (72829/200000)⟩⟩, ⟨.polynomial 116, [20, 89, 14], ⟨148, true, (412739/1000000)⟩⟩, ⟨.polynomial 117, [89, 51, 31], ⟨158, true, (121767/250000)⟩⟩, ⟨.polynomial 52, [46, 79], ⟨28, true, (3467/20000)⟩⟩]
def state35 : List Endpoint := [⟨28, true, (3467/20000)⟩, ⟨158, true, (121767/250000)⟩, ⟨148, true, (412739/1000000)⟩, ⟨145, true, (72829/200000)⟩, ⟨349, false, (310059/500000)⟩, ⟨129, true, (380841/1000000)⟩, ⟨125, true, (247933/500000)⟩, ⟨249, false, (407479/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 53, [13, 87], ⟨248, true, (33441/200000)⟩⟩, ⟨.polynomial 105, [51, 53], ⟨36, true, (15121/62500)⟩⟩, ⟨.polynomial 57, [45], ⟨123, true, (127143/1000000)⟩⟩, ⟨.polynomial 58, [14], ⟨13, true, (303687/1000000)⟩⟩, ⟨.polynomial 59, [7], ⟨134, false, (127171/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,8, true⟩, [92, 107, 115, 54, 5, 85], ⟨68, false, (7857/20000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [93, 108, 116, 55, 2, 3, 1], ⟨136, false, (186897/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,9, false⟩, [94, 109, 117, 56, 21, 48, 11], ⟨369, false, (310221/1000000)⟩⟩]
def state36 : List Endpoint := [⟨369, false, (310221/1000000)⟩, ⟨136, false, (186897/500000)⟩, ⟨68, false, (7857/20000)⟩, ⟨134, false, (127171/200000)⟩, ⟨13, true, (303687/1000000)⟩, ⟨123, true, (127143/1000000)⟩, ⟨36, true, (15121/62500)⟩, ⟨248, true, (33441/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [95, 110, 118, 57, 28, 112], ⟨456, true, (93117/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [96, 111, 119, 58, 47, 112], ⟨146, true, (1593/12500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [97, 112, 120, 59, 22, 18], ⟨469, true, (148237/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [98, 113, 121, 60, 119, 41, 105], ⟨569, true, (69109/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [99, 114, 122, 61, 48, 47, 105], ⟨167, true, (4499/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,4, true⟩, [98, 113, 119, 39, 100, 20], ⟨247, false, (157403/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [99, 114, 120, 40, 12, 62, 45], ⟨367, true, (2491/15625)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,8, false⟩, [100, 115, 121, 41, 57, 120, 54], ⟨378, true, (16223/125000)⟩⟩]
def state37 : List Endpoint := [⟨378, true, (16223/125000)⟩, ⟨367, true, (2491/15625)⟩, ⟨247, false, (157403/250000)⟩, ⟨167, true, (4499/40000)⟩, ⟨569, true, (69109/500000)⟩, ⟨469, true, (148237/1000000)⟩, ⟨146, true, (1593/12500)⟩, ⟨456, true, (93117/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [101, 116, 122, 42, 30, 57], ⟨379, true, (139693/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [102, 117, 123, 43, 29, 25], ⟨479, true, (174023/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [103, 118, 124, 44, 37, 36, 106], ⟨678, true, (30879/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,9, false⟩, [104, 119, 125, 45, 29, 44], ⟨679, true, (111507/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [105, 120, 126, 46, 29, 48], ⟨789, true, (154769/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [99, 111, 127, 130, 131, 12, 10], ⟨467, true, (50927/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [29, 11, 47, 124, 127, 118, 61], ⟨368, true, (20219/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [95, 112, 123, 58, 124, 67, 11], ⟨567, true, (78781/500000)⟩⟩]
def state38 : List Endpoint := [⟨567, true, (78781/500000)⟩, ⟨368, true, (20219/200000)⟩, ⟨467, true, (50927/500000)⟩, ⟨789, true, (154769/1000000)⟩, ⟨679, true, (111507/1000000)⟩, ⟨678, true, (30879/250000)⟩, ⟨479, true, (174023/1000000)⟩, ⟨379, true, (139693/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [96, 113, 124, 59, 45, 25, 56], ⟨578, true, (121431/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [76, 3, 10, 122, 21, 63, 61], ⟨16, true, (220849/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [95, 117, 119, 53, 64, 37], ⟨17, true, (23679/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [96, 118, 120, 54, 130, 33], ⟨127, true, (48899/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [97, 119, 121, 55, 99, 23], ⟨347, false, (476279/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [98, 120, 122, 56, 31, 30], ⟨178, true, (173599/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [97, 119, 12, 123, 76, 26, 44], ⟨37, true, (382863/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [98, 120, 13, 124, 141, 5, 41], ⟨67, true, (196549/1000000)⟩⟩]
def state39 : List Endpoint := [⟨67, true, (196549/1000000)⟩, ⟨37, true, (382863/1000000)⟩, ⟨178, true, (173599/1000000)⟩, ⟨347, false, (476279/1000000)⟩, ⟨127, true, (48899/250000)⟩, ⟨17, true, (23679/200000)⟩, ⟨16, true, (220849/1000000)⟩, ⟨578, true, (121431/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨67, true, (196549/1000000)⟩, ⟨37, true, (382863/1000000)⟩, ⟨178, true, (173599/1000000)⟩, ⟨347, false, (476279/1000000)⟩, ⟨127, true, (48899/250000)⟩, ⟨17, true, (23679/200000)⟩, ⟨578, true, (121431/500000)⟩, ⟨567, true, (78781/500000)⟩, ⟨368, true, (20219/200000)⟩, ⟨467, true, (50927/500000)⟩, ⟨789, true, (154769/1000000)⟩, ⟨679, true, (111507/1000000)⟩, ⟨678, true, (30879/250000)⟩, ⟨479, true, (174023/1000000)⟩, ⟨379, true, (139693/1000000)⟩, ⟨378, true, (16223/125000)⟩, ⟨247, false, (157403/250000)⟩, ⟨167, true, (4499/40000)⟩, ⟨469, true, (148237/1000000)⟩, ⟨146, true, (1593/12500)⟩, ⟨456, true, (93117/1000000)⟩, ⟨369, false, (310221/1000000)⟩, ⟨136, false, (186897/500000)⟩, ⟨68, false, (7857/20000)⟩, ⟨134, false, (127171/200000)⟩, ⟨13, true, (303687/1000000)⟩, ⟨123, true, (127143/1000000)⟩, ⟨248, true, (33441/200000)⟩, ⟨28, true, (3467/20000)⟩, ⟨145, true, (72829/200000)⟩, ⟨349, false, (310059/500000)⟩, ⟨129, true, (380841/1000000)⟩, ⟨89, true, (545591/1000000)⟩, ⟨48, true, (408427/1000000)⟩, ⟨29, true, (426241/1000000)⟩, ⟨25, true, (86141/250000)⟩, ⟨168, true, (96531/500000)⟩, ⟨45, true, (81489/250000)⟩, ⟨47, true, (246981/1000000)⟩, ⟨257, true, (8321/40000)⟩, ⟨269, true, (113301/500000)⟩, ⟨289, true, (310917/1000000)⟩, ⟨128, true, (221551/1000000)⟩, ⟨369, true, (33553/200000)⟩, ⟨18, true, (119549/500000)⟩, ⟨389, true, (20493/125000)⟩, ⟨358, true, (55577/500000)⟩, ⟨239, true, (5377/31250)⟩, ⟨38, true, (113303/1000000)⟩, ⟨234, true, (127143/1000000)⟩, ⟨347, true, (43497/125000)⟩, ⟨34, true, (416749/1000000)⟩, ⟨24, true, (2127/5000)⟩, ⟨578, false, (29261/62500)⟩, ⟨479, false, (278099/1000000)⟩, ⟨478, false, (225669/500000)⟩, ⟨127, false, (314961/1000000)⟩, ⟨237, false, (435469/1000000)⟩, ⟨37, false, (492147/1000000)⟩, ⟨137, true, (41417/200000)⟩, ⟨457, false, (296041/1000000)⟩, ⟨27, false, (328671/1000000)⟩, ⟨26, false, (83639/200000)⟩, ⟨158, false, (19788550699/25000000000)⟩, ⟨489, false, (141837114799/250000000000)⟩, ⟨149, false, (482041/1000000)⟩, ⟨458, false, (16404971671/50000000000)⟩, ⟨145, false, (482041/1000000)⟩, ⟨135, false, (105821/125000)⟩, ⟨345, false, (222293/500000)⟩, ⟨129, false, (129879285889/250000000000)⟩, ⟨248, false, (1797661999/3906250000)⟩, ⟨124, false, (26215843521/31250000000)⟩, ⟨239, false, (75727/125000)⟩, ⟨234, false, (14359580921/31250000000)⟩, ⟨89, false, (211909/250000)⟩, ⟨59, false, (145342237739/250000000000)⟩, ⟨49, false, (157777196057/200000000000)⟩, ⟨48, false, (37883/62500)⟩, ⟨39, false, (12452739787/15625000000)⟩, ⟨38, false, (199462951471/500000000000)⟩, ⟨35, false, (105821/125000)⟩, ⟨34, false, (88777652347/125000000000)⟩, ⟨29, false, (51467021851/100000000000)⟩, ⟨28, false, (26524802991/62500000000)⟩, ⟨24, false, (302097127639/500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨135, true, (277707/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (517959/1000000)⟩, ⟨345, true, (19179/125000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (517959/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (277707/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 35, 36, 37, 41, 45, 47, 48, 49, 52, 54, 56, 57, 60, 61, 63, 69, 71, 72, 73, 74, 75, 77, 78, 79, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 137, 138, 139, 140, 141, 142, 143, 144] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [65, 87, 13, 91, 33, 44, 32], ⟨78, true, (165449/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [66, 88, 14, 92, 50, 27, 48], ⟨237, true, (135809/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [57, 14, 92, 11, 53, 3, 50], ⟨36, true, (251889/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 0,2, false⟩, [67, 89, 21, 93, 55, 31, 37], ⟨26, true, (6403/25000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,3, false⟩, [68, 90, 22, 94, 53, 106, 51], ⟨236, true, (27889/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,1, true⟩, [69, 91, 23, 95, 106, 47, 36], ⟨126, true, (296249/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [70, 92, 24, 96, 56, 21, 20], ⟨367, true, (83587/500000)⟩⟩, ⟨.polynomial 0, [3, 114, 107], ⟨24, true, (11053/25000)⟩⟩]
def state40 : List Endpoint := [⟨24, true, (11053/25000)⟩, ⟨367, true, (83587/500000)⟩, ⟨126, true, (296249/1000000)⟩, ⟨236, true, (27889/250000)⟩, ⟨26, true, (6403/25000)⟩, ⟨36, true, (251889/1000000)⟩, ⟨237, true, (135809/1000000)⟩, ⟨78, true, (165449/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 61, [5, 115, 103], ⟨34, true, (437889/1000000)⟩⟩, ⟨.polynomial 2, [10, 112, 23], ⟨39, true, (153889/250000)⟩⟩, ⟨.polynomial 62, [48, 113, 23], ⟨49, true, (128501/250000)⟩⟩, ⟨.polynomial 63, [117, 16, 100], ⟨15, true, (60879/200000)⟩⟩, ⟨.polynomial 106, [12, 115, 23], ⟨69, true, (12533/31250)⟩⟩, ⟨.polynomial 3, [12, 116, 23], ⟨89, true, (578667/1000000)⟩⟩, ⟨.polynomial 118, [114, 113, 34], ⟨245, true, (279117/1000000)⟩⟩, ⟨.polynomial 107, [115, 55, 33], ⟨249, true, (467839/1000000)⟩⟩]
def state41 : List Endpoint := [⟨249, true, (467839/1000000)⟩, ⟨245, true, (279117/1000000)⟩, ⟨89, true, (578667/1000000)⟩, ⟨69, true, (12533/31250)⟩, ⟨15, true, (60879/200000)⟩, ⟨49, true, (128501/250000)⟩, ⟨39, true, (153889/250000)⟩, ⟨34, true, (437889/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 64, [55, 20, 105], ⟨125, true, (496621/1000000)⟩⟩, ⟨.polynomial 65, [112, 10, 26], ⟨347, true, (90507/250000)⟩⟩, ⟨.polynomial 119, [113, 61, 36], ⟨349, true, (204501/500000)⟩⟩, ⟨.polynomial 108, [78, 33, 106], ⟨139, true, (219889/500000)⟩⟩, ⟨.polynomial 66, [39, 110, 56], ⟨148, true, (206751/500000)⟩⟩, ⟨.polynomial 120, [112, 34, 108], ⟨149, true, (360023/1000000)⟩⟩, ⟨.polynomial 67, [31, 112, 34], ⟨478, true, (31837/100000)⟩⟩, ⟨.polynomial 68, [113, 41, 109], ⟨489, true, (334237/1000000)⟩⟩]
def state42 : List Endpoint := [⟨489, true, (334237/1000000)⟩, ⟨478, true, (31837/100000)⟩, ⟨149, true, (360023/1000000)⟩, ⟨148, true, (206751/500000)⟩, ⟨139, true, (219889/500000)⟩, ⟨349, true, (204501/500000)⟩, ⟨347, true, (90507/250000)⟩, ⟨125, true, (496621/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 69, [113, 31, 41], ⟨156, true, (363037/1000000)⟩⟩, ⟨.polynomial 121, [114, 31, 27], ⟨158, true, (509461/1000000)⟩⟩, ⟨.polynomial 70, [43, 113, 37], ⟨169, true, (158491/500000)⟩⟩, ⟨.polynomial 73, [136, 54, 19, 129, 111], ⟨234, true, (33381/250000)⟩⟩, ⟨.polynomial 9, [137, 74, 136, 130, 108], ⟨235, true, (77697/500000)⟩⟩, ⟨.polynomial 75, [138, 74, 19, 131, 102], ⟨38, true, (59831/500000)⟩⟩, ⟨.polynomial 11, [56, 124, 132, 126, 104], ⟨138, true, (65281/500000)⟩⟩, ⟨.polynomial 122, [57, 74, 26, 11, 53], ⟨239, true, (23539/125000)⟩⟩]
def state43 : List Endpoint := [⟨239, true, (23539/125000)⟩, ⟨138, true, (65281/500000)⟩, ⟨38, true, (59831/500000)⟩, ⟨235, true, (77697/500000)⟩, ⟨234, true, (33381/250000)⟩, ⟨169, true, (158491/500000)⟩, ⟨158, true, (509461/1000000)⟩, ⟨156, true, (363037/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨239, true, (23539/125000)⟩, ⟨138, true, (65281/500000)⟩, ⟨38, true, (59831/500000)⟩, ⟨235, true, (77697/500000)⟩, ⟨234, true, (33381/250000)⟩, ⟨169, true, (158491/500000)⟩, ⟨158, true, (509461/1000000)⟩, ⟨156, true, (363037/1000000)⟩, ⟨489, true, (334237/1000000)⟩, ⟨478, true, (31837/100000)⟩, ⟨149, true, (360023/1000000)⟩, ⟨148, true, (206751/500000)⟩, ⟨139, true, (219889/500000)⟩, ⟨349, true, (204501/500000)⟩, ⟨347, true, (90507/250000)⟩, ⟨125, true, (496621/1000000)⟩, ⟨249, true, (467839/1000000)⟩, ⟨245, true, (279117/1000000)⟩, ⟨89, true, (578667/1000000)⟩, ⟨69, true, (12533/31250)⟩, ⟨15, true, (60879/200000)⟩, ⟨49, true, (128501/250000)⟩, ⟨39, true, (153889/250000)⟩, ⟨34, true, (437889/1000000)⟩, ⟨24, true, (11053/25000)⟩, ⟨367, true, (83587/500000)⟩, ⟨126, true, (296249/1000000)⟩, ⟨236, true, (27889/250000)⟩, ⟨36, true, (251889/1000000)⟩, ⟨237, true, (135809/1000000)⟩, ⟨37, true, (382863/1000000)⟩, ⟨347, false, (476279/1000000)⟩, ⟨578, true, (121431/500000)⟩, ⟨368, true, (20219/200000)⟩, ⟨467, true, (50927/500000)⟩, ⟨678, true, (30879/250000)⟩, ⟨378, true, (16223/125000)⟩, ⟨247, false, (157403/250000)⟩, ⟨167, true, (4499/40000)⟩, ⟨146, true, (1593/12500)⟩, ⟨369, false, (310221/1000000)⟩, ⟨136, false, (186897/500000)⟩, ⟨68, false, (7857/20000)⟩, ⟨134, false, (127171/200000)⟩, ⟨13, true, (303687/1000000)⟩, ⟨123, true, (127143/1000000)⟩, ⟨248, true, (33441/200000)⟩, ⟨28, true, (3467/20000)⟩, ⟨145, true, (72829/200000)⟩, ⟨349, false, (310059/500000)⟩, ⟨29, true, (426241/1000000)⟩, ⟨25, true, (86141/250000)⟩, ⟨168, true, (96531/500000)⟩, ⟨45, true, (81489/250000)⟩, ⟨289, true, (310917/1000000)⟩, ⟨369, true, (33553/200000)⟩, ⟨578, false, (29261/62500)⟩, ⟨479, false, (278099/1000000)⟩, ⟨478, false, (225669/500000)⟩, ⟨127, false, (314961/1000000)⟩, ⟨237, false, (435469/1000000)⟩, ⟨37, false, (492147/1000000)⟩, ⟨137, true, (41417/200000)⟩, ⟨457, false, (296041/1000000)⟩, ⟨27, false, (328671/1000000)⟩, ⟨26, false, (83639/200000)⟩, ⟨158, false, (19788550699/25000000000)⟩, ⟨489, false, (141837114799/250000000000)⟩, ⟨149, false, (482041/1000000)⟩, ⟨458, false, (16404971671/50000000000)⟩, ⟨145, false, (482041/1000000)⟩, ⟨135, false, (105821/125000)⟩, ⟨345, false, (222293/500000)⟩, ⟨129, false, (129879285889/250000000000)⟩, ⟨248, false, (1797661999/3906250000)⟩, ⟨124, false, (26215843521/31250000000)⟩, ⟨239, false, (75727/125000)⟩, ⟨89, false, (211909/250000)⟩, ⟨59, false, (145342237739/250000000000)⟩, ⟨49, false, (157777196057/200000000000)⟩, ⟨48, false, (37883/62500)⟩, ⟨39, false, (12452739787/15625000000)⟩, ⟨35, false, (105821/125000)⟩, ⟨34, false, (88777652347/125000000000)⟩, ⟨29, false, (51467021851/100000000000)⟩, ⟨24, false, (302097127639/500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨135, true, (277707/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (517959/1000000)⟩, ⟨345, true, (19179/125000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (517959/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (277707/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 33, 35, 38, 40, 41, 44, 47, 48, 49, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 66, 67, 68, 69, 73, 75, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 76, [97, 1, 94, 93, 43], ⟨358, true, (112739/1000000)⟩⟩, ⟨.polynomial 77, [2, 56, 13, 34, 42], ⟨389, true, (177539/1000000)⟩⟩, ⟨.polynomial 123, [55, 102, 109, 19, 87], ⟨456, true, (18627/200000)⟩⟩, ⟨.polynomial 79, [110, 19, 24, 103, 88], ⟨469, true, (151129/1000000)⟩⟩, ⟨.polynomial 80, [48, 52, 24, 100, 75], ⟨14, true, (316867/1000000)⟩⟩, ⟨.polynomial 81, [49, 16, 0, 6, 48], ⟨18, true, (262553/1000000)⟩⟩, ⟨.polynomial 16, [1, 95, 26, 97, 76], ⟨17, true, (119859/1000000)⟩⟩, ⟨.polynomial 17, [108, 96, 22, 98, 77], ⟨127, true, (97871/500000)⟩⟩]
def state44 : List Endpoint := [⟨127, true, (97871/500000)⟩, ⟨17, true, (119859/1000000)⟩, ⟨18, true, (262553/1000000)⟩, ⟨14, true, (316867/1000000)⟩, ⟨469, true, (151129/1000000)⟩, ⟨456, true, (18627/200000)⟩, ⟨389, true, (177539/1000000)⟩, ⟨358, true, (112739/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 124, [99, 14, 19, 97, 78], ⟨178, true, (89033/500000)⟩⟩, ⟨.polynomial 125, [51, 49, 37, 95, 28], ⟨368, false, (30683/125000)⟩⟩, ⟨.polynomial 126, [37, 62, 36, 43, 51], ⟨268, true, (6887/50000)⟩⟩, ⟨.polynomial 109, [38, 16, 37, 66, 52], ⟨269, true, (113781/500000)⟩⟩, ⟨.polynomial 82, [42, 110, 115, 41, 76], ⟨379, true, (73381/500000)⟩⟩, ⟨.polynomial 21, [63, 105, 118, 29, 92], ⟨259, true, (107853/500000)⟩⟩, ⟨.polynomial 85, [35, 112, 117, 30, 98], ⟨479, true, (177417/1000000)⟩⟩, ⟨.polynomial 110, [34, 113, 118, 3, 99], ⟨679, true, (11359/100000)⟩⟩]
def state45 : List Endpoint := [⟨679, true, (11359/100000)⟩, ⟨479, true, (177417/1000000)⟩, ⟨259, true, (107853/500000)⟩, ⟨379, true, (73381/500000)⟩, ⟨269, true, (113781/500000)⟩, ⟨268, true, (6887/50000)⟩, ⟨368, false, (30683/125000)⟩, ⟨178, true, (89033/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 111, [119, 70, 34, 114, 100], ⟨789, true, (80373/500000)⟩⟩, ⟨.polynomial 22, [39, 109, 122, 30, 96], ⟨359, true, (43443/200000)⟩⟩, ⟨.polynomial 23, [123, 26, 36, 110, 97], ⟨589, true, (7457/40000)⟩⟩, ⟨.polynomial 86, [52, 40, 105, 42, 17, 126, 99], ⟨369, true, (45039/250000)⟩⟩, ⟨.polynomial 113, [25, 24, 0, 121, 32, 120, 61], ⟨249, true, (94457/200000)⟩⟩, ⟨.polynomial 114, [117, 68, 16, 123, 65, 67, 104], ⟨128, true, (239411/1000000)⟩⟩, ⟨.polynomial 89, [27, 124, 2, 0, 34, 11, 63], ⟨289, true, (356307/1000000)⟩⟩, ⟨.polynomial 26, [71, 121, 112, 2, 114, 9, 96], ⟨457, true, (37669/200000)⟩⟩]
def state46 : List Endpoint := [⟨457, true, (37669/200000)⟩, ⟨289, true, (356307/1000000)⟩, ⟨128, true, (239411/1000000)⟩, ⟨249, true, (94457/200000)⟩, ⟨369, true, (45039/250000)⟩, ⟨589, true, (7457/40000)⟩, ⟨359, true, (43443/200000)⟩, ⟨789, true, (80373/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 127, [48, 49, 124, 54, 131, 53, 55], ⟨26, true, (256461/1000000)⟩⟩, ⟨.polynomial 27, [123, 20, 128, 126, 75, 116, 93], ⟨27, true, (243297/1000000)⟩⟩, ⟨.polynomial 92, [53, 36, 6, 127, 26, 65, 69], ⟨269, true, (123829/500000)⟩⟩, ⟨.polynomial 30, [115, 128, 125, 75, 13, 118, 95], ⟨257, true, (1059/5000)⟩⟩, ⟨.polynomial 115, [121, 135, 48, 123, 72, 25, 110], ⟨146, true, (15983/125000)⟩⟩, ⟨.polynomial 32, [137, 120, 49, 43, 73, 5, 100], ⟨47, true, (258751/1000000)⟩⟩, ⟨.polynomial 94, [33, 82, 29, 56, 132, 37, 71], ⟨258, true, (129967/500000)⟩⟩, ⟨.polynomial 95, [55, 120, 48, 24, 82, 122, 90], ⟨45, true, (169253/500000)⟩⟩]
def state47 : List Endpoint := [⟨45, true, (169253/500000)⟩, ⟨258, true, (129967/500000)⟩, ⟨47, true, (258751/1000000)⟩, ⟨146, true, (15983/125000)⟩, ⟨257, true, (1059/5000)⟩, ⟨269, true, (123829/500000)⟩, ⟨27, true, (243297/1000000)⟩, ⟨26, true, (256461/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨45, true, (169253/500000)⟩, ⟨258, true, (129967/500000)⟩, ⟨47, true, (258751/1000000)⟩, ⟨146, true, (15983/125000)⟩, ⟨257, true, (1059/5000)⟩, ⟨269, true, (123829/500000)⟩, ⟨27, true, (243297/1000000)⟩, ⟨26, true, (256461/1000000)⟩, ⟨457, true, (37669/200000)⟩, ⟨289, true, (356307/1000000)⟩, ⟨128, true, (239411/1000000)⟩, ⟨369, true, (45039/250000)⟩, ⟨589, true, (7457/40000)⟩, ⟨359, true, (43443/200000)⟩, ⟨789, true, (80373/500000)⟩, ⟨679, true, (11359/100000)⟩, ⟨479, true, (177417/1000000)⟩, ⟨259, true, (107853/500000)⟩, ⟨379, true, (73381/500000)⟩, ⟨368, false, (30683/125000)⟩, ⟨178, true, (89033/500000)⟩, ⟨127, true, (97871/500000)⟩, ⟨17, true, (119859/1000000)⟩, ⟨18, true, (262553/1000000)⟩, ⟨14, true, (316867/1000000)⟩, ⟨469, true, (151129/1000000)⟩, ⟨456, true, (18627/200000)⟩, ⟨389, true, (177539/1000000)⟩, ⟨358, true, (112739/1000000)⟩, ⟨38, true, (59831/500000)⟩, ⟨235, true, (77697/500000)⟩, ⟨234, true, (33381/250000)⟩, ⟨478, true, (31837/100000)⟩, ⟨149, true, (360023/1000000)⟩, ⟨139, true, (219889/500000)⟩, ⟨347, true, (90507/250000)⟩, ⟨39, true, (153889/250000)⟩, ⟨34, true, (437889/1000000)⟩, ⟨367, true, (83587/500000)⟩, ⟨126, true, (296249/1000000)⟩, ⟨37, true, (382863/1000000)⟩, ⟨347, false, (476279/1000000)⟩, ⟨578, true, (121431/500000)⟩, ⟨368, true, (20219/200000)⟩, ⟨467, true, (50927/500000)⟩, ⟨678, true, (30879/250000)⟩, ⟨378, true, (16223/125000)⟩, ⟨247, false, (157403/250000)⟩, ⟨167, true, (4499/40000)⟩, ⟨136, false, (186897/500000)⟩, ⟨134, false, (127171/200000)⟩, ⟨13, true, (303687/1000000)⟩, ⟨123, true, (127143/1000000)⟩, ⟨349, false, (310059/500000)⟩, ⟨578, false, (29261/62500)⟩, ⟨479, false, (278099/1000000)⟩, ⟨478, false, (225669/500000)⟩, ⟨237, false, (435469/1000000)⟩, ⟨37, false, (492147/1000000)⟩, ⟨137, true, (41417/200000)⟩, ⟨457, false, (296041/1000000)⟩, ⟨27, false, (328671/1000000)⟩, ⟨26, false, (83639/200000)⟩, ⟨158, false, (19788550699/25000000000)⟩, ⟨489, false, (141837114799/250000000000)⟩, ⟨149, false, (482041/1000000)⟩, ⟨458, false, (16404971671/50000000000)⟩, ⟨145, false, (482041/1000000)⟩, ⟨135, false, (105821/125000)⟩, ⟨345, false, (222293/500000)⟩, ⟨129, false, (129879285889/250000000000)⟩, ⟨248, false, (1797661999/3906250000)⟩, ⟨124, false, (26215843521/31250000000)⟩, ⟨239, false, (75727/125000)⟩, ⟨89, false, (211909/250000)⟩, ⟨59, false, (145342237739/250000000000)⟩, ⟨49, false, (157777196057/200000000000)⟩, ⟨48, false, (37883/62500)⟩, ⟨39, false, (12452739787/15625000000)⟩, ⟨29, false, (51467021851/100000000000)⟩, ⟨24, false, (302097127639/500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (517959/1000000)⟩, ⟨345, true, (19179/125000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (517959/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (277707/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 41, 42, 44, 46, 54, 55, 57, 58, 62, 63, 64, 65, 66, 67, 68, 69, 70, 73, 75, 76, 77, 81, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 96, [37, 48, 24, 38, 51, 44, 50], ⟨67, true, (209411/1000000)⟩⟩, ⟨.polynomial 128, [32, 49, 96, 39, 53, 45, 51], ⟨267, true, (90081/500000)⟩⟩, ⟨.polynomial 97, [39, 47, 4, 45, 42, 87, 43], ⟨68, true, (243241/1000000)⟩⟩, ⟨.polynomial 35, [93, 84, 36, 46, 37, 88, 56], ⟨168, true, (101163/500000)⟩⟩, ⟨.polynomial 129, [41, 24, 28, 50, 55, 36, 54], ⟨78, true, (339357/1000000)⟩⟩, ⟨.polynomial 130, [108, 66, 45], ⟨237, true, (18399/125000)⟩⟩, ⟨.polynomial 131, [109, 85, 42], ⟨239, true, (38777/200000)⟩⟩, ⟨.polynomial 41, [14, 108, 101], ⟨24, true, (442461/1000000)⟩⟩]
def state48 : List Endpoint := [⟨24, true, (442461/1000000)⟩, ⟨239, true, (38777/200000)⟩, ⟨237, true, (18399/125000)⟩, ⟨78, true, (339357/1000000)⟩, ⟨168, true, (101163/500000)⟩, ⟨68, true, (243241/1000000)⟩, ⟨267, true, (90081/500000)⟩, ⟨67, true, (209411/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 42, [14, 105, 100], ⟨29, true, (429297/1000000)⟩⟩, ⟨.polynomial 132, [67, 11, 50], ⟨34, false, (28387/40000)⟩⟩, ⟨.polynomial 43, [50, 107, 28], ⟨39, true, (4981/8000)⟩⟩, ⟨.polynomial 44, [112, 8, 96], ⟨48, true, (429241/1000000)⟩⟩, ⟨.polynomial 45, [14, 109, 28], ⟨49, true, (33073/62500)⟩⟩, ⟨.polynomial 46, [113, 35, 97], ⟨15, true, (305859/1000000)⟩⟩, ⟨.polynomial 101, [13, 111, 29], ⟨69, true, (416001/1000000)⟩⟩, ⟨.polynomial 47, [10, 112, 29], ⟨89, true, (593103/1000000)⟩⟩]
def state49 : List Endpoint := [⟨89, true, (593103/1000000)⟩, ⟨69, true, (416001/1000000)⟩, ⟨15, true, (305859/1000000)⟩, ⟨49, true, (33073/62500)⟩, ⟨48, true, (429241/1000000)⟩, ⟨39, true, (4981/8000)⟩, ⟨34, false, (28387/40000)⟩, ⟨29, true, (429297/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 133, [110, 109, 42], ⟨245, true, (55827/200000)⟩⟩, ⟨.polynomial 134, [111, 15, 61], ⟨247, true, (46877/125000)⟩⟩, ⟨.polynomial 102, [112, 23, 43], ⟨249, true, (491787/1000000)⟩⟩, ⟨.polynomial 103, [66, 111, 74], ⟨249, false, (814711/1000000)⟩⟩, ⟨.polynomial 48, [24, 41, 104], ⟨125, true, (250271/500000)⟩⟩, ⟨.polynomial 49, [42, 113, 103], ⟨129, true, (190871/500000)⟩⟩, ⟨.polynomial 104, [63, 40, 77], ⟨349, false, (9494/15625)⟩⟩, ⟨.polynomial 135, [72, 42, 19], ⟨138, false, (104233/250000)⟩⟩]
def state50 : List Endpoint := [⟨138, false, (104233/250000)⟩, ⟨349, false, (9494/15625)⟩, ⟨129, true, (190871/500000)⟩, ⟨125, true, (250271/500000)⟩, ⟨249, false, (814711/1000000)⟩, ⟨249, true, (491787/1000000)⟩, ⟨247, true, (46877/125000)⟩, ⟨245, true, (55827/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 51, [32, 110, 108], ⟨145, true, (74869/200000)⟩⟩, ⟨.polynomial 116, [28, 110, 21], ⟨148, true, (42319/100000)⟩⟩, ⟨.polynomial 117, [110, 68, 46], ⟨158, true, (64241/125000)⟩⟩, ⟨.polynomial 52, [19, 104], ⟨28, true, (90151/500000)⟩⟩, ⟨.polynomial 53, [16, 108], ⟨248, true, (87863/500000)⟩⟩, ⟨.polynomial 136, [26, 91], ⟨268, true, (28761/200000)⟩⟩, ⟨.polynomial 57, [61], ⟨123, true, (33381/250000)⟩⟩, ⟨.polynomial 58, [17], ⟨13, true, (305859/1000000)⟩⟩]
def state51 : List Endpoint := [⟨13, true, (305859/1000000)⟩, ⟨123, true, (33381/250000)⟩, ⟨268, true, (28761/200000)⟩, ⟨248, true, (87863/500000)⟩, ⟨28, true, (90151/500000)⟩, ⟨158, true, (64241/125000)⟩, ⟨148, true, (42319/100000)⟩, ⟨145, true, (74869/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 59, [7], ⟨134, false, (125131/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,8, true⟩, [113, 127, 134, 40, 5, 110], ⟨68, false, (19589/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [114, 128, 135, 41, 2, 3, 1], ⟨136, false, (365417/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,9, false⟩, [115, 129, 136, 42, 24, 28, 12], ⟨369, false, (294883/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [116, 130, 137, 43, 36, 19], ⟨456, true, (95069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [117, 131, 138, 44, 61, 132], ⟨146, true, (128499/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,8, true⟩, [118, 132, 139, 45, 26, 9], ⟨468, true, (46559/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [119, 133, 140, 46, 26, 20], ⟨469, true, (157149/1000000)⟩⟩]
def state52 : List Endpoint := [⟨469, true, (157149/1000000)⟩, ⟨468, true, (46559/500000)⟩, ⟨146, true, (128499/1000000)⟩, ⟨456, true, (95069/1000000)⟩, ⟨369, false, (294883/1000000)⟩, ⟨136, false, (365417/1000000)⟩, ⟨68, false, (19589/50000)⟩, ⟨134, false, (125131/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨469, true, (157149/1000000)⟩, ⟨468, true, (46559/500000)⟩, ⟨146, true, (128499/1000000)⟩, ⟨456, true, (95069/1000000)⟩, ⟨369, false, (294883/1000000)⟩, ⟨136, false, (365417/1000000)⟩, ⟨68, false, (19589/50000)⟩, ⟨134, false, (125131/200000)⟩, ⟨13, true, (305859/1000000)⟩, ⟨123, true, (33381/250000)⟩, ⟨268, true, (28761/200000)⟩, ⟨248, true, (87863/500000)⟩, ⟨28, true, (90151/500000)⟩, ⟨158, true, (64241/125000)⟩, ⟨148, true, (42319/100000)⟩, ⟨145, true, (74869/200000)⟩, ⟨138, false, (104233/250000)⟩, ⟨349, false, (9494/15625)⟩, ⟨129, true, (190871/500000)⟩, ⟨125, true, (250271/500000)⟩, ⟨249, false, (814711/1000000)⟩, ⟨249, true, (491787/1000000)⟩, ⟨247, true, (46877/125000)⟩, ⟨89, true, (593103/1000000)⟩, ⟨69, true, (416001/1000000)⟩, ⟨15, true, (305859/1000000)⟩, ⟨49, true, (33073/62500)⟩, ⟨48, true, (429241/1000000)⟩, ⟨39, true, (4981/8000)⟩, ⟨34, false, (28387/40000)⟩, ⟨29, true, (429297/1000000)⟩, ⟨24, true, (442461/1000000)⟩, ⟨239, true, (38777/200000)⟩, ⟨237, true, (18399/125000)⟩, ⟨168, true, (101163/500000)⟩, ⟨68, true, (243241/1000000)⟩, ⟨67, true, (209411/1000000)⟩, ⟨45, true, (169253/500000)⟩, ⟨258, true, (129967/500000)⟩, ⟨47, true, (258751/1000000)⟩, ⟨257, true, (1059/5000)⟩, ⟨269, true, (123829/500000)⟩, ⟨27, true, (243297/1000000)⟩, ⟨26, true, (256461/1000000)⟩, ⟨457, true, (37669/200000)⟩, ⟨289, true, (356307/1000000)⟩, ⟨128, true, (239411/1000000)⟩, ⟨369, true, (45039/250000)⟩, ⟨589, true, (7457/40000)⟩, ⟨359, true, (43443/200000)⟩, ⟨259, true, (107853/500000)⟩, ⟨127, true, (97871/500000)⟩, ⟨17, true, (119859/1000000)⟩, ⟨18, true, (262553/1000000)⟩, ⟨14, true, (316867/1000000)⟩, ⟨389, true, (177539/1000000)⟩, ⟨358, true, (112739/1000000)⟩, ⟨38, true, (59831/500000)⟩, ⟨235, true, (77697/500000)⟩, ⟨234, true, (33381/250000)⟩, ⟨347, true, (90507/250000)⟩, ⟨34, true, (437889/1000000)⟩, ⟨126, true, (296249/1000000)⟩, ⟨578, false, (29261/62500)⟩, ⟨479, false, (278099/1000000)⟩, ⟨478, false, (225669/500000)⟩, ⟨237, false, (435469/1000000)⟩, ⟨37, false, (492147/1000000)⟩, ⟨137, true, (41417/200000)⟩, ⟨457, false, (296041/1000000)⟩, ⟨27, false, (328671/1000000)⟩, ⟨26, false, (83639/200000)⟩, ⟨158, false, (19788550699/25000000000)⟩, ⟨489, false, (141837114799/250000000000)⟩, ⟨149, false, (482041/1000000)⟩, ⟨458, false, (16404971671/50000000000)⟩, ⟨145, false, (482041/1000000)⟩, ⟨135, false, (105821/125000)⟩, ⟨345, false, (222293/500000)⟩, ⟨129, false, (129879285889/250000000000)⟩, ⟨248, false, (1797661999/3906250000)⟩, ⟨124, false, (26215843521/31250000000)⟩, ⟨239, false, (75727/125000)⟩, ⟨89, false, (211909/250000)⟩, ⟨59, false, (145342237739/250000000000)⟩, ⟨49, false, (157777196057/200000000000)⟩, ⟨48, false, (37883/62500)⟩, ⟨39, false, (12452739787/15625000000)⟩, ⟨29, false, (51467021851/100000000000)⟩, ⟨24, false, (302097127639/500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (517959/1000000)⟩, ⟨345, true, (19179/125000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (517959/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (277707/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 57, 61, 62, 63, 64, 67, 68, 69, 70, 71, 75, 77, 79, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [89, 102, 109, 43, 107, 50, 95], ⟨569, true, (140517/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [90, 103, 110, 44, 53, 52, 95], ⟨167, true, (28237/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,4, true⟩, [90, 102, 107, 44, 91, 22], ⟨247, false, (125891/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [91, 103, 108, 45, 113, 61, 52], ⟨357, true, (256901/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,8, false⟩, [92, 104, 109, 46, 61, 108, 59], ⟨378, true, (137781/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [93, 105, 110, 47, 33, 37], ⟨379, true, (147541/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [94, 106, 111, 48, 32, 27], ⟨479, true, (46121/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [95, 107, 112, 49, 42, 17, 97], ⟨678, true, (8083/62500)⟩⟩]
def state53 : List Endpoint := [⟨678, true, (8083/62500)⟩, ⟨479, true, (46121/250000)⟩, ⟨379, true, (147541/1000000)⟩, ⟨378, true, (137781/1000000)⟩, ⟨357, true, (256901/1000000)⟩, ⟨247, false, (125891/200000)⟩, ⟨167, true, (28237/250000)⟩, ⟨569, true, (140517/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 6,9, false⟩, [96, 108, 113, 50, 32, 49], ⟨679, true, (59961/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [97, 109, 114, 51, 32, 54], ⟨789, true, (42889/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,1, false⟩, [96, 11, 45, 119, 35, 25, 23], ⟨156, true, (365267/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [95, 103, 116, 119, 120, 14, 11], ⟨467, true, (12949/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [93, 14, 74, 114, 91, 86], ⟨169, false, (448691/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [33, 13, 54, 115, 117, 109, 68], ⟨368, true, (2053/20000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [93, 105, 114, 65, 115, 3, 13], ⟨567, true, (79821/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [94, 106, 115, 66, 53, 28, 63], ⟨578, true, (258211/1000000)⟩⟩]
def state54 : List Endpoint := [⟨578, true, (258211/1000000)⟩, ⟨567, true, (79821/500000)⟩, ⟨368, true, (2053/20000)⟩, ⟨169, false, (448691/1000000)⟩, ⟨467, true, (12949/125000)⟩, ⟨156, true, (365267/1000000)⟩, ⟨789, true, (42889/250000)⟩, ⟨679, true, (59961/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [33, 16, 63, 113, 49, 38, 116], ⟨267, true, (23829/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [93, 110, 111, 61, 71, 42], ⟨17, true, (60071/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [94, 111, 112, 62, 121, 37], ⟨127, true, (196499/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [95, 112, 113, 63, 97, 26], ⟨347, false, (94003/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [96, 113, 114, 64, 34, 33], ⟨178, true, (180797/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [95, 112, 14, 115, 82, 29, 49], ⟨37, true, (78489/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [96, 113, 15, 116, 49, 75, 45], ⟨78, true, (89621/250000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,2, false⟩, [88, 15, 24, 11, 54, 65, 35], ⟨26, true, (134209/500000)⟩⟩]
def state55 : List Endpoint := [⟨26, true, (134209/500000)⟩, ⟨78, true, (89621/250000)⟩, ⟨37, true, (78489/200000)⟩, ⟨178, true, (180797/1000000)⟩, ⟨347, false, (94003/200000)⟩, ⟨127, true, (196499/1000000)⟩, ⟨17, true, (60071/500000)⟩, ⟨267, true, (23829/125000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [89, 16, 25, 12, 85, 2, 81], ⟨36, true, (267127/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,3, false⟩, [98, 115, 25, 26, 84, 129, 57], ⟨236, true, (581/5000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,1, true⟩, [99, 116, 26, 27, 129, 72, 44], ⟨126, true, (308431/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [100, 117, 27, 28, 87, 22, 21], ⟨367, true, (176141/1000000)⟩⟩, ⟨.polynomial 0, [4, 137, 130], ⟨24, true, (227209/500000)⟩⟩, ⟨.polynomial 61, [4, 138, 126], ⟨34, true, (453127/1000000)⟩⟩, ⟨.polynomial 2, [8, 135, 24], ⟨39, true, (316493/500000)⟩⟩, ⟨.polynomial 137, [140, 66, 32], ⟨48, true, (429359/1000000)⟩⟩]
def state56 : List Endpoint := [⟨48, true, (429359/1000000)⟩, ⟨39, true, (316493/500000)⟩, ⟨34, true, (453127/1000000)⟩, ⟨24, true, (227209/500000)⟩, ⟨367, true, (176141/1000000)⟩, ⟨126, true, (308431/1000000)⟩, ⟨236, true, (581/5000)⟩, ⟨36, true, (267127/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨48, true, (429359/1000000)⟩, ⟨39, true, (316493/500000)⟩, ⟨34, true, (453127/1000000)⟩, ⟨24, true, (227209/500000)⟩, ⟨367, true, (176141/1000000)⟩, ⟨126, true, (308431/1000000)⟩, ⟨236, true, (581/5000)⟩, ⟨36, true, (267127/1000000)⟩, ⟨78, true, (89621/250000)⟩, ⟨37, true, (78489/200000)⟩, ⟨178, true, (180797/1000000)⟩, ⟨347, false, (94003/200000)⟩, ⟨127, true, (196499/1000000)⟩, ⟨17, true, (60071/500000)⟩, ⟨267, true, (23829/125000)⟩, ⟨578, true, (258211/1000000)⟩, ⟨567, true, (79821/500000)⟩, ⟨368, true, (2053/20000)⟩, ⟨169, false, (448691/1000000)⟩, ⟨467, true, (12949/125000)⟩, ⟨789, true, (42889/250000)⟩, ⟨679, true, (59961/500000)⟩, ⟨678, true, (8083/62500)⟩, ⟨479, true, (46121/250000)⟩, ⟨379, true, (147541/1000000)⟩, ⟨378, true, (137781/1000000)⟩, ⟨357, true, (256901/1000000)⟩, ⟨247, false, (125891/200000)⟩, ⟨167, true, (28237/250000)⟩, ⟨469, true, (157149/1000000)⟩, ⟨468, true, (46559/500000)⟩, ⟨146, true, (128499/1000000)⟩, ⟨456, true, (95069/1000000)⟩, ⟨369, false, (294883/1000000)⟩, ⟨136, false, (365417/1000000)⟩, ⟨68, false, (19589/50000)⟩, ⟨134, false, (125131/200000)⟩, ⟨13, true, (305859/1000000)⟩, ⟨123, true, (33381/250000)⟩, ⟨248, true, (87863/500000)⟩, ⟨28, true, (90151/500000)⟩, ⟨145, true, (74869/200000)⟩, ⟨138, false, (104233/250000)⟩, ⟨349, false, (9494/15625)⟩, ⟨34, false, (28387/40000)⟩, ⟨29, true, (429297/1000000)⟩, ⟨237, true, (18399/125000)⟩, ⟨168, true, (101163/500000)⟩, ⟨67, true, (209411/1000000)⟩, ⟨45, true, (169253/500000)⟩, ⟨47, true, (258751/1000000)⟩, ⟨257, true, (1059/5000)⟩, ⟨269, true, (123829/500000)⟩, ⟨289, true, (356307/1000000)⟩, ⟨369, true, (45039/250000)⟩, ⟨14, true, (316867/1000000)⟩, ⟨389, true, (177539/1000000)⟩, ⟨358, true, (112739/1000000)⟩, ⟨578, false, (29261/62500)⟩, ⟨479, false, (278099/1000000)⟩, ⟨478, false, (225669/500000)⟩, ⟨237, false, (435469/1000000)⟩, ⟨37, false, (492147/1000000)⟩, ⟨137, true, (41417/200000)⟩, ⟨457, false, (296041/1000000)⟩, ⟨27, false, (328671/1000000)⟩, ⟨26, false, (83639/200000)⟩, ⟨158, false, (19788550699/25000000000)⟩, ⟨149, false, (482041/1000000)⟩, ⟨458, false, (16404971671/50000000000)⟩, ⟨145, false, (482041/1000000)⟩, ⟨135, false, (105821/125000)⟩, ⟨129, false, (129879285889/250000000000)⟩, ⟨248, false, (1797661999/3906250000)⟩, ⟨239, false, (75727/125000)⟩, ⟨89, false, (211909/250000)⟩, ⟨59, false, (145342237739/250000000000)⟩, ⟨49, false, (157777196057/200000000000)⟩, ⟨48, false, (37883/62500)⟩, ⟨39, false, (12452739787/15625000000)⟩, ⟨29, false, (51467021851/100000000000)⟩, ⟨24, false, (302097127639/500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (517959/1000000)⟩, ⟨345, true, (19179/125000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (277707/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 47, 48, 49, 61, 62, 65, 66, 68, 69, 71, 72, 73, 77, 79, 86, 87, 88, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 136, 137, 138, 139, 140, 141, 142, 143] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 62, [50, 96, 23], ⟨49, true, (107247/200000)⟩⟩, ⟨.polynomial 63, [100, 14, 86], ⟨15, true, (153071/500000)⟩⟩, ⟨.polynomial 106, [50, 98, 23], ⟨69, true, (422333/1000000)⟩⟩, ⟨.polynomial 3, [11, 99, 23], ⟨89, true, (1947/3125)⟩⟩, ⟨.polynomial 118, [98, 97, 36], ⟨245, true, (281069/1000000)⟩⟩, ⟨.polynomial 138, [99, 10, 36], ⟨124, true, (52993/100000)⟩⟩, ⟨.polynomial 139, [100, 20, 25], ⟨247, true, (48403/125000)⟩⟩, ⟨.polynomial 107, [101, 59, 36], ⟨249, true, (497807/1000000)⟩⟩]
def state57 : List Endpoint := [⟨249, true, (497807/1000000)⟩, ⟨247, true, (48403/125000)⟩, ⟨124, true, (52993/100000)⟩, ⟨245, true, (281069/1000000)⟩, ⟨89, true, (1947/3125)⟩, ⟨69, true, (422333/1000000)⟩, ⟨15, true, (153071/500000)⟩, ⟨49, true, (107247/200000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 64, [59, 20, 93], ⟨125, true, (501299/1000000)⟩⟩, ⟨.polynomial 65, [98, 13, 28], ⟨347, true, (372733/1000000)⟩⟩, ⟨.polynomial 119, [99, 64, 39], ⟨349, true, (86061/200000)⟩⟩, ⟨.polynomial 140, [37, 74, 96], ⟨135, true, (278493/500000)⟩⟩, ⟨.polynomial 108, [75, 36, 95], ⟨139, true, (223813/500000)⟩⟩, ⟨.polynomial 66, [44, 43, 60], ⟨148, true, (423943/1000000)⟩⟩, ⟨.polynomial 120, [100, 37, 97], ⟨149, true, (92621/250000)⟩⟩, ⟨.polynomial 67, [34, 45, 37], ⟨478, true, (163019/500000)⟩⟩]
def state58 : List Endpoint := [⟨478, true, (163019/500000)⟩, ⟨149, true, (92621/250000)⟩, ⟨148, true, (423943/1000000)⟩, ⟨139, true, (223813/500000)⟩, ⟨135, true, (278493/500000)⟩, ⟨349, true, (86061/200000)⟩, ⟨347, true, (372733/1000000)⟩, ⟨125, true, (501299/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 68, [46, 45, 98], ⟨489, true, (343267/1000000)⟩⟩, ⟨.polynomial 69, [102, 33, 45], ⟨156, true, (36559/100000)⟩⟩, ⟨.polynomial 121, [103, 33, 28], ⟨158, true, (66501/125000)⟩⟩, ⟨.polynomial 70, [47, 102, 40], ⟨169, true, (32587/100000)⟩⟩, ⟨.polynomial 75, [122, 76, 21, 115, 94], ⟨38, true, (4977/40000)⟩⟩, ⟨.polynomial 141, [58, 77, 0, 8, 100], ⟨138, true, (138019/1000000)⟩⟩, ⟨.polynomial 11, [60, 110, 117, 112, 64], ⟨234, true, (72659/500000)⟩⟩, ⟨.polynomial 142, [61, 80, 118, 11, 65], ⟨235, true, (32069/200000)⟩⟩]
def state59 : List Endpoint := [⟨235, true, (32069/200000)⟩, ⟨234, true, (72659/500000)⟩, ⟨138, true, (138019/1000000)⟩, ⟨38, true, (4977/40000)⟩, ⟨169, true, (32587/100000)⟩, ⟨158, true, (66501/125000)⟩, ⟨156, true, (36559/100000)⟩, ⟨489, true, (343267/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 122, [62, 78, 30, 11, 58], ⟨239, true, (208171/1000000)⟩⟩, ⟨.polynomial 76, [116, 3, 113, 13, 61], ⟨358, true, (116639/1000000)⟩⟩, ⟨.polynomial 77, [4, 80, 13, 43, 60], ⟨389, true, (48447/250000)⟩⟩, ⟨.polynomial 123, [76, 121, 127, 22, 108], ⟨456, true, (95367/1000000)⟩⟩, ⟨.polynomial 78, [83, 122, 128, 22, 109], ⟨146, true, (65171/500000)⟩⟩, ⟨.polynomial 143, [129, 68, 29, 123, 110], ⟨468, true, (93137/1000000)⟩⟩, ⟨.polynomial 79, [130, 22, 29, 124, 111], ⟨469, true, (159163/1000000)⟩⟩, ⟨.polynomial 144, [33, 72, 86, 122, 67], ⟨45, true, (348823/1000000)⟩⟩]
def state60 : List Endpoint := [⟨45, true, (348823/1000000)⟩, ⟨469, true, (159163/1000000)⟩, ⟨468, true, (93137/1000000)⟩, ⟨146, true, (65171/500000)⟩, ⟨456, true, (95367/1000000)⟩, ⟨389, true, (48447/250000)⟩, ⟨358, true, (116639/1000000)⟩, ⟨239, true, (208171/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 145, [9, 16, 25, 120, 43], ⟨248, true, (88711/500000)⟩⟩, ⟨.polynomial 80, [70, 74, 31, 123, 104], ⟨14, true, (80639/250000)⟩⟩, ⟨.polynomial 81, [71, 20, 0, 12, 70], ⟨18, true, (55681/200000)⟩⟩, ⟨.polynomial 16, [1, 120, 33, 121, 105], ⟨17, true, (60647/500000)⟩⟩, ⟨.polynomial 17, [30, 121, 27, 122, 106], ⟨127, true, (99477/500000)⟩⟩, ⟨.polynomial 18, [127, 122, 25, 123, 107], ⟨137, true, (51847/250000)⟩⟩, ⟨.polynomial 124, [124, 19, 24, 123, 108], ⟨178, true, (184431/1000000)⟩⟩, ⟨.polynomial 125, [74, 72, 46, 121, 36], ⟨368, false, (26841/125000)⟩⟩]
def state61 : List Endpoint := [⟨368, false, (26841/125000)⟩, ⟨178, true, (184431/1000000)⟩, ⟨137, true, (51847/250000)⟩, ⟨127, true, (99477/500000)⟩, ⟨17, true, (60647/500000)⟩, ⟨18, true, (55681/200000)⟩, ⟨14, true, (80639/250000)⟩, ⟨248, true, (88711/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨368, false, (26841/125000)⟩, ⟨178, true, (184431/1000000)⟩, ⟨137, true, (51847/250000)⟩, ⟨127, true, (99477/500000)⟩, ⟨17, true, (60647/500000)⟩, ⟨18, true, (55681/200000)⟩, ⟨14, true, (80639/250000)⟩, ⟨248, true, (88711/500000)⟩, ⟨45, true, (348823/1000000)⟩, ⟨469, true, (159163/1000000)⟩, ⟨468, true, (93137/1000000)⟩, ⟨146, true, (65171/500000)⟩, ⟨456, true, (95367/1000000)⟩, ⟨389, true, (48447/250000)⟩, ⟨358, true, (116639/1000000)⟩, ⟨239, true, (208171/1000000)⟩, ⟨235, true, (32069/200000)⟩, ⟨234, true, (72659/500000)⟩, ⟨138, true, (138019/1000000)⟩, ⟨38, true, (4977/40000)⟩, ⟨169, true, (32587/100000)⟩, ⟨156, true, (36559/100000)⟩, ⟨489, true, (343267/1000000)⟩, ⟨478, true, (163019/500000)⟩, ⟨149, true, (92621/250000)⟩, ⟨139, true, (223813/500000)⟩, ⟨349, true, (86061/200000)⟩, ⟨347, true, (372733/1000000)⟩, ⟨249, true, (497807/1000000)⟩, ⟨124, true, (52993/100000)⟩, ⟨89, true, (1947/3125)⟩, ⟨69, true, (422333/1000000)⟩, ⟨15, true, (153071/500000)⟩, ⟨49, true, (107247/200000)⟩, ⟨39, true, (316493/500000)⟩, ⟨34, true, (453127/1000000)⟩, ⟨24, true, (227209/500000)⟩, ⟨367, true, (176141/1000000)⟩, ⟨126, true, (308431/1000000)⟩, ⟨236, true, (581/5000)⟩, ⟨37, true, (78489/200000)⟩, ⟨347, false, (94003/200000)⟩, ⟨578, true, (258211/1000000)⟩, ⟨368, true, (2053/20000)⟩, ⟨169, false, (448691/1000000)⟩, ⟨467, true, (12949/125000)⟩, ⟨678, true, (8083/62500)⟩, ⟨378, true, (137781/1000000)⟩, ⟨247, false, (125891/200000)⟩, ⟨167, true, (28237/250000)⟩, ⟨136, false, (365417/1000000)⟩, ⟨134, false, (125131/200000)⟩, ⟨13, true, (305859/1000000)⟩, ⟨28, true, (90151/500000)⟩, ⟨145, true, (74869/200000)⟩, ⟨349, false, (9494/15625)⟩, ⟨34, false, (28387/40000)⟩, ⟨29, true, (429297/1000000)⟩, ⟨237, true, (18399/125000)⟩, ⟨168, true, (101163/500000)⟩, ⟨289, true, (356307/1000000)⟩, ⟨369, true, (45039/250000)⟩, ⟨578, false, (29261/62500)⟩, ⟨479, false, (278099/1000000)⟩, ⟨478, false, (225669/500000)⟩, ⟨237, false, (435469/1000000)⟩, ⟨37, false, (492147/1000000)⟩, ⟨457, false, (296041/1000000)⟩, ⟨27, false, (328671/1000000)⟩, ⟨26, false, (83639/200000)⟩, ⟨158, false, (19788550699/25000000000)⟩, ⟨149, false, (482041/1000000)⟩, ⟨458, false, (16404971671/50000000000)⟩, ⟨145, false, (482041/1000000)⟩, ⟨135, false, (105821/125000)⟩, ⟨129, false, (129879285889/250000000000)⟩, ⟨248, false, (1797661999/3906250000)⟩, ⟨239, false, (75727/125000)⟩, ⟨89, false, (211909/250000)⟩, ⟨59, false, (145342237739/250000000000)⟩, ⟨49, false, (157777196057/200000000000)⟩, ⟨48, false, (37883/62500)⟩, ⟨39, false, (12452739787/15625000000)⟩, ⟨29, false, (51467021851/100000000000)⟩, ⟨24, false, (302097127639/500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (517959/1000000)⟩, ⟨345, true, (19179/125000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (277707/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 29, 30, 32, 34, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 49, 51, 55, 57, 58, 59, 62, 65, 67, 68, 74, 76, 77, 80, 81, 83, 84, 85, 86, 87, 93, 94, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 126, [39, 59, 38, 43, 50], ⟨268, true, (7549/50000)⟩⟩, ⟨.polynomial 109, [40, 21, 39, 62, 51], ⟨269, true, (51137/200000)⟩⟩, ⟨.polynomial 82, [42, 97, 101, 60, 70], ⟨379, true, (76347/500000)⟩⟩, ⟨.polynomial 21, [60, 93, 104, 31, 83], ⟨259, true, (28333/125000)⟩⟩, ⟨.polynomial 85, [37, 99, 103, 32, 87], ⟨479, true, (186849/1000000)⟩⟩, ⟨.polynomial 110, [36, 100, 104, 3, 88], ⟨679, true, (30629/250000)⟩⟩, ⟨.polynomial 111, [105, 66, 36, 101, 89], ⟨789, true, (88483/500000)⟩⟩, ⟨.polynomial 22, [41, 97, 108, 33, 87], ⟨359, true, (56701/250000)⟩⟩]
def state62 : List Endpoint := [⟨359, true, (56701/250000)⟩, ⟨789, true, (88483/500000)⟩, ⟨679, true, (30629/250000)⟩, ⟨479, true, (186849/1000000)⟩, ⟨259, true, (28333/125000)⟩, ⟨379, true, (76347/500000)⟩, ⟨269, true, (51137/200000)⟩, ⟨268, true, (7549/50000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 23, [109, 30, 38, 98, 88], ⟨589, true, (194849/1000000)⟩⟩, ⟨.polynomial 86, [52, 42, 94, 44, 22, 112, 90], ⟨369, true, (190071/1000000)⟩⟩, ⟨.polynomial 113, [30, 27, 0, 39, 35, 107, 60], ⟨249, true, (103831/200000)⟩⟩, ⟨.polynomial 114, [104, 64, 17, 109, 63, 18, 67], ⟨128, true, (250329/1000000)⟩⟩, ⟨.polynomial 89, [32, 110, 2, 0, 37, 11, 62], ⟨289, true, (398089/1000000)⟩⟩, ⟨.polynomial 26, [67, 108, 101, 2, 102, 9, 88], ⟨457, true, (200523/1000000)⟩⟩, ⟨.polynomial 127, [50, 51, 111, 54, 117, 72, 55], ⟨26, true, (277071/1000000)⟩⟩, ⟨.polynomial 27, [110, 21, 114, 44, 72, 104, 86], ⟨27, true, (247293/1000000)⟩⟩]
def state63 : List Endpoint := [⟨27, true, (247293/1000000)⟩, ⟨26, true, (277071/1000000)⟩, ⟨457, true, (200523/1000000)⟩, ⟨289, true, (398089/1000000)⟩, ⟨128, true, (250329/1000000)⟩, ⟨249, true, (103831/200000)⟩, ⟨369, true, (190071/1000000)⟩, ⟨589, true, (194849/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 92, [55, 40, 6, 45, 31, 27, 67], ⟨269, true, (136583/500000)⟩⟩, ⟨.polynomial 32, [121, 106, 49, 44, 69, 3, 91], ⟨47, true, (268253/1000000)⟩⟩, ⟨.polynomial 146, [54, 105, 7, 120, 75, 4, 98], ⟨257, true, (223893/1000000)⟩⟩, ⟨.polynomial 147, [54, 106, 45, 121, 53, 5, 99], ⟨357, true, (265041/1000000)⟩⟩, ⟨.polynomial 148, [37, 79, 111, 58, 118, 31, 70], ⟨248, true, (192129/1000000)⟩⟩, ⟨.polynomial 94, [37, 80, 35, 59, 119, 42, 71], ⟨258, true, (140137/500000)⟩⟩, ⟨.polynomial 96, [57, 71, 28, 59, 74, 67, 73], ⟨67, true, (223253/1000000)⟩⟩, ⟨.polynomial 97, [58, 69, 5, 66, 63, 33, 64], ⟨68, true, (32629/125000)⟩⟩]
def state64 : List Endpoint := [⟨68, true, (32629/125000)⟩, ⟨67, true, (223253/1000000)⟩, ⟨258, true, (140137/500000)⟩, ⟨248, true, (192129/1000000)⟩, ⟨357, true, (265041/1000000)⟩, ⟨257, true, (223893/1000000)⟩, ⟨47, true, (268253/1000000)⟩, ⟨269, true, (136583/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨68, true, (32629/125000)⟩, ⟨67, true, (223253/1000000)⟩, ⟨258, true, (140137/500000)⟩, ⟨248, true, (192129/1000000)⟩, ⟨357, true, (265041/1000000)⟩, ⟨257, true, (223893/1000000)⟩, ⟨47, true, (268253/1000000)⟩, ⟨269, true, (136583/500000)⟩, ⟨27, true, (247293/1000000)⟩, ⟨26, true, (277071/1000000)⟩, ⟨457, true, (200523/1000000)⟩, ⟨289, true, (398089/1000000)⟩, ⟨128, true, (250329/1000000)⟩, ⟨369, true, (190071/1000000)⟩, ⟨589, true, (194849/1000000)⟩, ⟨359, true, (56701/250000)⟩, ⟨789, true, (88483/500000)⟩, ⟨679, true, (30629/250000)⟩, ⟨479, true, (186849/1000000)⟩, ⟨379, true, (76347/500000)⟩, ⟨368, false, (26841/125000)⟩, ⟨178, true, (184431/1000000)⟩, ⟨137, true, (51847/250000)⟩, ⟨127, true, (99477/500000)⟩, ⟨17, true, (60647/500000)⟩, ⟨18, true, (55681/200000)⟩, ⟨14, true, (80639/250000)⟩, ⟨45, true, (348823/1000000)⟩, ⟨469, true, (159163/1000000)⟩, ⟨468, true, (93137/1000000)⟩, ⟨146, true, (65171/500000)⟩, ⟨456, true, (95367/1000000)⟩, ⟨389, true, (48447/250000)⟩, ⟨234, true, (72659/500000)⟩, ⟨138, true, (138019/1000000)⟩, ⟨38, true, (4977/40000)⟩, ⟨478, true, (163019/500000)⟩, ⟨149, true, (92621/250000)⟩, ⟨139, true, (223813/500000)⟩, ⟨347, true, (372733/1000000)⟩, ⟨39, true, (316493/500000)⟩, ⟨34, true, (453127/1000000)⟩, ⟨126, true, (308431/1000000)⟩, ⟨37, true, (78489/200000)⟩, ⟨347, false, (94003/200000)⟩, ⟨578, true, (258211/1000000)⟩, ⟨368, true, (2053/20000)⟩, ⟨169, false, (448691/1000000)⟩, ⟨378, true, (137781/1000000)⟩, ⟨247, false, (125891/200000)⟩, ⟨136, false, (365417/1000000)⟩, ⟨134, false, (125131/200000)⟩, ⟨13, true, (305859/1000000)⟩, ⟨349, false, (9494/15625)⟩, ⟨578, false, (29261/62500)⟩, ⟨479, false, (278099/1000000)⟩, ⟨478, false, (225669/500000)⟩, ⟨237, false, (435469/1000000)⟩, ⟨37, false, (492147/1000000)⟩, ⟨457, false, (296041/1000000)⟩, ⟨27, false, (328671/1000000)⟩, ⟨26, false, (83639/200000)⟩, ⟨158, false, (19788550699/25000000000)⟩, ⟨149, false, (482041/1000000)⟩, ⟨458, false, (16404971671/50000000000)⟩, ⟨145, false, (482041/1000000)⟩, ⟨135, false, (105821/125000)⟩, ⟨129, false, (129879285889/250000000000)⟩, ⟨248, false, (1797661999/3906250000)⟩, ⟨239, false, (75727/125000)⟩, ⟨89, false, (211909/250000)⟩, ⟨59, false, (145342237739/250000000000)⟩, ⟨49, false, (157777196057/200000000000)⟩, ⟨48, false, (37883/62500)⟩, ⟨39, false, (12452739787/15625000000)⟩, ⟨29, false, (51467021851/100000000000)⟩, ⟨24, false, (302097127639/500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (517959/1000000)⟩, ⟨345, true, (19179/125000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 41, 42, 43, 47, 48, 49, 51, 58, 59, 62, 64, 65, 66, 67, 68, 71, 72, 74, 75, 76, 79, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 35, [85, 77, 37, 46, 38, 29, 53], ⟨168, true, (210479/1000000)⟩⟩, ⟨.polynomial 129, [42, 22, 27, 49, 53, 37, 52], ⟨78, true, (363993/1000000)⟩⟩, ⟨.polynomial 130, [98, 62, 45], ⟨237, true, (78387/500000)⟩⟩, ⟨.polynomial 131, [99, 78, 43], ⟨239, true, (42263/200000)⟩⟩, ⟨.polynomial 41, [13, 99, 93], ⟨24, true, (463071/1000000)⟩⟩, ⟨.polynomial 149, [0, 65, 11], ⟨247, true, (402653/1000000)⟩⟩, ⟨.polynomial 42, [14, 97, 93], ⟨29, true, (433293/1000000)⟩⟩, ⟨.polynomial 132, [65, 13, 51], ⟨34, false, (693909/1000000)⟩⟩]
def state65 : List Endpoint := [⟨34, false, (693909/1000000)⟩, ⟨29, true, (433293/1000000)⟩, ⟨247, true, (402653/1000000)⟩, ⟨24, true, (463071/1000000)⟩, ⟨239, true, (42263/200000)⟩, ⟨237, true, (78387/500000)⟩, ⟨78, true, (363993/1000000)⟩, ⟨168, true, (210479/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 43, [51, 99, 27], ⟨39, true, (638139/1000000)⟩⟩, ⟨.polynomial 44, [104, 9, 38], ⟨48, true, (447169/1000000)⟩⟩, ⟨.polynomial 45, [16, 101, 28], ⟨49, true, (274051/500000)⟩⟩, ⟨.polynomial 46, [105, 35, 91], ⟨15, true, (153647/500000)⟩⟩, ⟨.polynomial 101, [13, 103, 29], ⟨69, true, (438769/1000000)⟩⟩, ⟨.polynomial 47, [11, 104, 29], ⟨89, true, (633959/1000000)⟩⟩, ⟨.polynomial 133, [103, 102, 45], ⟨245, true, (281367/1000000)⟩⟩, ⟨.polynomial 150, [104, 57, 45], ⟨124, true, (531773/1000000)⟩⟩]
def state66 : List Endpoint := [⟨124, true, (531773/1000000)⟩, ⟨245, true, (281367/1000000)⟩, ⟨89, true, (633959/1000000)⟩, ⟨69, true, (438769/1000000)⟩, ⟨15, true, (153647/500000)⟩, ⟨49, true, (274051/500000)⟩, ⟨48, true, (447169/1000000)⟩, ⟨39, true, (638139/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 102, [105, 23, 44], ⟨249, true, (525329/1000000)⟩⟩, ⟨.polynomial 103, [66, 104, 72], ⟨249, false, (407277/500000)⟩⟩, ⟨.polynomial 48, [23, 41, 98], ⟨125, true, (515847/1000000)⟩⟩, ⟨.polynomial 49, [42, 106, 97], ⟨129, true, (192477/500000)⟩⟩, ⟨.polynomial 151, [104, 33, 48], ⟨349, true, (221117/500000)⟩⟩, ⟨.polynomial 104, [65, 40, 76], ⟨349, false, (29771/50000)⟩⟩, ⟨.polynomial 152, [26, 44, 102], ⟨135, true, (565429/1000000)⟩⟩, ⟨.polynomial 135, [73, 43, 22], ⟨138, false, (184833/500000)⟩⟩]
def state67 : List Endpoint := [⟨138, false, (184833/500000)⟩, ⟨135, true, (565429/1000000)⟩, ⟨349, false, (29771/50000)⟩, ⟨349, true, (221117/500000)⟩, ⟨129, true, (192477/500000)⟩, ⟨125, true, (515847/1000000)⟩, ⟨249, false, (407277/500000)⟩, ⟨249, true, (525329/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 153, [74, 37, 71], ⟨139, false, (624037/1000000)⟩⟩, ⟨.polynomial 51, [35, 106, 105], ⟨145, true, (386523/1000000)⟩⟩, ⟨.polynomial 154, [82, 81, 42], ⟨489, false, (552471/1000000)⟩⟩, ⟨.polynomial 117, [107, 72, 48], ⟨158, true, (267821/500000)⟩⟩, ⟨.polynomial 52, [23, 101], ⟨28, true, (188701/1000000)⟩⟩, ⟨.polynomial 136, [29, 90], ⟨268, true, (38581/250000)⟩⟩, ⟨.polynomial 57, [63], ⟨123, true, (72659/500000)⟩⟩, ⟨.polynomial 58, [19], ⟨13, true, (153647/500000)⟩⟩]
def state68 : List Endpoint := [⟨13, true, (153647/500000)⟩, ⟨123, true, (72659/500000)⟩, ⟨268, true, (38581/250000)⟩, ⟨28, true, (188701/1000000)⟩, ⟨158, true, (267821/500000)⟩, ⟨489, false, (552471/1000000)⟩, ⟨145, true, (386523/1000000)⟩, ⟨139, false, (624037/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 59, [6], ⟨134, false, (613477/1000000)⟩⟩, ⟨.polynomial 155, [10], ⟨345, false, (434571/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,8, true⟩, [110, 123, 129, 43, 5, 107], ⟨68, false, (48811/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [111, 124, 130, 44, 28, 17], ⟨269, false, (497101/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [112, 125, 131, 45, 4, 5, 3], ⟨136, false, (44369/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,7, false⟩, [113, 126, 132, 46, 80, 34, 81], ⟨367, false, (15049/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,9, false⟩, [114, 127, 133, 47, 29, 34, 16], ⟨369, false, (28137/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [115, 128, 134, 48, 66, 24], ⟨456, true, (97001/1000000)⟩⟩]
def state69 : List Endpoint := [⟨456, true, (97001/1000000)⟩, ⟨369, false, (28137/100000)⟩, ⟨367, false, (15049/62500)⟩, ⟨136, false, (44369/125000)⟩, ⟨269, false, (497101/1000000)⟩, ⟨68, false, (48811/125000)⟩, ⟨345, false, (434571/1000000)⟩, ⟨134, false, (613477/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨456, true, (97001/1000000)⟩, ⟨369, false, (28137/100000)⟩, ⟨367, false, (15049/62500)⟩, ⟨136, false, (44369/125000)⟩, ⟨269, false, (497101/1000000)⟩, ⟨68, false, (48811/125000)⟩, ⟨345, false, (434571/1000000)⟩, ⟨134, false, (613477/1000000)⟩, ⟨13, true, (153647/500000)⟩, ⟨123, true, (72659/500000)⟩, ⟨268, true, (38581/250000)⟩, ⟨28, true, (188701/1000000)⟩, ⟨158, true, (267821/500000)⟩, ⟨489, false, (552471/1000000)⟩, ⟨145, true, (386523/1000000)⟩, ⟨139, false, (624037/1000000)⟩, ⟨138, false, (184833/500000)⟩, ⟨135, true, (565429/1000000)⟩, ⟨349, false, (29771/50000)⟩, ⟨349, true, (221117/500000)⟩, ⟨129, true, (192477/500000)⟩, ⟨125, true, (515847/1000000)⟩, ⟨249, false, (407277/500000)⟩, ⟨249, true, (525329/1000000)⟩, ⟨124, true, (531773/1000000)⟩, ⟨89, true, (633959/1000000)⟩, ⟨69, true, (438769/1000000)⟩, ⟨15, true, (153647/500000)⟩, ⟨49, true, (274051/500000)⟩, ⟨48, true, (447169/1000000)⟩, ⟨39, true, (638139/1000000)⟩, ⟨34, false, (693909/1000000)⟩, ⟨29, true, (433293/1000000)⟩, ⟨247, true, (402653/1000000)⟩, ⟨24, true, (463071/1000000)⟩, ⟨239, true, (42263/200000)⟩, ⟨237, true, (78387/500000)⟩, ⟨168, true, (210479/1000000)⟩, ⟨68, true, (32629/125000)⟩, ⟨67, true, (223253/1000000)⟩, ⟨258, true, (140137/500000)⟩, ⟨248, true, (192129/1000000)⟩, ⟨357, true, (265041/1000000)⟩, ⟨257, true, (223893/1000000)⟩, ⟨47, true, (268253/1000000)⟩, ⟨269, true, (136583/500000)⟩, ⟨27, true, (247293/1000000)⟩, ⟨26, true, (277071/1000000)⟩, ⟨457, true, (200523/1000000)⟩, ⟨289, true, (398089/1000000)⟩, ⟨128, true, (250329/1000000)⟩, ⟨369, true, (190071/1000000)⟩, ⟨589, true, (194849/1000000)⟩, ⟨359, true, (56701/250000)⟩, ⟨127, true, (99477/500000)⟩, ⟨17, true, (60647/500000)⟩, ⟨18, true, (55681/200000)⟩, ⟨14, true, (80639/250000)⟩, ⟨389, true, (48447/250000)⟩, ⟨234, true, (72659/500000)⟩, ⟨138, true, (138019/1000000)⟩, ⟨38, true, (4977/40000)⟩, ⟨347, true, (372733/1000000)⟩, ⟨34, true, (453127/1000000)⟩, ⟨578, false, (29261/62500)⟩, ⟨479, false, (278099/1000000)⟩, ⟨478, false, (225669/500000)⟩, ⟨237, false, (435469/1000000)⟩, ⟨457, false, (296041/1000000)⟩, ⟨27, false, (328671/1000000)⟩, ⟨158, false, (19788550699/25000000000)⟩, ⟨149, false, (482041/1000000)⟩, ⟨458, false, (16404971671/50000000000)⟩, ⟨145, false, (482041/1000000)⟩, ⟨135, false, (105821/125000)⟩, ⟨129, false, (129879285889/250000000000)⟩, ⟨248, false, (1797661999/3906250000)⟩, ⟨239, false, (75727/125000)⟩, ⟨89, false, (211909/250000)⟩, ⟨59, false, (145342237739/250000000000)⟩, ⟨49, false, (157777196057/200000000000)⟩, ⟨48, false, (37883/62500)⟩, ⟨39, false, (12452739787/15625000000)⟩, ⟨29, false, (51467021851/100000000000)⟩, ⟨24, false, (302097127639/500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (517959/1000000)⟩, ⟨345, true, (19179/125000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 63, 64, 65, 66, 72, 73, 74, 75, 79, 81, 94, 95, 96, 97, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 134, 135, 136] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [84, 96, 102, 47, 57, 24], ⟨146, true, (131501/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,8, true⟩, [85, 97, 103, 48, 30, 42], ⟨468, true, (98403/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [86, 98, 104, 49, 30, 25], ⟨469, true, (82613/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [87, 99, 105, 50, 58, 57, 92], ⟨167, true, (113663/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,4, true⟩, [87, 99, 102, 50, 88, 26], ⟨247, false, (314677/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,8, false⟩, [88, 100, 103, 51, 66, 102, 63], ⟨378, true, (29421/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [89, 101, 104, 52, 36, 41], ⟨379, true, (76747/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [90, 102, 105, 53, 35, 30], ⟨479, true, (193967/1000000)⟩⟩]
def state70 : List Endpoint := [⟨479, true, (193967/1000000)⟩, ⟨379, true, (76747/500000)⟩, ⟨378, true, (29421/200000)⟩, ⟨247, false, (314677/500000)⟩, ⟨167, true, (113663/1000000)⟩, ⟨469, true, (82613/500000)⟩, ⟨468, true, (98403/1000000)⟩, ⟨146, true, (131501/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [91, 103, 106, 54, 46, 18, 93], ⟨678, true, (33611/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,9, false⟩, [92, 104, 107, 55, 35, 54], ⟨679, true, (25729/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [93, 105, 108, 56, 35, 59], ⟨789, true, (186489/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [90, 98, 109, 112, 113, 11, 8], ⟨467, true, (105193/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [34, 9, 57, 108, 109, 103, 70], ⟨368, true, (104507/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [88, 99, 108, 67, 53, 25, 65], ⟨578, true, (271147/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [32, 11, 65, 106, 50, 47, 109], ⟨267, true, (26193/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [88, 103, 104, 63, 72, 42], ⟨17, true, (30379/250000)⟩⟩]
def state71 : List Endpoint := [⟨17, true, (30379/250000)⟩, ⟨267, true, (26193/125000)⟩, ⟨578, true, (271147/1000000)⟩, ⟨368, true, (104507/1000000)⟩, ⟨467, true, (105193/1000000)⟩, ⟨789, true, (186489/1000000)⟩, ⟨679, true, (25729/200000)⟩, ⟨678, true, (33611/250000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [89, 104, 105, 64, 40, 37], ⟨127, true, (50529/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [90, 105, 106, 65, 23, 24], ⟨347, false, (460603/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [91, 106, 107, 66, 111, 35], ⟨137, true, (209017/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [92, 107, 108, 67, 38, 72, 34], ⟨379, false, (25417/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [91, 106, 12, 109, 83, 28, 50], ⟨37, true, (399259/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [92, 107, 13, 110, 50, 77, 46], ⟨78, true, (379561/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [93, 108, 14, 111, 81, 31, 57], ⟨237, true, (3161/20000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,2, false⟩, [89, 14, 21, 11, 57, 69, 34], ⟨26, true, (70801/250000)⟩⟩]
def state72 : List Endpoint := [⟨26, true, (70801/250000)⟩, ⟨237, true, (3161/20000)⟩, ⟨78, true, (379561/1000000)⟩, ⟨37, true, (399259/1000000)⟩, ⟨379, false, (25417/100000)⟩, ⟨137, true, (209017/1000000)⟩, ⟨347, false, (460603/1000000)⟩, ⟨127, true, (50529/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [90, 15, 22, 12, 87, 3, 85], ⟨36, true, (282259/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [91, 16, 23, 13, 118, 6, 85], ⟨136, true, (133337/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,3, false⟩, [39, 111, 23, 24, 85, 123, 61], ⟨236, true, (384/3125)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,1, true⟩, [40, 112, 24, 25, 51, 77, 47], ⟨126, true, (80421/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [41, 113, 25, 26, 90, 22, 21], ⟨367, true, (186223/1000000)⟩⟩, ⟨.polynomial 0, [5, 131, 125], ⟨24, true, (117301/250000)⟩⟩, ⟨.polynomial 61, [5, 132, 122], ⟨34, true, (468259/1000000)⟩⟩, ⟨.polynomial 2, [10, 129, 24], ⟨39, true, (645753/1000000)⟩⟩]
def state73 : List Endpoint := [⟨39, true, (645753/1000000)⟩, ⟨34, true, (468259/1000000)⟩, ⟨24, true, (117301/250000)⟩, ⟨367, true, (186223/1000000)⟩, ⟨126, true, (80421/250000)⟩, ⟨236, true, (384/3125)⟩, ⟨136, true, (133337/500000)⟩, ⟨36, true, (282259/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨39, true, (645753/1000000)⟩, ⟨34, true, (468259/1000000)⟩, ⟨24, true, (117301/250000)⟩, ⟨367, true, (186223/1000000)⟩, ⟨126, true, (80421/250000)⟩, ⟨236, true, (384/3125)⟩, ⟨136, true, (133337/500000)⟩, ⟨36, true, (282259/1000000)⟩, ⟨26, true, (70801/250000)⟩, ⟨237, true, (3161/20000)⟩, ⟨78, true, (379561/1000000)⟩, ⟨37, true, (399259/1000000)⟩, ⟨379, false, (25417/100000)⟩, ⟨137, true, (209017/1000000)⟩, ⟨347, false, (460603/1000000)⟩, ⟨127, true, (50529/250000)⟩, ⟨17, true, (30379/250000)⟩, ⟨267, true, (26193/125000)⟩, ⟨578, true, (271147/1000000)⟩, ⟨368, true, (104507/1000000)⟩, ⟨467, true, (105193/1000000)⟩, ⟨789, true, (186489/1000000)⟩, ⟨679, true, (25729/200000)⟩, ⟨678, true, (33611/250000)⟩, ⟨479, true, (193967/1000000)⟩, ⟨379, true, (76747/500000)⟩, ⟨378, true, (29421/200000)⟩, ⟨247, false, (314677/500000)⟩, ⟨167, true, (113663/1000000)⟩, ⟨469, true, (82613/500000)⟩, ⟨468, true, (98403/1000000)⟩, ⟨146, true, (131501/1000000)⟩, ⟨369, false, (28137/100000)⟩, ⟨367, false, (15049/62500)⟩, ⟨136, false, (44369/125000)⟩, ⟨269, false, (497101/1000000)⟩, ⟨68, false, (48811/125000)⟩, ⟨134, false, (613477/1000000)⟩, ⟨13, true, (153647/500000)⟩, ⟨123, true, (72659/500000)⟩, ⟨28, true, (188701/1000000)⟩, ⟨145, true, (386523/1000000)⟩, ⟨138, false, (184833/500000)⟩, ⟨349, false, (29771/50000)⟩, ⟨34, false, (693909/1000000)⟩, ⟨29, true, (433293/1000000)⟩, ⟨168, true, (210479/1000000)⟩, ⟨68, true, (32629/125000)⟩, ⟨67, true, (223253/1000000)⟩, ⟨357, true, (265041/1000000)⟩, ⟨257, true, (223893/1000000)⟩, ⟨47, true, (268253/1000000)⟩, ⟨269, true, (136583/500000)⟩, ⟨289, true, (398089/1000000)⟩, ⟨369, true, (190071/1000000)⟩, ⟨14, true, (80639/250000)⟩, ⟨389, true, (48447/250000)⟩, ⟨578, false, (29261/62500)⟩, ⟨479, false, (278099/1000000)⟩, ⟨478, false, (225669/500000)⟩, ⟨237, false, (435469/1000000)⟩, ⟨457, false, (296041/1000000)⟩, ⟨27, false, (328671/1000000)⟩, ⟨158, false, (19788550699/25000000000)⟩, ⟨149, false, (482041/1000000)⟩, ⟨458, false, (16404971671/50000000000)⟩, ⟨145, false, (482041/1000000)⟩, ⟨135, false, (105821/125000)⟩, ⟨129, false, (129879285889/250000000000)⟩, ⟨248, false, (1797661999/3906250000)⟩, ⟨239, false, (75727/125000)⟩, ⟨89, false, (211909/250000)⟩, ⟨49, false, (157777196057/200000000000)⟩, ⟨48, false, (37883/62500)⟩, ⟨39, false, (12452739787/15625000000)⟩, ⟨29, false, (51467021851/100000000000)⟩, ⟨24, false, (302097127639/500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (517959/1000000)⟩, ⟨345, true, (19179/125000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 39, 40, 41, 43, 46, 48, 50, 63, 64, 69, 70, 71, 74, 75, 76, 77, 81, 83, 89, 90, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 137, [93, 47, 30], ⟨48, true, (90487/200000)⟩⟩, ⟨.polynomial 62, [52, 90, 25], ⟨49, true, (27761/50000)⟩⟩, ⟨.polynomial 63, [94, 18, 81], ⟨15, true, (76879/250000)⟩⟩, ⟨.polynomial 106, [51, 92, 25], ⟨69, true, (222449/500000)⟩⟩, ⟨.polynomial 3, [14, 93, 25], ⟨89, true, (13181/20000)⟩⟩, ⟨.polynomial 138, [92, 9, 36], ⟨124, true, (109237/200000)⟩⟩, ⟨.polynomial 139, [93, 23, 26], ⟨247, true, (407737/1000000)⟩⟩, ⟨.polynomial 107, [94, 59, 36], ⟨249, true, (8303/15625)⟩⟩]
def state74 : List Endpoint := [⟨249, true, (8303/15625)⟩, ⟨247, true, (407737/1000000)⟩, ⟨124, true, (109237/200000)⟩, ⟨89, true, (13181/20000)⟩, ⟨69, true, (222449/500000)⟩, ⟨15, true, (76879/250000)⟩, ⟨49, true, (27761/50000)⟩, ⟨48, true, (90487/200000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 64, [58, 23, 87], ⟨125, true, (519009/1000000)⟩⟩, ⟨.polynomial 119, [92, 63, 38], ⟨349, true, (448297/1000000)⟩⟩, ⟨.polynomial 140, [59, 23, 89], ⟨135, true, (283529/500000)⟩⟩, ⟨.polynomial 108, [24, 36, 89], ⟨139, true, (455511/1000000)⟩⟩, ⟨.polynomial 66, [43, 42, 58], ⟨148, true, (440383/1000000)⟩⟩, ⟨.polynomial 120, [93, 37, 91], ⟨149, true, (379967/1000000)⟩⟩, ⟨.polynomial 67, [34, 44, 37], ⟨478, true, (8451/25000)⟩⟩, ⟨.polynomial 68, [45, 44, 92], ⟨489, true, (356629/1000000)⟩⟩]
def state75 : List Endpoint := [⟨489, true, (356629/1000000)⟩, ⟨478, true, (8451/25000)⟩, ⟨149, true, (379967/1000000)⟩, ⟨148, true, (440383/1000000)⟩, ⟨139, true, (455511/1000000)⟩, ⟨135, true, (283529/500000)⟩, ⟨349, true, (448297/1000000)⟩, ⟨125, true, (519009/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 70, [44, 94, 38], ⟨169, true, (83827/250000)⟩⟩, ⟨.polynomial 75, [111, 73, 17, 105, 87], ⟨38, true, (128879/1000000)⟩⟩, ⟨.polynomial 141, [56, 74, 0, 6, 92], ⟨138, true, (7419/50000)⟩⟩, ⟨.polynomial 11, [58, 101, 107, 103, 61], ⟨234, true, (83433/500000)⟩⟩, ⟨.polynomial 122, [59, 74, 25, 8, 54], ⟨239, true, (235507/1000000)⟩⟩, ⟨.polynomial 77, [2, 75, 9, 40, 55], ⟨389, true, (213569/1000000)⟩⟩, ⟨.polynomial 156, [23, 109, 115, 2, 98], ⟨346, true, (611/6250)⟩⟩, ⟨.polynomial 78, [78, 110, 116, 17, 99], ⟨146, true, (3343/25000)⟩⟩]
def state76 : List Endpoint := [⟨146, true, (3343/25000)⟩, ⟨346, true, (611/6250)⟩, ⟨389, true, (213569/1000000)⟩, ⟨239, true, (235507/1000000)⟩, ⟨234, true, (83433/500000)⟩, ⟨138, true, (7419/50000)⟩, ⟨38, true, (128879/1000000)⟩, ⟨169, true, (83827/250000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 79, [117, 16, 22, 111, 100], ⟨469, true, (33451/200000)⟩⟩, ⟨.polynomial 145, [5, 10, 18, 107, 39], ⟨248, true, (20479/100000)⟩⟩, ⟨.polynomial 80, [64, 67, 23, 110, 93], ⟨14, true, (328451/1000000)⟩⟩, ⟨.polynomial 81, [65, 14, 0, 8, 64], ⟨18, true, (300031/1000000)⟩⟩, ⟨.polynomial 16, [1, 107, 25, 108, 94], ⟨17, true, (15337/125000)⟩⟩, ⟨.polynomial 17, [23, 108, 20, 109, 95], ⟨127, true, (205507/1000000)⟩⟩, ⟨.polynomial 18, [114, 109, 19, 110, 96], ⟨137, true, (209331/1000000)⟩⟩, ⟨.polynomial 157, [67, 66, 39, 108, 27], ⟨268, false, (377107/1000000)⟩⟩]
def state77 : List Endpoint := [⟨268, false, (377107/1000000)⟩, ⟨137, true, (209331/1000000)⟩, ⟨127, true, (205507/1000000)⟩, ⟨17, true, (15337/125000)⟩, ⟨18, true, (300031/1000000)⟩, ⟨14, true, (328451/1000000)⟩, ⟨248, true, (20479/100000)⟩, ⟨469, true, (33451/200000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 125, [68, 64, 39, 109, 28], ⟨368, false, (187957/1000000)⟩⟩, ⟨.polynomial 126, [38, 79, 37, 52, 67], ⟨268, true, (167577/1000000)⟩⟩, ⟨.polynomial 109, [39, 17, 38, 88, 68], ⟨269, true, (18021/62500)⟩⟩, ⟨.polynomial 158, [12, 58, 54, 55, 68], ⟨468, true, (100241/1000000)⟩⟩, ⟨.polynomial 159, [42, 113, 55, 19, 68], ⟨168, true, (212683/1000000)⟩⟩, ⟨.polynomial 84, [117, 55, 22, 116, 98], ⟨178, true, (191373/1000000)⟩⟩, ⟨.polynomial 160, [78, 120, 37, 126, 107], ⟨38, true, (32391/250000)⟩⟩, ⟨.polynomial 161, [0, 2, 11, 58, 75], ⟨138, true, (75433/500000)⟩⟩]
def state78 : List Endpoint := [⟨138, true, (75433/500000)⟩, ⟨38, true, (32391/250000)⟩, ⟨178, true, (191373/1000000)⟩, ⟨168, true, (212683/1000000)⟩, ⟨468, true, (100241/1000000)⟩, ⟨269, true, (18021/62500)⟩, ⟨268, true, (167577/1000000)⟩, ⟨368, false, (187957/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨138, true, (75433/500000)⟩, ⟨38, true, (32391/250000)⟩, ⟨178, true, (191373/1000000)⟩, ⟨468, true, (100241/1000000)⟩, ⟨269, true, (18021/62500)⟩, ⟨268, true, (167577/1000000)⟩, ⟨368, false, (187957/1000000)⟩, ⟨268, false, (377107/1000000)⟩, ⟨137, true, (209331/1000000)⟩, ⟨127, true, (205507/1000000)⟩, ⟨17, true, (15337/125000)⟩, ⟨18, true, (300031/1000000)⟩, ⟨14, true, (328451/1000000)⟩, ⟨248, true, (20479/100000)⟩, ⟨469, true, (33451/200000)⟩, ⟨146, true, (3343/25000)⟩, ⟨346, true, (611/6250)⟩, ⟨389, true, (213569/1000000)⟩, ⟨239, true, (235507/1000000)⟩, ⟨234, true, (83433/500000)⟩, ⟨169, true, (83827/250000)⟩, ⟨489, true, (356629/1000000)⟩, ⟨478, true, (8451/25000)⟩, ⟨149, true, (379967/1000000)⟩, ⟨148, true, (440383/1000000)⟩, ⟨139, true, (455511/1000000)⟩, ⟨135, true, (283529/500000)⟩, ⟨349, true, (448297/1000000)⟩, ⟨249, true, (8303/15625)⟩, ⟨247, true, (407737/1000000)⟩, ⟨124, true, (109237/200000)⟩, ⟨89, true, (13181/20000)⟩, ⟨69, true, (222449/500000)⟩, ⟨15, true, (76879/250000)⟩, ⟨49, true, (27761/50000)⟩, ⟨48, true, (90487/200000)⟩, ⟨39, true, (645753/1000000)⟩, ⟨34, true, (468259/1000000)⟩, ⟨24, true, (117301/250000)⟩, ⟨367, true, (186223/1000000)⟩, ⟨126, true, (80421/250000)⟩, ⟨36, true, (282259/1000000)⟩, ⟨237, true, (3161/20000)⟩, ⟨37, true, (399259/1000000)⟩, ⟨379, false, (25417/100000)⟩, ⟨347, false, (460603/1000000)⟩, ⟨368, true, (104507/1000000)⟩, ⟨467, true, (105193/1000000)⟩, ⟨678, true, (33611/250000)⟩, ⟨378, true, (29421/200000)⟩, ⟨247, false, (314677/500000)⟩, ⟨167, true, (113663/1000000)⟩, ⟨136, false, (44369/125000)⟩, ⟨269, false, (497101/1000000)⟩, ⟨134, false, (613477/1000000)⟩, ⟨13, true, (153647/500000)⟩, ⟨123, true, (72659/500000)⟩, ⟨28, true, (188701/1000000)⟩, ⟨145, true, (386523/1000000)⟩, ⟨349, false, (29771/50000)⟩, ⟨34, false, (693909/1000000)⟩, ⟨29, true, (433293/1000000)⟩, ⟨289, true, (398089/1000000)⟩, ⟨578, false, (29261/62500)⟩, ⟨479, false, (278099/1000000)⟩, ⟨478, false, (225669/500000)⟩, ⟨237, false, (435469/1000000)⟩, ⟨457, false, (296041/1000000)⟩, ⟨27, false, (328671/1000000)⟩, ⟨158, false, (19788550699/25000000000)⟩, ⟨149, false, (482041/1000000)⟩, ⟨458, false, (16404971671/50000000000)⟩, ⟨145, false, (482041/1000000)⟩, ⟨135, false, (105821/125000)⟩, ⟨129, false, (129879285889/250000000000)⟩, ⟨89, false, (211909/250000)⟩, ⟨49, false, (157777196057/200000000000)⟩, ⟨48, false, (37883/62500)⟩, ⟨39, false, (12452739787/15625000000)⟩, ⟨29, false, (51467021851/100000000000)⟩, ⟨24, false, (302097127639/500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (517959/1000000)⟩, ⟨345, true, (19179/125000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 49, 51, 52, 54, 59, 60, 63, 66, 67, 68, 74, 75, 77, 78, 79, 80, 81, 83, 84, 85, 93, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 162, [36, 89, 92, 18, 79], ⟨379, true, (79621/500000)⟩⟩, ⟨.polynomial 21, [62, 86, 95, 29, 77], ⟨259, true, (239013/1000000)⟩⟩, ⟨.polynomial 85, [36, 91, 94, 30, 81], ⟨479, true, (49087/250000)⟩⟩, ⟨.polynomial 163, [97, 92, 95, 1, 82], ⟨579, true, (23401/250000)⟩⟩, ⟨.polynomial 110, [36, 93, 96, 8, 83], ⟨679, true, (66247/500000)⟩⟩, ⟨.polynomial 111, [97, 67, 36, 94, 84], ⟨789, true, (191023/1000000)⟩⟩, ⟨.polynomial 23, [100, 27, 37, 91, 82], ⟨589, true, (10191/50000)⟩⟩, ⟨.polynomial 86, [53, 41, 88, 44, 24, 103, 84], ⟨369, true, (25043/125000)⟩⟩]
def state79 : List Endpoint := [⟨369, true, (25043/125000)⟩, ⟨589, true, (10191/50000)⟩, ⟨789, true, (191023/1000000)⟩, ⟨679, true, (66247/500000)⟩, ⟨579, true, (23401/250000)⟩, ⟨479, true, (49087/250000)⟩, ⟨259, true, (239013/1000000)⟩, ⟨379, true, (79621/500000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 164, [96, 19, 66, 9, 34, 43, 62], ⟨58, true, (574871/1000000)⟩⟩, ⟨.polynomial 113, [29, 28, 1, 39, 34, 99, 61], ⟨249, true, (585259/1000000)⟩⟩, ⟨.polynomial 114, [97, 67, 22, 101, 65, 23, 70], ⟨128, true, (275563/1000000)⟩⟩, ⟨.polynomial 89, [31, 102, 3, 0, 36, 16, 63], ⟨289, true, (11461/25000)⟩⟩, ⟨.polynomial 26, [70, 101, 95, 2, 96, 10, 86], ⟨457, true, (216747/1000000)⟩⟩, ⟨.polynomial 90, [64, 99, 61, 100, 15, 29, 58], ⟨168, true, (6711/31250)⟩⟩, ⟨.polynomial 127, [52, 53, 104, 57, 110, 56, 59], ⟨26, true, (151113/500000)⟩⟩, ⟨.polynomial 27, [104, 27, 107, 45, 76, 99, 85], ⟨27, true, (126169/500000)⟩⟩]
def state80 : List Endpoint := [⟨27, true, (126169/500000)⟩, ⟨26, true, (151113/500000)⟩, ⟨168, true, (6711/31250)⟩, ⟨457, true, (216747/1000000)⟩, ⟨289, true, (11461/25000)⟩, ⟨128, true, (275563/1000000)⟩, ⟨249, true, (585259/1000000)⟩, ⟨58, true, (574871/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 165, [91, 70, 17, 39, 33, 28, 52], ⟨148, false, (124081/200000)⟩⟩, ⟨.polynomial 166, [11, 75, 10, 101, 13, 41, 87], ⟨578, true, (34751/125000)⟩⟩, ⟨.polynomial 167, [51, 40, 29, 5, 9, 102, 87], ⟨47, true, (281029/1000000)⟩⟩, ⟨.polynomial 147, [56, 15, 46, 114, 55, 6, 95], ⟨357, true, (28583/100000)⟩⟩, ⟨.polynomial 148, [39, 6, 106, 60, 111, 35, 72], ⟨248, true, (8811/40000)⟩⟩, ⟨.polynomial 96, [58, 72, 33, 60, 76, 68, 75], ⟨67, true, (239151/1000000)⟩⟩, ⟨.polynomial 97, [59, 70, 3, 68, 65, 25, 67], ⟨68, true, (71833/250000)⟩⟩, ⟨.polynomial 168, [42, 71, 52, 69, 65, 26, 68], ⟨268, true, (87807/500000)⟩⟩]
def state81 : List Endpoint := [⟨268, true, (87807/500000)⟩, ⟨68, true, (71833/250000)⟩, ⟨67, true, (239151/1000000)⟩, ⟨248, true, (8811/40000)⟩, ⟨357, true, (28583/100000)⟩, ⟨47, true, (281029/1000000)⟩, ⟨578, true, (34751/125000)⟩, ⟨148, false, (124081/200000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨268, true, (87807/500000)⟩, ⟨68, true, (71833/250000)⟩, ⟨67, true, (239151/1000000)⟩, ⟨248, true, (8811/40000)⟩, ⟨357, true, (28583/100000)⟩, ⟨47, true, (281029/1000000)⟩, ⟨578, true, (34751/125000)⟩, ⟨148, false, (124081/200000)⟩, ⟨27, true, (126169/500000)⟩, ⟨26, true, (151113/500000)⟩, ⟨457, true, (216747/1000000)⟩, ⟨289, true, (11461/25000)⟩, ⟨128, true, (275563/1000000)⟩, ⟨249, true, (585259/1000000)⟩, ⟨369, true, (25043/125000)⟩, ⟨789, true, (191023/1000000)⟩, ⟨679, true, (66247/500000)⟩, ⟨479, true, (49087/250000)⟩, ⟨379, true, (79621/500000)⟩, ⟨138, true, (75433/500000)⟩, ⟨38, true, (32391/250000)⟩, ⟨178, true, (191373/1000000)⟩, ⟨468, true, (100241/1000000)⟩, ⟨368, false, (187957/1000000)⟩, ⟨268, false, (377107/1000000)⟩, ⟨137, true, (209331/1000000)⟩, ⟨127, true, (205507/1000000)⟩, ⟨17, true, (15337/125000)⟩, ⟨18, true, (300031/1000000)⟩, ⟨14, true, (328451/1000000)⟩, ⟨469, true, (33451/200000)⟩, ⟨146, true, (3343/25000)⟩, ⟨346, true, (611/6250)⟩, ⟨389, true, (213569/1000000)⟩, ⟨239, true, (235507/1000000)⟩, ⟨234, true, (83433/500000)⟩, ⟨169, true, (83827/250000)⟩, ⟨478, true, (8451/25000)⟩, ⟨149, true, (379967/1000000)⟩, ⟨139, true, (455511/1000000)⟩, ⟨124, true, (109237/200000)⟩, ⟨34, true, (468259/1000000)⟩, ⟨367, true, (186223/1000000)⟩, ⟨126, true, (80421/250000)⟩, ⟨36, true, (282259/1000000)⟩, ⟨37, true, (399259/1000000)⟩, ⟨379, false, (25417/100000)⟩, ⟨347, false, (460603/1000000)⟩, ⟨368, true, (104507/1000000)⟩, ⟨467, true, (105193/1000000)⟩, ⟨378, true, (29421/200000)⟩, ⟨247, false, (314677/500000)⟩, ⟨136, false, (44369/125000)⟩, ⟨269, false, (497101/1000000)⟩, ⟨134, false, (613477/1000000)⟩, ⟨13, true, (153647/500000)⟩, ⟨123, true, (72659/500000)⟩, ⟨349, false, (29771/50000)⟩, ⟨578, false, (29261/62500)⟩, ⟨479, false, (278099/1000000)⟩, ⟨478, false, (225669/500000)⟩, ⟨237, false, (435469/1000000)⟩, ⟨457, false, (296041/1000000)⟩, ⟨27, false, (328671/1000000)⟩, ⟨158, false, (19788550699/25000000000)⟩, ⟨149, false, (482041/1000000)⟩, ⟨458, false, (16404971671/50000000000)⟩, ⟨145, false, (482041/1000000)⟩, ⟨135, false, (105821/125000)⟩, ⟨129, false, (129879285889/250000000000)⟩, ⟨89, false, (211909/250000)⟩, ⟨49, false, (157777196057/200000000000)⟩, ⟨48, false, (37883/62500)⟩, ⟨39, false, (12452739787/15625000000)⟩, ⟨29, false, (51467021851/100000000000)⟩, ⟨24, false, (302097127639/500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (517959/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 18, 19, 21, 23, 24, 25, 26, 27, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 46, 47, 49, 54, 61, 63, 64, 65, 67, 68, 69, 70, 71, 73, 74, 76, 77, 78, 79, 80, 83, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 113, 114, 115, 116, 117, 119, 120, 121] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 35, [81, 76, 38, 48, 39, 22, 57], ⟨168, true, (224279/1000000)⟩⟩, ⟨.polynomial 169, [36, 37, 41, 15, 57, 31, 55], ⟨269, true, (30919/100000)⟩⟩, ⟨.polynomial 129, [43, 23, 31, 52, 57, 39, 56], ⟨78, true, (394157/1000000)⟩⟩, ⟨.polynomial 130, [92, 66, 48], ⟨237, true, (40897/250000)⟩⟩, ⟨.polynomial 41, [13, 92, 87], ⟨24, true, (244113/500000)⟩⟩, ⟨.polynomial 149, [0, 68, 10], ⟨247, true, (55073/125000)⟩⟩, ⟨.polynomial 42, [14, 91, 88], ⟨29, true, (219169/500000)⟩⟩, ⟨.polynomial 170, [51, 95, 39], ⟨34, true, (473019/1000000)⟩⟩]
def state82 : List Endpoint := [⟨34, true, (473019/1000000)⟩, ⟨29, true, (219169/500000)⟩, ⟨247, true, (55073/125000)⟩, ⟨24, true, (244113/500000)⟩, ⟨237, true, (40897/250000)⟩, ⟨78, true, (394157/1000000)⟩, ⟨269, true, (30919/100000)⟩, ⟨168, true, (224279/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 43, [53, 93, 26], ⟨39, true, (651501/1000000)⟩⟩, ⟨.polynomial 44, [97, 10, 31], ⟨48, true, (480573/1000000)⟩⟩, ⟨.polynomial 45, [15, 95, 27], ⟨49, true, (570377/1000000)⟩⟩, ⟨.polynomial 46, [98, 38, 89], ⟨15, true, (38587/125000)⟩⟩, ⟨.polynomial 101, [14, 97, 28], ⟨69, true, (92929/200000)⟩⟩, ⟨.polynomial 47, [10, 98, 28], ⟨89, true, (33909/50000)⟩⟩, ⟨.polynomial 171, [75, 96, 60], ⟨239, false, (596639/1000000)⟩⟩, ⟨.polynomial 150, [98, 58, 46], ⟨124, true, (137101/250000)⟩⟩]
def state83 : List Endpoint := [⟨124, true, (137101/250000)⟩, ⟨239, false, (596639/1000000)⟩, ⟨89, true, (33909/50000)⟩, ⟨69, true, (92929/200000)⟩, ⟨15, true, (38587/125000)⟩, ⟨49, true, (570377/1000000)⟩, ⟨48, true, (480573/1000000)⟩, ⟨39, true, (651501/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 103, [67, 98, 75], ⟨249, false, (814453/1000000)⟩⟩, ⟨.polynomial 49, [43, 99, 94], ⟨129, true, (391507/1000000)⟩⟩, ⟨.polynomial 172, [42, 71, 94], ⟨289, false, (97651/125000)⟩⟩, ⟨.polynomial 173, [51, 61, 68], ⟨347, true, (48647/125000)⟩⟩, ⟨.polynomial 104, [67, 38, 79], ⟨349, false, (28973/50000)⟩⟩, ⟨.polynomial 152, [25, 46, 99], ⟨135, true, (588161/1000000)⟩⟩, ⟨.polynomial 135, [74, 45, 21], ⟨138, false, (31863/100000)⟩⟩, ⟨.polynomial 51, [33, 102, 101], ⟨145, true, (402747/1000000)⟩⟩]
def state84 : List Endpoint := [⟨145, true, (402747/1000000)⟩, ⟨138, false, (31863/100000)⟩, ⟨135, true, (588161/1000000)⟩, ⟨349, false, (28973/50000)⟩, ⟨347, true, (48647/125000)⟩, ⟨289, false, (97651/125000)⟩, ⟨129, true, (391507/1000000)⟩, ⟨249, false, (814453/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨145, true, (402747/1000000)⟩, ⟨138, false, (31863/100000)⟩, ⟨135, true, (588161/1000000)⟩, ⟨349, false, (28973/50000)⟩, ⟨347, true, (48647/125000)⟩, ⟨289, false, (97651/125000)⟩, ⟨129, true, (391507/1000000)⟩, ⟨249, false, (814453/1000000)⟩, ⟨124, true, (137101/250000)⟩, ⟨239, false, (596639/1000000)⟩, ⟨89, true, (33909/50000)⟩, ⟨69, true, (92929/200000)⟩, ⟨15, true, (38587/125000)⟩, ⟨49, true, (570377/1000000)⟩, ⟨48, true, (480573/1000000)⟩, ⟨39, true, (651501/1000000)⟩, ⟨34, true, (473019/1000000)⟩, ⟨29, true, (219169/500000)⟩, ⟨247, true, (55073/125000)⟩, ⟨24, true, (244113/500000)⟩, ⟨237, true, (40897/250000)⟩, ⟨269, true, (30919/100000)⟩, ⟨168, true, (224279/1000000)⟩, ⟨268, true, (87807/500000)⟩, ⟨68, true, (71833/250000)⟩, ⟨67, true, (239151/1000000)⟩, ⟨248, true, (8811/40000)⟩, ⟨47, true, (281029/1000000)⟩, ⟨578, true, (34751/125000)⟩, ⟨148, false, (124081/200000)⟩, ⟨27, true, (126169/500000)⟩, ⟨26, true, (151113/500000)⟩, ⟨457, true, (216747/1000000)⟩, ⟨289, true, (11461/25000)⟩, ⟨128, true, (275563/1000000)⟩, ⟨249, true, (585259/1000000)⟩, ⟨369, true, (25043/125000)⟩, ⟨789, true, (191023/1000000)⟩, ⟨138, true, (75433/500000)⟩, ⟨38, true, (32391/250000)⟩, ⟨178, true, (191373/1000000)⟩, ⟨127, true, (205507/1000000)⟩, ⟨17, true, (15337/125000)⟩, ⟨18, true, (300031/1000000)⟩, ⟨14, true, (328451/1000000)⟩, ⟨389, true, (213569/1000000)⟩, ⟨239, true, (235507/1000000)⟩, ⟨234, true, (83433/500000)⟩, ⟨37, true, (399259/1000000)⟩, ⟨347, false, (460603/1000000)⟩, ⟨578, false, (29261/62500)⟩, ⟨479, false, (278099/1000000)⟩, ⟨478, false, (225669/500000)⟩, ⟨457, false, (296041/1000000)⟩, ⟨158, false, (19788550699/25000000000)⟩, ⟨149, false, (482041/1000000)⟩, ⟨458, false, (16404971671/50000000000)⟩, ⟨145, false, (482041/1000000)⟩, ⟨135, false, (105821/125000)⟩, ⟨129, false, (129879285889/250000000000)⟩, ⟨89, false, (211909/250000)⟩, ⟨49, false, (157777196057/200000000000)⟩, ⟨48, false, (37883/62500)⟩, ⟨39, false, (12452739787/15625000000)⟩, ⟨29, false, (51467021851/100000000000)⟩, ⟨24, false, (302097127639/500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (517959/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 43, 44, 45, 50, 51, 52, 53, 57, 58, 59, 69, 71, 82, 83, 84, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 154, [52, 51, 37], ⟨489, false, (269207/500000)⟩⟩, ⟨.polynomial 117, [69, 29, 41], ⟨158, true, (562381/1000000)⟩⟩, ⟨.polynomial 52, [21, 64], ⟨28, true, (198951/1000000)⟩⟩, ⟨.polynomial 57, [50], ⟨123, true, (83433/500000)⟩⟩, ⟨.polynomial 58, [16], ⟨13, true, (38587/125000)⟩⟩, ⟨.polynomial 59, [5], ⟨134, false, (597253/1000000)⟩⟩, ⟨.polynomial 155, [8], ⟨345, false, (411839/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,8, true⟩, [72, 80, 85, 38, 4, 69], ⟨68, false, (38891/100000)⟩⟩]
def state85 : List Endpoint := [⟨68, false, (38891/100000)⟩, ⟨345, false, (411839/1000000)⟩, ⟨134, false, (597253/1000000)⟩, ⟨13, true, (38587/125000)⟩, ⟨123, true, (83433/500000)⟩, ⟨28, true, (198951/1000000)⟩, ⟨158, true, (562381/1000000)⟩, ⟨489, false, (269207/500000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,4, false⟩, [73, 81, 86, 39, 24, 55], ⟨346, true, (98493/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [74, 82, 87, 40, 4, 5, 3], ⟨136, false, (34019/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,7, false⟩, [75, 83, 88, 41, 58, 30, 59], ⟨367, false, (58043/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,9, false⟩, [76, 84, 89, 42, 26, 57, 14], ⟨369, false, (264543/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [77, 85, 90, 43, 56, 20], ⟨146, true, (134969/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,7, false⟩, [78, 86, 91, 44, 40, 31], ⟨467, true, (111073/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,8, true⟩, [79, 87, 92, 45, 28, 40], ⟨468, true, (107877/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [80, 88, 93, 46, 28, 50], ⟨469, true, (4447/25000)⟩⟩]
def state86 : List Endpoint := [⟨469, true, (4447/25000)⟩, ⟨468, true, (107877/1000000)⟩, ⟨467, true, (111073/1000000)⟩, ⟨146, true, (134969/1000000)⟩, ⟨369, false, (264543/1000000)⟩, ⟨367, false, (58043/250000)⟩, ⟨136, false, (34019/100000)⟩, ⟨346, true, (98493/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [81, 89, 94, 47, 58, 57, 85], ⟨167, true, (14361/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,4, true⟩, [81, 89, 92, 47, 36, 78], ⟨47, false, (103891/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [82, 90, 93, 48, 15, 78], ⟨78, false, (252677/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,8, false⟩, [83, 91, 94, 49, 58, 93, 64], ⟨378, true, (496/3125)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [84, 92, 95, 50, 35, 66], ⟨379, true, (4007/25000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [85, 93, 96, 51, 34, 56], ⟨479, true, (208821/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [86, 94, 97, 52, 46, 45, 88], ⟨678, true, (143043/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,9, false⟩, [87, 95, 98, 53, 34, 44], ⟨679, true, (13983/100000)⟩⟩]
def state87 : List Endpoint := [⟨679, true, (13983/100000)⟩, ⟨678, true, (143043/1000000)⟩, ⟨479, true, (208821/1000000)⟩, ⟨379, true, (4007/25000)⟩, ⟨378, true, (496/3125)⟩, ⟨78, false, (252677/500000)⟩, ⟨47, false, (103891/250000)⟩, ⟨167, true, (14361/125000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [88, 96, 99, 54, 34, 57], ⟨789, true, (41077/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,1, false⟩, [87, 10, 49, 103, 37, 25, 23], ⟨156, true, (98051/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [33, 10, 47, 99, 100, 96, 71], ⟨368, true, (106767/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [84, 95, 96, 59, 71, 39], ⟨17, true, (30731/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [85, 96, 97, 60, 21, 22], ⟨347, false, (223127/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [86, 97, 98, 61, 100, 31], ⟨137, true, (213403/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [87, 98, 99, 62, 86, 59], ⟨478, false, (444317/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [86, 98, 9, 100, 47, 26, 46], ⟨37, true, (50817/125000)⟩⟩]
def state88 : List Endpoint := [⟨37, true, (50817/125000)⟩, ⟨478, false, (444317/1000000)⟩, ⟨137, true, (213403/1000000)⟩, ⟨347, false, (223127/500000)⟩, ⟨17, true, (30731/250000)⟩, ⟨368, true, (106767/1000000)⟩, ⟨156, true, (98051/250000)⟩, ⟨789, true, (41077/200000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [87, 99, 10, 101, 46, 75, 42], ⟨78, true, (407819/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [88, 100, 11, 102, 80, 29, 79], ⟨237, true, (45027/250000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,2, false⟩, [3, 11, 19, 20, 53, 64, 31], ⟨26, true, (305041/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [4, 12, 20, 21, 51, 3, 74], ⟨36, true, (153691/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [5, 13, 21, 22, 83, 2, 110], ⟨236, true, (137929/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [6, 14, 22, 23, 108, 7, 75], ⟨136, true, (284231/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,1, true⟩, [37, 104, 22, 23, 46, 72, 44], ⟨126, true, (345921/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [38, 105, 23, 24, 43, 19, 18], ⟨367, true, (198839/1000000)⟩⟩]
def state89 : List Endpoint := [⟨367, true, (198839/1000000)⟩, ⟨126, true, (345921/1000000)⟩, ⟨136, true, (284231/1000000)⟩, ⟨236, true, (137929/1000000)⟩, ⟨36, true, (153691/500000)⟩, ⟨26, true, (305041/1000000)⟩, ⟨237, true, (45027/250000)⟩, ⟨78, true, (407819/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨367, true, (198839/1000000)⟩, ⟨126, true, (345921/1000000)⟩, ⟨136, true, (284231/1000000)⟩, ⟨236, true, (137929/1000000)⟩, ⟨36, true, (153691/500000)⟩, ⟨26, true, (305041/1000000)⟩, ⟨78, true, (407819/1000000)⟩, ⟨37, true, (50817/125000)⟩, ⟨137, true, (213403/1000000)⟩, ⟨347, false, (223127/500000)⟩, ⟨17, true, (30731/250000)⟩, ⟨368, true, (106767/1000000)⟩, ⟨156, true, (98051/250000)⟩, ⟨789, true, (41077/200000)⟩, ⟨679, true, (13983/100000)⟩, ⟨678, true, (143043/1000000)⟩, ⟨479, true, (208821/1000000)⟩, ⟨379, true, (4007/25000)⟩, ⟨78, false, (252677/500000)⟩, ⟨47, false, (103891/250000)⟩, ⟨167, true, (14361/125000)⟩, ⟨469, true, (4447/25000)⟩, ⟨468, true, (107877/1000000)⟩, ⟨467, true, (111073/1000000)⟩, ⟨146, true, (134969/1000000)⟩, ⟨369, false, (264543/1000000)⟩, ⟨367, false, (58043/250000)⟩, ⟨136, false, (34019/100000)⟩, ⟨346, true, (98493/1000000)⟩, ⟨68, false, (38891/100000)⟩, ⟨134, false, (597253/1000000)⟩, ⟨13, true, (38587/125000)⟩, ⟨123, true, (83433/500000)⟩, ⟨28, true, (198951/1000000)⟩, ⟨145, true, (402747/1000000)⟩, ⟨138, false, (31863/100000)⟩, ⟨289, false, (97651/125000)⟩, ⟨249, false, (814453/1000000)⟩, ⟨239, false, (596639/1000000)⟩, ⟨29, true, (219169/500000)⟩, ⟨168, true, (224279/1000000)⟩, ⟨67, true, (239151/1000000)⟩, ⟨457, true, (216747/1000000)⟩, ⟨369, true, (25043/125000)⟩, ⟨14, true, (328451/1000000)⟩, ⟨389, true, (213569/1000000)⟩, ⟨578, false, (29261/62500)⟩, ⟨457, false, (296041/1000000)⟩, ⟨158, false, (19788550699/25000000000)⟩, ⟨145, false, (482041/1000000)⟩, ⟨135, false, (105821/125000)⟩, ⟨129, false, (129879285889/250000000000)⟩, ⟨89, false, (211909/250000)⟩, ⟨39, false, (12452739787/15625000000)⟩, ⟨29, false, (51467021851/100000000000)⟩, ⟨24, false, (302097127639/500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (517959/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 40, 41, 45, 47, 49, 57, 62, 65, 72, 76, 84, 85, 90, 93, 94, 97, 98, 99, 100, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 0, [5, 68, 63], ⟨24, true, (491041/1000000)⟩⟩, ⟨.polynomial 61, [5, 69, 29], ⟨34, true, (3991/8000)⟩⟩, ⟨.polynomial 2, [9, 67, 19], ⟨39, true, (82477/125000)⟩⟩, ⟨.polynomial 63, [70, 13, 61], ⟨15, true, (77231/250000)⟩⟩, ⟨.polynomial 106, [45, 69, 18], ⟨69, true, (471981/1000000)⟩⟩, ⟨.polynomial 3, [11, 70, 18], ⟨89, true, (176551/250000)⟩⟩, ⟨.polynomial 138, [69, 7, 30], ⟨124, true, (57389/100000)⟩⟩, ⟨.polynomial 65, [35, 7, 30], ⟨347, true, (81681/200000)⟩⟩]
def state90 : List Endpoint := [⟨347, true, (81681/200000)⟩, ⟨124, true, (57389/100000)⟩, ⟨89, true, (176551/250000)⟩, ⟨69, true, (471981/1000000)⟩, ⟨15, true, (77231/250000)⟩, ⟨39, true, (82477/125000)⟩, ⟨34, true, (3991/8000)⟩, ⟨24, true, (491041/1000000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 65, [17, 8, 31], ⟨346, false, (68171/500000)⟩⟩, ⟨.polynomial 119, [37, 52, 30], ⟨349, true, (476717/1000000)⟩⟩, ⟨.polynomial 108, [18, 27, 67], ⟨139, true, (466683/1000000)⟩⟩, ⟨.polynomial 66, [35, 33, 51], ⟨148, true, (3737/8000)⟩⟩, ⟨.polynomial 120, [71, 28, 69], ⟨149, true, (394821/1000000)⟩⟩, ⟨.polynomial 67, [36, 35, 28], ⟨478, true, (361993/1000000)⟩⟩, ⟨.polynomial 70, [34, 71, 28], ⟨169, true, (173859/500000)⟩⟩, ⟨.polynomial 75, [84, 60, 12, 79, 53], ⟨38, true, (136137/1000000)⟩⟩]
def state91 : List Endpoint := [⟨38, true, (136137/1000000)⟩, ⟨169, true, (173859/500000)⟩, ⟨478, true, (361993/1000000)⟩, ⟨149, true, (394821/1000000)⟩, ⟨148, true, (3737/8000)⟩, ⟨139, true, (466683/1000000)⟩, ⟨349, true, (476717/1000000)⟩, ⟨346, false, (68171/500000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 174, [14, 16, 23, 44, 25], ⟨36, true, (78003/250000)⟩⟩, ⟨.polynomial 141, [48, 62, 1, 6, 70], ⟨138, true, (4061/25000)⟩⟩, ⟨.polynomial 11, [50, 78, 82, 79, 53], ⟨234, true, (199883/1000000)⟩⟩, ⟨.polynomial 175, [0, 8, 51, 9, 49], ⟨239, true, (144687/500000)⟩⟩, ⟨.polynomial 176, [52, 20, 23, 28, 47], ⟨237, true, (36811/200000)⟩⟩, ⟨.polynomial 177, [53, 32, 85, 23, 56], ⟨236, true, (138873/1000000)⟩⟩, ⟨.polynomial 178, [30, 33, 4, 22, 49], ⟨378, true, (506/3125)⟩⟩, ⟨.polynomial 77, [5, 66, 12, 34, 50], ⟨389, true, (24213/100000)⟩⟩]
def state92 : List Endpoint := [⟨389, true, (24213/100000)⟩, ⟨378, true, (506/3125)⟩, ⟨236, true, (138873/1000000)⟩, ⟨237, true, (36811/200000)⟩, ⟨239, true, (144687/500000)⟩, ⟨234, true, (199883/1000000)⟩, ⟨138, true, (4061/25000)⟩, ⟨36, true, (78003/250000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 156, [22, 87, 92, 5, 79], ⟨346, true, (21511/200000)⟩⟩, ⟨.polynomial 78, [69, 88, 93, 18, 80], ⟨146, true, (138891/1000000)⟩⟩, ⟨.polynomial 179, [24, 85, 70, 18, 56], ⟨47, true, (302277/1000000)⟩⟩, ⟨.polynomial 180, [25, 14, 71, 17, 57], ⟨49, true, (11839/20000)⟩⟩, ⟨.polynomial 181, [9, 15, 21, 18, 58], ⟨249, true, (147551/250000)⟩⟩, ⟨.polynomial 182, [10, 52, 92, 21, 20], ⟨247, true, (220707/500000)⟩⟩, ⟨.polynomial 80, [61, 64, 26, 91, 80], ⟨14, true, (335869/1000000)⟩⟩, ⟨.polynomial 81, [62, 19, 0, 13, 61], ⟨18, true, (332787/1000000)⟩⟩]
def state93 : List Endpoint := [⟨18, true, (332787/1000000)⟩, ⟨14, true, (335869/1000000)⟩, ⟨247, true, (220707/500000)⟩, ⟨249, true, (147551/250000)⟩, ⟨49, true, (11839/20000)⟩, ⟨47, true, (302277/1000000)⟩, ⟨146, true, (138891/1000000)⟩, ⟨346, true, (21511/200000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨18, true, (332787/1000000)⟩, ⟨14, true, (335869/1000000)⟩, ⟨247, true, (220707/500000)⟩, ⟨249, true, (147551/250000)⟩, ⟨49, true, (11839/20000)⟩, ⟨47, true, (302277/1000000)⟩, ⟨146, true, (138891/1000000)⟩, ⟨346, true, (21511/200000)⟩, ⟨389, true, (24213/100000)⟩, ⟨378, true, (506/3125)⟩, ⟨236, true, (138873/1000000)⟩, ⟨237, true, (36811/200000)⟩, ⟨239, true, (144687/500000)⟩, ⟨234, true, (199883/1000000)⟩, ⟨36, true, (78003/250000)⟩, ⟨169, true, (173859/500000)⟩, ⟨478, true, (361993/1000000)⟩, ⟨149, true, (394821/1000000)⟩, ⟨148, true, (3737/8000)⟩, ⟨139, true, (466683/1000000)⟩, ⟨349, true, (476717/1000000)⟩, ⟨347, true, (81681/200000)⟩, ⟨89, true, (176551/250000)⟩, ⟨69, true, (471981/1000000)⟩, ⟨15, true, (77231/250000)⟩, ⟨39, true, (82477/125000)⟩, ⟨34, true, (3991/8000)⟩, ⟨24, true, (491041/1000000)⟩, ⟨367, true, (198839/1000000)⟩, ⟨126, true, (345921/1000000)⟩, ⟨136, true, (284231/1000000)⟩, ⟨37, true, (50817/125000)⟩, ⟨347, false, (223127/500000)⟩, ⟨368, true, (106767/1000000)⟩, ⟨156, true, (98051/250000)⟩, ⟨678, true, (143043/1000000)⟩, ⟨78, false, (252677/500000)⟩, ⟨47, false, (103891/250000)⟩, ⟨167, true, (14361/125000)⟩, ⟨369, false, (264543/1000000)⟩, ⟨367, false, (58043/250000)⟩, ⟨136, false, (34019/100000)⟩, ⟨68, false, (38891/100000)⟩, ⟨134, false, (597253/1000000)⟩, ⟨13, true, (38587/125000)⟩, ⟨28, true, (198951/1000000)⟩, ⟨145, true, (402747/1000000)⟩, ⟨289, false, (97651/125000)⟩, ⟨249, false, (814453/1000000)⟩, ⟨29, true, (219169/500000)⟩, ⟨168, true, (224279/1000000)⟩, ⟨457, true, (216747/1000000)⟩, ⟨578, false, (29261/62500)⟩, ⟨457, false, (296041/1000000)⟩, ⟨158, false, (19788550699/25000000000)⟩, ⟨145, false, (482041/1000000)⟩, ⟨129, false, (129879285889/250000000000)⟩, ⟨89, false, (211909/250000)⟩, ⟨29, false, (51467021851/100000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 39, 41, 43, 44, 47, 50, 51, 52, 57, 58, 59, 61, 62, 63, 65, 66, 68, 69, 71, 72, 74, 78, 79, 80, 81, 83, 84, 86, 88, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.polynomial 16, [1, 60, 24, 61, 55], ⟨17, true, (124399/1000000)⟩⟩, ⟨.polynomial 183, [25, 19, 1, 47, 55], ⟨14, true, (87909/250000)⟩⟩, ⟨.polynomial 184, [26, 52, 2, 36, 56], ⟨16, true, (10097/40000)⟩⟩, ⟨.polynomial 185, [17, 41, 0, 31, 44], ⟨67, true, (15807/62500)⟩⟩, ⟨.polynomial 186, [18, 39, 0, 37, 44], ⟨68, true, (308537/1000000)⟩⟩, ⟨.polynomial 125, [19, 64, 28, 38, 47], ⟨369, true, (204183/1000000)⟩⟩, ⟨.polynomial 109, [16, 21, 35, 0, 47], ⟨269, true, (5462/15625)⟩⟩, ⟨.polynomial 187, [14, 45, 35, 13, 48], ⟨467, true, (1836/15625)⟩⟩]
def state94 : List Endpoint := [⟨467, true, (1836/15625)⟩, ⟨269, true, (5462/15625)⟩, ⟨369, true, (204183/1000000)⟩, ⟨68, true, (308537/1000000)⟩, ⟨67, true, (15807/62500)⟩, ⟨16, true, (10097/40000)⟩, ⟨14, true, (87909/250000)⟩, ⟨17, true, (124399/1000000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 188, [15, 23, 2, 14, 49], ⟨469, true, (193297/1000000)⟩⟩, ⟨.polynomial 158, [16, 44, 42, 1, 49], ⟨468, true, (120301/1000000)⟩⟩, ⟨.polynomial 159, [40, 69, 43, 25, 49], ⟨168, true, (3754/15625)⟩⟩, ⟨.polynomial 189, [42, 62, 79, 32, 48], ⟨357, true, (75859/250000)⟩⟩, ⟨.polynomial 190, [43, 28, 17, 21, 44], ⟨78, true, (439453/1000000)⟩⟩, ⟨.polynomial 190, [49, 45, 18, 22, 44], ⟨478, false, (108583/250000)⟩⟩, ⟨.polynomial 191, [50, 54, 45, 49, 10], ⟨378, false, (233983/1000000)⟩⟩, ⟨.polynomial 192, [14, 31, 2, 76, 52], ⟨178, true, (51677/250000)⟩⟩]
def state95 : List Endpoint := [⟨178, true, (51677/250000)⟩, ⟨378, false, (233983/1000000)⟩, ⟨478, false, (108583/250000)⟩, ⟨78, true, (439453/1000000)⟩, ⟨357, true, (75859/250000)⟩, ⟨168, true, (3754/15625)⟩, ⟨468, true, (120301/1000000)⟩, ⟨469, true, (193297/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 193, [84, 0, 3, 76, 68], ⟨17, true, (25671/200000)⟩⟩, ⟨.polynomial 194, [28, 33, 19, 26, 49], ⟨278, true, (61893/200000)⟩⟩, ⟨.polynomial 195, [39, 78, 6, 79, 71], ⟨137, true, (223621/1000000)⟩⟩, ⟨.polynomial 196, [64, 27, 41, 84, 66], ⟨38, true, (72867/500000)⟩⟩, ⟨.polynomial 161, [0, 9, 20, 53, 62], ⟨138, true, (181389/1000000)⟩⟩, ⟨.polynomial 197, [1, 56, 8, 54, 63], ⟨378, true, (43561/250000)⟩⟩, ⟨.polynomial 198, [87, 38, 4, 84, 7], ⟨248, true, (834/3125)⟩⟩, ⟨.polynomial 162, [48, 86, 89, 35, 81], ⟨379, true, (42879/250000)⟩⟩]
def state96 : List Endpoint := [⟨379, true, (42879/250000)⟩, ⟨248, true, (834/3125)⟩, ⟨378, true, (43561/250000)⟩, ⟨138, true, (181389/1000000)⟩, ⟨38, true, (72867/500000)⟩, ⟨137, true, (223621/1000000)⟩, ⟨278, true, (61893/200000)⟩, ⟨17, true, (25671/200000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨379, true, (42879/250000)⟩, ⟨248, true, (834/3125)⟩, ⟨378, true, (43561/250000)⟩, ⟨138, true, (181389/1000000)⟩, ⟨38, true, (72867/500000)⟩, ⟨137, true, (223621/1000000)⟩, ⟨17, true, (25671/200000)⟩, ⟨478, false, (108583/250000)⟩, ⟨168, true, (3754/15625)⟩, ⟨468, true, (120301/1000000)⟩, ⟨469, true, (193297/1000000)⟩, ⟨467, true, (1836/15625)⟩, ⟨269, true, (5462/15625)⟩, ⟨68, true, (308537/1000000)⟩, ⟨14, true, (87909/250000)⟩, ⟨18, true, (332787/1000000)⟩, ⟨249, true, (147551/250000)⟩, ⟨49, true, (11839/20000)⟩, ⟨47, true, (302277/1000000)⟩, ⟨346, true, (21511/200000)⟩, ⟨389, true, (24213/100000)⟩, ⟨234, true, (199883/1000000)⟩, ⟨169, true, (173859/500000)⟩, ⟨478, true, (361993/1000000)⟩, ⟨149, true, (394821/1000000)⟩, ⟨139, true, (466683/1000000)⟩, ⟨349, true, (476717/1000000)⟩, ⟨347, true, (81681/200000)⟩, ⟨69, true, (471981/1000000)⟩, ⟨39, true, (82477/125000)⟩, ⟨34, true, (3991/8000)⟩, ⟨24, true, (491041/1000000)⟩, ⟨367, true, (198839/1000000)⟩, ⟨37, true, (50817/125000)⟩, ⟨347, false, (223127/500000)⟩, ⟨368, true, (106767/1000000)⟩, ⟨678, true, (143043/1000000)⟩, ⟨78, false, (252677/500000)⟩, ⟨367, false, (58043/250000)⟩, ⟨136, false, (34019/100000)⟩, ⟨134, false, (597253/1000000)⟩, ⟨13, true, (38587/125000)⟩, ⟨249, false, (814453/1000000)⟩, ⟨29, true, (219169/500000)⟩, ⟨129, false, (129879285889/250000000000)⟩, ⟨89, false, (211909/250000)⟩, ⟨29, false, (51467021851/100000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 2, 3, 4, 5, 7, 10, 13, 14, 15, 16, 17, 19, 22, 24, 27, 28, 29, 31, 32, 37, 39, 40, 41, 43, 44, 45, 47, 49, 50, 51, 52, 55, 56, 57, 59, 60, 64, 65, 67, 68, 72, 73, 80, 81, 82, 83, 85, 86, 87, 88, 90, 91, 93] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.polynomial 85, [17, 50, 52, 16, 46], ⟨479, true, (213613/1000000)⟩⟩, ⟨.polynomial 110, [29, 51, 53, 13, 47], ⟨679, true, (37113/250000)⟩⟩, ⟨.polynomial 199, [13, 6, 38, 32, 11, 35, 9], ⟨36, true, (39541/125000)⟩⟩, ⟨.polynomial 200, [39, 33, 5, 57, 38, 21, 41], ⟨48, true, (258081/500000)⟩⟩, ⟨.polynomial 201, [23, 10, 15, 45, 36, 18, 38], ⟨16, true, (134449/500000)⟩⟩, ⟨.polynomial 202, [53, 2, 10, 59, 32, 0, 45], ⟨67, true, (267951/1000000)⟩⟩, ⟨.polynomial 203, [30, 3, 31, 60, 32, 1, 46], ⟨69, true, (49641/100000)⟩⟩, ⟨.polynomial 204, [15, 40, 42, 13, 10, 1, 46], ⟨78, true, (470267/1000000)⟩⟩]
def state97 : List Endpoint := [⟨78, true, (470267/1000000)⟩, ⟨69, true, (49641/100000)⟩, ⟨67, true, (267951/1000000)⟩, ⟨16, true, (134449/500000)⟩, ⟨48, true, (258081/500000)⟩, ⟨36, true, (39541/125000)⟩, ⟨679, true, (37113/250000)⟩, ⟨479, true, (213613/1000000)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 205, [43, 60, 55, 41, 28, 2, 45], ⟨369, true, (111423/500000)⟩⟩, ⟨.polynomial 206, [48, 54, 31, 13, 0, 24, 34], ⟨68, false, (175197/500000)⟩⟩, ⟨.polynomial 207, [8, 14, 10, 23, 1, 2, 55], ⟨367, true, (211589/1000000)⟩⟩, ⟨.polynomial 208, [2, 42, 4, 32, 40, 62, 53], ⟨36, true, (331527/1000000)⟩⟩, ⟨.polynomial 209, [7, 13, 20, 43, 27, 63, 2], ⟨124, true, (157457/250000)⟩⟩, ⟨.polynomial 113, [35, 34, 4, 0, 38, 64, 52], ⟨249, true, (744463/1000000)⟩⟩, ⟨.polynomial 210, [28, 64, 62, 57, 20, 0, 58], ⟨47, true, (162673/500000)⟩⟩, ⟨.polynomial 91, [0, 18, 38, 56, 11, 20, 52], ⟨134, true, (113261/200000)⟩⟩]
def state98 : List Endpoint := [⟨134, true, (113261/200000)⟩, ⟨47, true, (162673/500000)⟩, ⟨249, true, (744463/1000000)⟩, ⟨124, true, (157457/250000)⟩, ⟨36, true, (331527/1000000)⟩, ⟨367, true, (211589/1000000)⟩, ⟨68, false, (175197/500000)⟩, ⟨369, true, (111423/500000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def kept99 : List Endpoint := [⟨134, true, (113261/200000)⟩, ⟨36, true, (331527/1000000)⟩, ⟨367, true, (211589/1000000)⟩, ⟨369, true, (111423/500000)⟩, ⟨48, true, (258081/500000)⟩, ⟨479, true, (213613/1000000)⟩, ⟨379, true, (42879/250000)⟩, ⟨378, true, (43561/250000)⟩, ⟨138, true, (181389/1000000)⟩, ⟨38, true, (72867/500000)⟩, ⟨17, true, (25671/200000)⟩, ⟨468, true, (120301/1000000)⟩, ⟨469, true, (193297/1000000)⟩, ⟨14, true, (87909/250000)⟩, ⟨346, true, (21511/200000)⟩, ⟨389, true, (24213/100000)⟩, ⟨149, true, (394821/1000000)⟩, ⟨139, true, (466683/1000000)⟩, ⟨37, true, (50817/125000)⟩, ⟨347, false, (223127/500000)⟩, ⟨136, false, (34019/100000)⟩, ⟨89, false, (211909/250000)⟩, ⟨689, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩]
theorem retainChecked99 : references state98 [0, 4, 5, 7, 12, 15, 16, 18, 19, 20, 22, 25, 26, 30, 35, 36, 40, 41, 49, 50, 55, 61, 63, 64, 65, 68, 69] = some kept99 := by decide +kernel

def steps99 : List Step := [⟨.polynomial 211, [11, 17, 22, 0, 12, 8, 20], ⟨489, true, (6608/15625)⟩⟩, ⟨.polynomial 212, [14, 3, 24, 2, 11, 15, 21], ⟨47, true, (2187/6250)⟩⟩, ⟨.polynomial 213, [15, 5, 18, 3, 28, 16, 22], ⟨49, true, (644513/1000000)⟩⟩, ⟨.polynomial 214, [24, 22, 7, 9, 2, 21, 10], ⟨49, false, (27043/40000)⟩⟩, ⟨.polynomial 214, [25, 23, 8, 10, 3, 22, 1], ⟨378, false, (182777/1000000)⟩⟩, ⟨.polynomial 215, [1, 0, 10, 14, 30, 29, 20], ⟨47, false, (17303/50000)⟩⟩]
def state99 : List Endpoint := [⟨47, false, (17303/50000)⟩, ⟨378, false, (182777/1000000)⟩, ⟨49, false, (27043/40000)⟩, ⟨49, true, (644513/1000000)⟩, ⟨47, true, (2187/6250)⟩, ⟨489, true, (6608/15625)⟩] ++ kept99
theorem checked99 : replayWithCorners facts clauses kept99 steps99 = some state99 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBEP hBFP hBQS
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
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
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
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hkept97 := retain_endpoints hstate96 retainChecked97
  have hstate97 := replayWithCorners_sound hs hx hr hkept97 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hkept99 := retain_endpoints hstate98 retainChecked99
  have hstate99 := replayWithCorners_sound hs hx hr hkept99 checked99
  exact false_of_endpoints (index := areaIndex (0,4,7))
    (l := 4) (u := 0) (low := (2187/6250)) (high := (17303/50000))
    hstate99 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : False := by
  have hbox := BoundsRmmpmp.bounds_hold p hc  hEHQ hAFP hAFQ hAEP hAQS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBEP hBFP hBQS
  exact Stage1.excluded p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBEP hBFP hBQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmpmppmm
