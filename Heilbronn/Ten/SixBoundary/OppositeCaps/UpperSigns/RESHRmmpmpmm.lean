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

/-! The scalar contradiction of the RE/SH route Rmmpmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmpmpmm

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

def facts : List SFact := [Bracket.fact (9,3,6) true, Bracket.fact (8,9,6) false, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (5,6,2) false, Bracket.fact (7,8,9) true, Bracket.fact (6,2,8) true, Bracket.fact (3,7,9) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,4) true, Bracket.fact (6,0,8) true, Bracket.fact (3,7,5) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : BoundsRmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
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
  let tb19 := (Bracket.fact (6,9,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (5,6,2) false) :: tb16
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨1, .hull 5, .central false, .hull 3, false, true⟩]) ht16 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (8,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 3) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,8,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (8,9,6) false
    exact h
  let tb20 := (Bracket.fact (8,9,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (9,3,6) true) := by
    have hp : InTriangle (W 7) (W 3) (W 9) (W 1) := ⟨Bracket.read_sound (b := (3,9,7)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (9,1,7)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (1,3,7)) (sg := true) ht20 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 3) (W 9) (W 1) := by
      intro hq
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (9,3,6) true
    change 0 < sarea (W 9) (W 3) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (9,3,6) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨158, false, (52600782937/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (10674531/31375000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (460531675513/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨128, true, (356937257574347/2761000000000000)⟩, ⟨125, true, (77908353192783/251000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (122229675663/1000000000000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (75752365192783/251000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (52600782937/63001000000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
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
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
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
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,8) true (10674531/31375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((10674531/31375000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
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
    cost_seed p.domain hs (4,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (356937257574347/2761000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-356937257574347/2761000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,5,1) true (77908353192783/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-77908353192783/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (460123/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-460123/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,4,5⟩
def clause : Clause := [[(-1,[23, 345]), (1,[34, 235]), (-1,[35, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,1,8,9⟩
def clause : Clause := [[(-1,[124, 489]), (-1,[248, 149]), (1,[249, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [[(-1,[12, 145]), (1,[14, 125]), (-1,[15, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,2,4,5⟩
def clause : Clause := [[(-1,[29, 459]), (1,[49, 259]), (-1,[59, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 8 3 4 5 1
def clause : Clause := [[(-1,[345, 128]), (-1,[145, 238]), (-1,[135, 248]), (1,[134, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 9 4 5 1 7
def clause : Clause := [[(-1,[145, 279]), (-1,[157, 249]), (-1,[147, 259]), (1,[457, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 4 1 6 8 9
def clause : Clause := [[(1,[168, 349]), (-1,[689, 134]), (-1,[189, 346]), (-1,[169, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 1 0 2 7 9
def clause : Clause := [[(1,[27, 149]), (-1,[279, 14]), (-1,[79, 124]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(1,[257, 149]), (-1,[579, 124]), (-1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 3 6 8 9
def clause : Clause := [[(-1,[368, 149]), (-1,[689, 134]), (-1,[389, 146]), (1,[369, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 8 0 3 4 9
def clause : Clause := [[(-1,[34, 689]), (1,[349, 68]), (-1,[49, 368]), (-1,[39, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 8 2 3 4 1
def clause : Clause := [[(-1,[234, 168]), (1,[134, 268]), (-1,[124, 368]), (-1,[123, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 7 9 2 4 5 1
def clause : Clause := [[(-1,[245, 179]), (-1,[145, 279]), (1,[125, 479]), (-1,[124, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.quad (4,5,1,8) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := earSupportTerms (0,1,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := earSupportTerms (0,7,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := earSupportTerms (2,1,4,8,3) false (22801/10000)
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := earSupportTerms (4,3,2,7,9) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨3,0,6,8,9⟩
def clause : Clause := [[(1,[36, 389]), (-1,[38, 369]), (-1,[39, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨4,2,3,1,9⟩
def clause : Clause := [[(-1,[234, 149]), (-1,[124, 349]), (1,[249, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨1,4,5,7,8⟩
def clause : Clause := [[(1,[145, 178]), (-1,[147, 158]), (-1,[148, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨9,0,2,3,7⟩
def clause : Clause := [[(1,[29, 379]), (-1,[39, 279]), (-1,[79, 239])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 0 5 3 6 8 9
def clause : Clause := [[(-1,[368, 59]), (-1,[689, 35]), (-1,[389, 56]), (1,[369, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 0 9 3 4 5 1
def clause : Clause := [[(-1,[345, 19]), (-1,[145, 39]), (1,[135, 49]), (-1,[134, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(-1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 1 0 4 7 8
def clause : Clause := [[(-1,[47, 138]), (-1,[478, 13]), (1,[78, 134]), (-1,[48, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 4 6 0 2 3 9
def clause : Clause := [[(-1,[23, 469]), (1,[239, 46]), (-1,[39, 246]), (-1,[29, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 4 6 0 3 5 9
def clause : Clause := [[(1,[35, 469]), (-1,[359, 46]), (-1,[59, 346]), (-1,[39, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 4 6 2 3 5 1
def clause : Clause := [[(1,[235, 146]), (-1,[135, 246]), (-1,[125, 346]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 5 1 3 4 7 9
def clause : Clause := [[(-1,[347, 159]), (1,[479, 135]), (-1,[379, 145]), (-1,[349, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 1 7 0 3 4 5
def clause : Clause := [[(-1,[34, 157]), (-1,[345, 17]), (1,[45, 137]), (-1,[35, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(-1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (1,[134, 269]), (-1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 7 9 2 5 1 8
def clause : Clause := [[(1,[125, 789]), (-1,[158, 279]), (-1,[128, 579]), (-1,[258, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 8 9 2 3 4 1
def clause : Clause := [[(-1,[234, 189]), (1,[134, 289]), (-1,[124, 389]), (-1,[123, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (4,6,8,9)
def clause : Clause := [[(-1,[468]), (1,[489]), (-1,[469]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (4,8,9) 6
def clause : Clause := [[(1,[489]), (-1,[468]), (-1,[689]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨3,1,6,8,9⟩
def clause : Clause := [[(1,[136, 389]), (-1,[138, 369]), (-1,[139, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨4,3,1,6,9⟩
def clause : Clause := [[(1,[134, 469]), (-1,[346, 149]), (-1,[349, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨7,0,2,3,9⟩
def clause : Clause := [[(1,[27, 379]), (-1,[37, 279]), (-1,[79, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨9,0,2,6,7⟩
def clause : Clause := [[(1,[29, 679]), (-1,[69, 279]), (-1,[79, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨9,0,2,7,8⟩
def clause : Clause := [[(1,[29, 789]), (-1,[79, 289]), (-1,[89, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 3 1 2 4 8 9
def clause : Clause := [[(-1,[248, 139]), (-1,[489, 123]), (1,[289, 134]), (-1,[249, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(-1,[34, 678]), (1,[347, 68]), (-1,[47, 368]), (-1,[37, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.supportPent (1,3,8,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨9,0,2,3,5⟩
def clause : Clause := [[(-1,[29, 359]), (1,[39, 259]), (-1,[59, 239])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 0 9 2 3 1 7
def clause : Clause := [[(-1,[123, 79]), (-1,[137, 29]), (1,[127, 39]), (-1,[237, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 2 4 3 6 8 9
def clause : Clause := [[(-1,[368, 249]), (-1,[689, 234]), (-1,[389, 246]), (1,[369, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 2 7 0 3 4 9
def clause : Clause := [[(-1,[34, 279]), (-1,[349, 27]), (-1,[49, 237]), (1,[39, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 6 8 2 3 4 7
def clause : Clause := [[(-1,[234, 678]), (1,[347, 268]), (-1,[247, 368]), (-1,[237, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 6 8 2 4 1 9
def clause : Clause := [[(-1,[124, 689]), (-1,[149, 268]), (-1,[129, 468]), (1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨2,0,3,8,9⟩
def clause : Clause := [[(-1,[23, 289]), (1,[28, 239]), (-1,[29, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨3,2,1,8,9⟩
def clause : Clause := [[(-1,[123, 389]), (-1,[238, 139]), (1,[239, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨1,2,3,4,8⟩
def clause : Clause := [[(-1,[123, 148]), (-1,[124, 138]), (1,[128, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 0 9 2 3 4 1
def clause : Clause := [[(-1,[234, 19]), (-1,[134, 29]), (1,[124, 39]), (-1,[123, 49])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 2 8 0 3 6 9
def clause : Clause := [[(1,[36, 289]), (-1,[369, 28]), (-1,[69, 238]), (-1,[39, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(1,[347]), (-1,[379]), (-1,[349]), (1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C116

namespace C117
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (1,[136, 469]), (-1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(-1,[347, 157]), (-1,[357, 147]), (1,[137, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨9,0,3,6,8⟩
def clause : Clause := [[(-1,[39, 689]), (-1,[69, 389]), (1,[89, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 2 6 3 4 1 7
def clause : Clause := [[(1,[134, 267]), (-1,[147, 236]), (-1,[137, 246]), (-1,[347, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [[(1,[134, 269]), (-1,[149, 236]), (-1,[139, 246]), (-1,[349, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 3 4 2 6 7 8
def clause : Clause := [[(-1,[267, 348]), (-1,[678, 234]), (-1,[278, 346]), (1,[268, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 3 1 2 6 8 9
def clause : Clause := [[(-1,[268, 139]), (-1,[689, 123]), (1,[289, 136]), (-1,[269, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 4 1 0 3 8 9
def clause : Clause := [[(-1,[38, 149]), (-1,[389, 14]), (1,[89, 134]), (-1,[39, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 4 6 2 3 1 9
def clause : Clause := [[(-1,[123, 469]), (-1,[139, 246]), (-1,[129, 346]), (1,[239, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 5 1 2 4 8 9
def clause : Clause := [[(-1,[248, 159]), (-1,[489, 125]), (-1,[289, 145]), (1,[249, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨3,2,4,6,7⟩
def clause : Clause := [[(-1,[234, 367]), (1,[236, 347]), (-1,[237, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨3,2,1,6,9⟩
def clause : Clause := [[(-1,[123, 369]), (-1,[236, 139]), (1,[239, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨3,2,6,7,8⟩
def clause : Clause := [[(1,[236, 378]), (-1,[237, 368]), (-1,[238, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (-1,[124, 347]), (1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨7,2,3,4,8⟩
def clause : Clause := [[(-1,[237, 478]), (-1,[247, 378]), (1,[278, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 2 9 3 5 1 7
def clause : Clause := [[(-1,[135, 279]), (-1,[157, 239]), (-1,[137, 259]), (1,[357, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (4,5,1,8) [6, 7] true (by decide +kernel),
    signed_clause hs C38.terms (by simpa [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C39.terms (by simpa [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C40.terms (by
      have h := p.upper_area.1
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 1 4 8 3 false (38/125) (66/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,1,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 7 4 8 3 false (38/125) (66/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,7,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,7,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (7,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (7,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 1 4 8 3 false (339/500) (66/125) (38/125) (22801/10000) (by decide +kernel) (by norm_num)
      (square_floor hs (2,1,4) false (339/500) (460123/1000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (2,1,4) false (460123/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 2 1 4 true
              [(-1,[1, 3]), (-1,[5]), (1,[1, 5])] ((-460123/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (1,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 4 3 2 7 9 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,3,2) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,7) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,7,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,3,8,6,9) true (by decide +kernel) (by decide +kernel),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    signed_clause hs C116.terms (by
      have h := p.upper_area.2
      norm_num [C116.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [29, 69, 59], ⟨27, false, (387433/1000000)⟩⟩, ⟨.polynomial 1, [78, 70, 50], ⟨39, true, (308229/1000000)⟩⟩, ⟨.polynomial 2, [84, 76, 83, 80, 32], ⟨13, true, (54497/500000)⟩⟩, ⟨.polynomial 3, [85, 75, 83, 81, 28], ⟨25, true, (25939/125000)⟩⟩, ⟨.polynomial 4, [86, 68, 85, 71, 35], ⟨123, true, (4981/50000)⟩⟩, ⟨.polynomial 5, [87, 63, 83, 72, 33], ⟨235, true, (6023/31250)⟩⟩, ⟨.polynomial 6, [70, 62, 69, 63, 25], ⟨146, true, (129673/1000000)⟩⟩, ⟨.polynomial 7, [71, 47, 69, 50, 10], ⟨249, true, (136931/500000)⟩⟩]
def state0 : List Endpoint := [⟨249, true, (136931/500000)⟩, ⟨146, true, (129673/1000000)⟩, ⟨235, true, (6023/31250)⟩, ⟨123, true, (4981/50000)⟩, ⟨25, true, (25939/125000)⟩, ⟨13, true, (54497/500000)⟩, ⟨39, true, (308229/1000000)⟩, ⟨27, false, (387433/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [86, 55, 82, 66, 15], ⟨45, true, (41583/200000)⟩⟩, ⟨.polynomial 9, [90, 56, 83, 73, 22], ⟨14, true, (91931/500000)⟩⟩, ⟨.polynomial 10, [74, 49, 71, 54, 15], ⟨127, true, (13273/100000)⟩⟩, ⟨.polynomial 11, [68, 50, 64, 55, 16], ⟨137, true, (170503/1000000)⟩⟩, ⟨.polynomial 12, [92, 57, 84, 4, 35], ⟨259, true, (3831/31250)⟩⟩, ⟨.polynomial 13, [85, 53, 81, 58, 36], ⟨589, true, (31077/250000)⟩⟩, ⟨.polynomial 14, [72, 74, 61, 80, 67, 76, 23], ⟨258, true, (216421/1000000)⟩⟩, ⟨.polynomial 15, [62, 74, 54, 7, 59, 2, 27], ⟨457, true, (27669/250000)⟩⟩]
def state1 : List Endpoint := [⟨457, true, (27669/250000)⟩, ⟨258, true, (216421/1000000)⟩, ⟨589, true, (31077/250000)⟩, ⟨259, true, (3831/31250)⟩, ⟨137, true, (170503/1000000)⟩, ⟨127, true, (13273/100000)⟩, ⟨14, true, (91931/500000)⟩, ⟨45, true, (41583/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [49, 73, 50, 72, 52, 70, 24], ⟨168, true, (22917/200000)⟩⟩, ⟨.polynomial 17, [76, 7, 86, 81, 97, 61, 19], ⟨27, true, (79497/500000)⟩⟩, ⟨.polynomial 18, [55, 82, 77, 65, 5, 62, 20], ⟨257, true, (3711/25000)⟩⟩, ⟨.polynomial 19, [70, 62, 52, 76, 67, 12, 22], ⟨369, true, (107303/1000000)⟩⟩, ⟨.polynomial 20, [102, 66, 98, 83, 16, 76, 38], ⟨46, true, (51267/500000)⟩⟩, ⟨.polynomial 21, [99, 65, 95, 76, 18, 5, 28], ⟨47, true, (39693/250000)⟩⟩, ⟨.polynomial 22, [101, 55, 97, 73, 20, 64, 30], ⟨68, true, (12507/125000)⟩⟩, ⟨.polynomial 23, [90, 6, 87, 74, 18, 65, 32], ⟨268, true, (19173/200000)⟩⟩]
def state2 : List Endpoint := [⟨268, true, (19173/200000)⟩, ⟨68, true, (12507/125000)⟩, ⟨47, true, (39693/250000)⟩, ⟨46, true, (51267/500000)⟩, ⟨369, true, (107303/1000000)⟩, ⟨257, true, (3711/25000)⟩, ⟨27, true, (79497/500000)⟩, ⟨168, true, (22917/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [106, 61, 18, 93, 102, 83, 54], ⟨379, true, (54951/500000)⟩⟩, ⟨.polynomial 25, [90, 60, 72, 84, 89, 62, 38], ⟨479, true, (99699/1000000)⟩⟩, ⟨.polynomial 26, [8, 95, 85], ⟨29, true, (172497/500000)⟩⟩, ⟨.polynomial 27, [6, 4, 69], ⟨48, true, (29559/100000)⟩⟩, ⟨.polynomial 28, [6, 97, 2], ⟨49, true, (351471/1000000)⟩⟩, ⟨.polynomial 29, [92, 5, 71], ⟨248, true, (56373/200000)⟩⟩, ⟨.polynomial 30, [11, 19, 69], ⟨125, true, (37417/100000)⟩⟩, ⟨.polynomial 31, [20, 90, 66], ⟨129, true, (31873/100000)⟩⟩]
def state3 : List Endpoint := [⟨129, true, (31873/100000)⟩, ⟨125, true, (37417/100000)⟩, ⟨248, true, (56373/200000)⟩, ⟨49, true, (351471/1000000)⟩, ⟨48, true, (29559/100000)⟩, ⟨29, true, (172497/500000)⟩, ⟨479, true, (99699/1000000)⟩, ⟨379, true, (54951/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [88, 12, 73], ⟨349, true, (293303/1000000)⟩⟩, ⟨.polynomial 33, [21, 8, 68], ⟨139, true, (74681/200000)⟩⟩, ⟨.polynomial 34, [18, 78, 73], ⟨145, true, (74169/250000)⟩⟩, ⟨.polynomial 35, [28, 77, 18], ⟨148, true, (168629/500000)⟩⟩, ⟨.polynomial 36, [80, 10, 71], ⟨149, true, (285699/1000000)⟩⟩, ⟨.polynomial 37, [41], ⟨158, true, (353049/1000000)⟩⟩, ⟨.polynomial 38, [105], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 39, [113], ⟨13, true, (279/1000)⟩⟩]
def state4 : List Endpoint := [⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨158, true, (353049/1000000)⟩, ⟨149, true, (285699/1000000)⟩, ⟨148, true, (168629/500000)⟩, ⟨145, true, (74169/250000)⟩, ⟨139, true, (74681/200000)⟩, ⟨349, true, (293303/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [5], ⟨134, false, (175831/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,1, false⟩, [70, 100, 110, 23, 1, 2, 47], ⟨137, false, (375693/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [71, 101, 111, 24, 13, 34], ⟨479, true, (101417/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [67, 85, 20, 22, 125, 110, 109], ⟨236, true, (23543/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [66, 83, 115, 117, 23, 90, 37], ⟨467, true, (99511/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,3, true⟩, [64, 101, 108, 1, 127, 73], ⟨36, false, (580347/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [65, 102, 109, 2, 42, 124, 37], ⟨56, true, (252979/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [66, 103, 110, 3, 15, 13, 10], ⟨169, true, (37839/125000)⟩⟩]
def state5 : List Endpoint := [⟨169, true, (37839/125000)⟩, ⟨56, true, (252979/1000000)⟩, ⟨36, false, (580347/1000000)⟩, ⟨467, true, (99511/1000000)⟩, ⟨236, true, (23543/200000)⟩, ⟨479, true, (101417/1000000)⟩, ⟨137, false, (375693/1000000)⟩, ⟨134, false, (175831/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨169, true, (37839/125000)⟩, ⟨56, true, (252979/1000000)⟩, ⟨36, false, (580347/1000000)⟩, ⟨467, true, (99511/1000000)⟩, ⟨479, true, (101417/1000000)⟩, ⟨137, false, (375693/1000000)⟩, ⟨134, false, (175831/250000)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨158, true, (353049/1000000)⟩, ⟨148, true, (168629/500000)⟩, ⟨145, true, (74169/250000)⟩, ⟨139, true, (74681/200000)⟩, ⟨349, true, (293303/1000000)⟩, ⟨125, true, (37417/100000)⟩, ⟨248, true, (56373/200000)⟩, ⟨48, true, (29559/100000)⟩, ⟨29, true, (172497/500000)⟩, ⟨379, true, (54951/500000)⟩, ⟨268, true, (19173/200000)⟩, ⟨46, true, (51267/500000)⟩, ⟨369, true, (107303/1000000)⟩, ⟨257, true, (3711/25000)⟩, ⟨27, true, (79497/500000)⟩, ⟨168, true, (22917/200000)⟩, ⟨258, true, (216421/1000000)⟩, ⟨589, true, (31077/250000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨127, true, (13273/100000)⟩, ⟨235, true, (6023/31250)⟩, ⟨27, false, (387433/1000000)⟩, ⟨158, false, (52600782937/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (10674531/31375000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (460531675513/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (75752365192783/251000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 20, 21, 23, 24, 27, 28, 29, 30, 31, 33, 34, 36, 37, 42, 47, 48, 49, 50, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 73, 74, 75, 77, 80, 81, 83, 85, 86, 87, 88, 89, 90, 92, 93, 94, 98, 99, 100, 101, 102, 104, 105, 106, 107, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 124, 126, 127, 130] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [41, 58, 76, 28, 81, 74, 13], ⟨347, true, (156011/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [42, 59, 77, 29, 80, 12, 67], ⟨457, true, (137461/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [43, 60, 78, 30, 27, 11, 28], ⟨578, true, (176881/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 6,8, true⟩, [44, 61, 79, 31, 22, 27, 60], ⟨678, true, (48503/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [40, 65, 69, 2, 94, 93, 11], ⟨37, true, (81527/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [41, 66, 70, 3, 86, 34, 13], ⟨237, true, (5739/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [42, 67, 71, 4, 84, 20], ⟨127, true, (35929/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [43, 68, 72, 5, 46, 13], ⟨347, false, (542033/1000000)⟩⟩]
def state6 : List Endpoint := [⟨347, false, (542033/1000000)⟩, ⟨127, true, (35929/250000)⟩, ⟨237, true, (5739/25000)⟩, ⟨37, true, (81527/250000)⟩, ⟨678, true, (48503/500000)⟩, ⟨578, true, (176881/1000000)⟩, ⟨457, true, (137461/1000000)⟩, ⟨347, true, (156011/500000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [44, 69, 73, 6, 43, 42], ⟨478, false, (560913/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,9, true⟩, [45, 70, 74, 7, 75, 42], ⟨479, false, (337857/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [46, 71, 75, 8, 20, 19], ⟨178, true, (118913/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [2, 7, 75, 14, 101, 6, 99], ⟨36, true, (2097/12500)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [3, 8, 76, 15, 93, 6, 92], ⟨236, true, (147809/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,1, true⟩, [45, 70, 76, 77, 87, 83, 25], ⟨136, true, (7177/40000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [46, 71, 77, 78, 13, 82, 32], ⟨367, true, (15561/125000)⟩⟩, ⟨.polynomial 41, [22, 68], ⟨18, true, (89717/500000)⟩⟩]
def state7 : List Endpoint := [⟨18, true, (89717/500000)⟩, ⟨367, true, (15561/125000)⟩, ⟨136, true, (7177/40000)⟩, ⟨236, true, (147809/1000000)⟩, ⟨36, true, (2097/12500)⟩, ⟨178, true, (118913/1000000)⟩, ⟨479, false, (337857/1000000)⟩, ⟨478, false, (560913/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 42, [11, 69], ⟨78, true, (209731/1000000)⟩⟩, ⟨.polynomial 43, [25, 63], ⟨128, true, (237369/1000000)⟩⟩, ⟨.polynomial 44, [10, 8], ⟨349, false, (183567/250000)⟩⟩, ⟨.polynomial 45, [7, 39, 92], ⟨34, true, (181647/500000)⟩⟩, ⟨.polynomial 1, [15, 102, 38], ⟨39, true, (52901/100000)⟩⟩, ⟨.polynomial 46, [4, 103, 77], ⟨89, true, (395731/1000000)⟩⟩, ⟨.polynomial 47, [9, 99, 95], ⟨234, true, (333809/1000000)⟩⟩, ⟨.polynomial 48, [45, 16, 84], ⟨125, true, (96289/250000)⟩⟩]
def state8 : List Endpoint := [⟨125, true, (96289/250000)⟩, ⟨234, true, (333809/1000000)⟩, ⟨89, true, (395731/1000000)⟩, ⟨39, true, (52901/100000)⟩, ⟨34, true, (181647/500000)⟩, ⟨349, false, (183567/250000)⟩, ⟨128, true, (237369/1000000)⟩, ⟨78, true, (209731/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 49, [97, 9, 27], ⟨347, true, (316999/1000000)⟩⟩, ⟨.polynomial 50, [23, 90, 86], ⟨145, true, (323461/1000000)⟩⟩, ⟨.polynomial 51, [91, 30, 84], ⟨149, true, (287417/1000000)⟩⟩, ⟨.polynomial 52, [30, 91, 23], ⟨478, true, (289517/1000000)⟩⟩, ⟨.polynomial 53, [89, 25, 17], ⟨158, true, (194397/500000)⟩⟩, ⟨.polynomial 54, [18, 87, 85], ⟨189, true, (304913/1000000)⟩⟩, ⟨.polynomial 3, [121, 115, 47, 119, 82], ⟨25, true, (49853/200000)⟩⟩, ⟨.polynomial 55, [119, 52, 10, 100, 33], ⟨389, true, (6373/62500)⟩⟩]
def state9 : List Endpoint := [⟨389, true, (6373/62500)⟩, ⟨25, true, (49853/200000)⟩, ⟨189, true, (304913/1000000)⟩, ⟨158, true, (194397/500000)⟩, ⟨478, true, (289517/1000000)⟩, ⟨149, true, (287417/1000000)⟩, ⟨145, true, (323461/1000000)⟩, ⟨347, true, (316999/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨389, true, (6373/62500)⟩, ⟨25, true, (49853/200000)⟩, ⟨189, true, (304913/1000000)⟩, ⟨158, true, (194397/500000)⟩, ⟨478, true, (289517/1000000)⟩, ⟨149, true, (287417/1000000)⟩, ⟨145, true, (323461/1000000)⟩, ⟨347, true, (316999/1000000)⟩, ⟨125, true, (96289/250000)⟩, ⟨234, true, (333809/1000000)⟩, ⟨89, true, (395731/1000000)⟩, ⟨39, true, (52901/100000)⟩, ⟨34, true, (181647/500000)⟩, ⟨349, false, (183567/250000)⟩, ⟨128, true, (237369/1000000)⟩, ⟨18, true, (89717/500000)⟩, ⟨136, true, (7177/40000)⟩, ⟨236, true, (147809/1000000)⟩, ⟨36, true, (2097/12500)⟩, ⟨479, false, (337857/1000000)⟩, ⟨478, false, (560913/1000000)⟩, ⟨237, true, (5739/25000)⟩, ⟨37, true, (81527/250000)⟩, ⟨578, true, (176881/1000000)⟩, ⟨457, true, (137461/1000000)⟩, ⟨169, true, (37839/125000)⟩, ⟨56, true, (252979/1000000)⟩, ⟨137, false, (375693/1000000)⟩, ⟨134, false, (175831/250000)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨148, true, (168629/500000)⟩, ⟨139, true, (74681/200000)⟩, ⟨349, true, (293303/1000000)⟩, ⟨248, true, (56373/200000)⟩, ⟨48, true, (29559/100000)⟩, ⟨29, true, (172497/500000)⟩, ⟨27, true, (79497/500000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨27, false, (387433/1000000)⟩, ⟨158, false, (52600782937/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 22, 23, 26, 27, 29, 30, 32, 33, 37, 38, 39, 40, 42, 44, 45, 47, 48, 49, 55, 59, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 103, 104, 105, 106, 107, 108, 109, 110, 112, 114, 115, 116, 117, 118, 119, 120, 121, 123] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 56, [9, 74, 30, 78, 28], ⟨235, true, (300383/1000000)⟩⟩, ⟨.polynomial 57, [31, 76, 83, 78, 56], ⟨138, true, (2083/20000)⟩⟩, ⟨.polynomial 58, [11, 34, 32, 35, 30], ⟨239, true, (293573/1000000)⟩⟩, ⟨.polynomial 59, [12, 9, 84, 81, 31], ⟨245, true, (117159/500000)⟩⟩, ⟨.polynomial 60, [13, 9, 85, 37, 32], ⟨249, true, (65659/200000)⟩⟩, ⟨.polynomial 61, [34, 11, 93, 82, 51], ⟨14, true, (9977/40000)⟩⟩, ⟨.polynomial 10, [87, 72, 14, 76, 50], ⟨127, true, (18201/125000)⟩⟩, ⟨.polynomial 62, [77, 10, 38, 73, 51], ⟨178, true, (12507/100000)⟩⟩]
def state10 : List Endpoint := [⟨178, true, (12507/100000)⟩, ⟨127, true, (18201/125000)⟩, ⟨14, true, (9977/40000)⟩, ⟨249, true, (65659/200000)⟩, ⟨245, true, (117159/500000)⟩, ⟨239, true, (293573/1000000)⟩, ⟨138, true, (2083/20000)⟩, ⟨235, true, (300383/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 63, [19, 87, 91, 5, 69], ⟨379, true, (133407/1000000)⟩⟩, ⟨.polynomial 64, [20, 80, 95, 42, 67], ⟨359, true, (19617/125000)⟩⟩, ⟨.polynomial 13, [96, 77, 20, 81, 68], ⟨589, true, (137311/1000000)⟩⟩, ⟨.polynomial 65, [84, 97, 73, 101, 11, 37, 68], ⟨369, true, (57617/500000)⟩⟩, ⟨.polynomial 66, [90, 97, 18, 34, 89, 99, 58], ⟨47, true, (2848/15625)⟩⟩, ⟨.polynomial 67, [91, 97, 19, 24, 90, 99, 59], ⟨49, true, (354793/1000000)⟩⟩, ⟨.polynomial 68, [104, 93, 4, 51, 100, 35, 73], ⟨257, true, (165147/1000000)⟩⟩, ⟨.polynomial 14, [93, 29, 21, 97, 89, 49, 43], ⟨258, true, (11869/40000)⟩⟩]
def state11 : List Endpoint := [⟨258, true, (11869/40000)⟩, ⟨257, true, (165147/1000000)⟩, ⟨49, true, (354793/1000000)⟩, ⟨47, true, (2848/15625)⟩, ⟨369, true, (57617/500000)⟩, ⟨589, true, (137311/1000000)⟩, ⟨359, true, (19617/125000)⟩, ⟨379, true, (133407/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 16, [78, 93, 18, 92, 41, 91, 29], ⟨168, true, (135237/1000000)⟩⟩, ⟨.polynomial 69, [4, 15, 21, 46, 52, 55, 45], ⟨78, true, (213497/1000000)⟩⟩, ⟨.polynomial 17, [97, 12, 101, 99, 54, 88, 59], ⟨27, true, (22707/125000)⟩⟩, ⟨.polynomial 70, [110, 87, 30, 99, 55, 95, 72], ⟨46, true, (14929/125000)⟩⟩, ⟨.polynomial 71, [10, 0, 106, 96, 31, 92, 80], ⟨469, true, (107117/1000000)⟩⟩, ⟨.polynomial 72, [95, 101, 29, 97, 51, 93, 75], ⟨146, true, (147447/1000000)⟩⟩, ⟨.polynomial 21, [112, 92, 110, 29, 51, 46, 68], ⟨47, true, (200861/1000000)⟩⟩, ⟨.polynomial 73, [30, 88, 14, 29, 56, 89, 69], ⟨479, true, (28497/250000)⟩⟩]
def state12 : List Endpoint := [⟨479, true, (28497/250000)⟩, ⟨47, true, (200861/1000000)⟩, ⟨146, true, (147447/1000000)⟩, ⟨469, true, (107117/1000000)⟩, ⟨46, true, (14929/125000)⟩, ⟨27, true, (22707/125000)⟩, ⟨78, true, (213497/1000000)⟩, ⟨168, true, (135237/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 74, [36, 90, 102, 109, 114, 94, 51], ⟨45, true, (251619/1000000)⟩⟩, ⟨.polynomial 22, [37, 87, 11, 98, 36, 94, 38], ⟨68, true, (157953/1000000)⟩⟩, ⟨.polynomial 23, [35, 9, 107, 99, 56, 95, 54], ⟨268, true, (161919/1000000)⟩⟩, ⟨.polynomial 75, [104, 89, 32, 100, 59, 96, 40], ⟨168, true, (5679/40000)⟩⟩, ⟨.polynomial 76, [37, 53, 109, 16, 58, 7, 56], ⟨269, true, (261551/1000000)⟩⟩, ⟨.polynomial 77, [32, 108, 43, 93, 13, 92, 79], ⟨789, true, (51129/500000)⟩⟩, ⟨.polynomial 78, [39, 32, 111, 30, 60, 97, 58], ⟨289, true, (322101/1000000)⟩⟩, ⟨.polynomial 26, [12, 114, 110], ⟨29, true, (45957/125000)⟩⟩]
def state13 : List Endpoint := [⟨29, true, (45957/125000)⟩, ⟨289, true, (322101/1000000)⟩, ⟨789, true, (51129/500000)⟩, ⟨269, true, (261551/1000000)⟩, ⟨168, true, (5679/40000)⟩, ⟨268, true, (161919/1000000)⟩, ⟨68, true, (157953/1000000)⟩, ⟨45, true, (251619/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨29, true, (45957/125000)⟩, ⟨289, true, (322101/1000000)⟩, ⟨789, true, (51129/500000)⟩, ⟨269, true, (261551/1000000)⟩, ⟨168, true, (5679/40000)⟩, ⟨268, true, (161919/1000000)⟩, ⟨68, true, (157953/1000000)⟩, ⟨45, true, (251619/1000000)⟩, ⟨479, true, (28497/250000)⟩, ⟨47, true, (200861/1000000)⟩, ⟨146, true, (147447/1000000)⟩, ⟨469, true, (107117/1000000)⟩, ⟨46, true, (14929/125000)⟩, ⟨27, true, (22707/125000)⟩, ⟨78, true, (213497/1000000)⟩, ⟨258, true, (11869/40000)⟩, ⟨257, true, (165147/1000000)⟩, ⟨369, true, (57617/500000)⟩, ⟨589, true, (137311/1000000)⟩, ⟨379, true, (133407/1000000)⟩, ⟨178, true, (12507/100000)⟩, ⟨127, true, (18201/125000)⟩, ⟨249, true, (65659/200000)⟩, ⟨245, true, (117159/500000)⟩, ⟨239, true, (293573/1000000)⟩, ⟨235, true, (300383/1000000)⟩, ⟨25, true, (49853/200000)⟩, ⟨145, true, (323461/1000000)⟩, ⟨234, true, (333809/1000000)⟩, ⟨18, true, (89717/500000)⟩, ⟨136, true, (7177/40000)⟩, ⟨236, true, (147809/1000000)⟩, ⟨36, true, (2097/12500)⟩, ⟨479, false, (337857/1000000)⟩, ⟨478, false, (560913/1000000)⟩, ⟨37, true, (81527/250000)⟩, ⟨578, true, (176881/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨27, false, (387433/1000000)⟩, ⟨158, false, (52600782937/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 21, 23, 24, 25, 27, 28, 29, 31, 33, 38, 41, 47, 48, 49, 50, 51, 52, 54, 55, 61, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 79, [32, 12, 72], ⟨34, true, (11881/31250)⟩⟩, ⟨.polynomial 80, [36, 80, 20], ⟨39, true, (110503/200000)⟩⟩, ⟨.polynomial 27, [14, 8, 67], ⟨48, true, (74077/200000)⟩⟩, ⟨.polynomial 28, [12, 82, 11], ⟨49, true, (407849/1000000)⟩⟩, ⟨.polynomial 81, [18, 83, 6], ⟨89, true, (81751/200000)⟩⟩, ⟨.polynomial 29, [81, 10, 70], ⟨248, true, (347919/1000000)⟩⟩, ⟨.polynomial 30, [22, 27, 70], ⟨125, true, (80751/200000)⟩⟩, ⟨.polynomial 31, [28, 82, 69], ⟨129, true, (41451/125000)⟩⟩]
def state14 : List Endpoint := [⟨129, true, (41451/125000)⟩, ⟨125, true, (80751/200000)⟩, ⟨248, true, (347919/1000000)⟩, ⟨89, true, (81751/200000)⟩, ⟨49, true, (407849/1000000)⟩, ⟨48, true, (74077/200000)⟩, ⟨39, true, (110503/200000)⟩, ⟨34, true, (11881/31250)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 32, [80, 25, 19], ⟨349, true, (315351/1000000)⟩⟩, ⟨.polynomial 33, [47, 28, 71], ⟨139, true, (39691/100000)⟩⟩, ⟨.polynomial 35, [20, 75, 14], ⟨148, true, (191211/500000)⟩⟩, ⟨.polynomial 36, [77, 19, 73], ⟨149, true, (74997/250000)⟩⟩, ⟨.polynomial 82, [77, 23, 73], ⟨489, true, (293117/1000000)⟩⟩, ⟨.polynomial 83, [77, 49, 33], ⟨158, true, (394951/1000000)⟩⟩, ⟨.polynomial 38, [42], ⟨123, true, (333809/1000000)⟩⟩, ⟨.polynomial 40, [42], ⟨134, false, (676539/1000000)⟩⟩]
def state15 : List Endpoint := [⟨134, false, (676539/1000000)⟩, ⟨123, true, (333809/1000000)⟩, ⟨158, true, (394951/1000000)⟩, ⟨489, true, (293117/1000000)⟩, ⟨149, true, (74997/250000)⟩, ⟨148, true, (191211/500000)⟩, ⟨139, true, (39691/100000)⟩, ⟨349, true, (315351/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [76, 91, 95, 29, 14, 40], ⟨379, true, (137219/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [77, 92, 96, 30, 13, 39], ⟨479, true, (29847/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [78, 93, 97, 31, 24, 23, 79], ⟨678, true, (114711/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [79, 94, 98, 32, 14, 20], ⟨789, true, (118531/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [74, 92, 96, 51, 46, 105, 27], ⟨56, true, (36163/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [75, 93, 97, 52, 34, 56, 30], ⟨67, true, (25789/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [76, 94, 98, 53, 14, 12, 10], ⟨169, true, (318101/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 7,9, true⟩, [77, 95, 99, 54, 98, 6, 5], ⟨679, true, (5257/50000)⟩⟩]
def state16 : List Endpoint := [⟨679, true, (5257/50000)⟩, ⟨169, true, (318101/1000000)⟩, ⟨67, true, (25789/125000)⟩, ⟨56, true, (36163/125000)⟩, ⟨789, true, (118531/1000000)⟩, ⟨678, true, (114711/1000000)⟩, ⟨479, true, (29847/250000)⟩, ⟨379, true, (137219/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [73, 86, 99, 45, 52, 97, 15], ⟨347, true, (342097/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [74, 87, 100, 46, 48, 52, 92], ⟨457, true, (153917/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,6, true⟩, [75, 88, 101, 47, 102, 36, 37], ⟨467, true, (105543/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [76, 89, 102, 48, 21, 16, 14], ⟨478, true, (316729/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [77, 90, 103, 49, 43, 14, 46], ⟨578, true, (205647/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [13, 39, 59, 101, 13], ⟨136, false, (109023/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [14, 40, 60, 102, 21, 18], ⟨469, true, (54983/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [15, 41, 61, 103, 76, 72], ⟨169, false, (69417/125000)⟩⟩]
def state17 : List Endpoint := [⟨169, false, (69417/125000)⟩, ⟨469, true, (54983/500000)⟩, ⟨136, false, (109023/250000)⟩, ⟨578, true, (205647/1000000)⟩, ⟨478, true, (316729/1000000)⟩, ⟨467, true, (105543/1000000)⟩, ⟨457, true, (153917/1000000)⟩, ⟨347, true, (342097/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [76, 96, 98, 6, 60, 57, 17], ⟨237, true, (31567/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [77, 97, 99, 7, 110, 26], ⟨127, true, (37203/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [78, 98, 100, 8, 81, 18], ⟨347, false, (131119/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [79, 99, 101, 9, 24, 21], ⟨178, true, (133911/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [77, 98, 18, 102, 35, 73, 34], ⟨37, true, (343547/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [78, 99, 19, 103, 34, 66, 32], ⟨78, true, (25183/100000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [72, 19, 103, 11, 37, 1, 122], ⟨36, true, (193273/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [73, 20, 104, 12, 67, 6, 117], ⟨236, true, (89583/500000)⟩⟩]
def state18 : List Endpoint := [⟨236, true, (89583/500000)⟩, ⟨36, true, (193273/1000000)⟩, ⟨78, true, (25183/100000)⟩, ⟨37, true, (343547/1000000)⟩, ⟨178, true, (133911/1000000)⟩, ⟨347, false, (131119/250000)⟩, ⟨127, true, (37203/250000)⟩, ⟨237, true, (31567/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨236, true, (89583/500000)⟩, ⟨36, true, (193273/1000000)⟩, ⟨78, true, (25183/100000)⟩, ⟨37, true, (343547/1000000)⟩, ⟨178, true, (133911/1000000)⟩, ⟨347, false, (131119/250000)⟩, ⟨127, true, (37203/250000)⟩, ⟨237, true, (31567/100000)⟩, ⟨169, false, (69417/125000)⟩, ⟨469, true, (54983/500000)⟩, ⟨136, false, (109023/250000)⟩, ⟨578, true, (205647/1000000)⟩, ⟨478, true, (316729/1000000)⟩, ⟨457, true, (153917/1000000)⟩, ⟨347, true, (342097/1000000)⟩, ⟨679, true, (5257/50000)⟩, ⟨169, true, (318101/1000000)⟩, ⟨67, true, (25789/125000)⟩, ⟨56, true, (36163/125000)⟩, ⟨789, true, (118531/1000000)⟩, ⟨678, true, (114711/1000000)⟩, ⟨479, true, (29847/250000)⟩, ⟨379, true, (137219/1000000)⟩, ⟨134, false, (676539/1000000)⟩, ⟨123, true, (333809/1000000)⟩, ⟨148, true, (191211/500000)⟩, ⟨248, true, (347919/1000000)⟩, ⟨48, true, (74077/200000)⟩, ⟨29, true, (45957/125000)⟩, ⟨289, true, (322101/1000000)⟩, ⟨269, true, (261551/1000000)⟩, ⟨47, true, (200861/1000000)⟩, ⟨146, true, (147447/1000000)⟩, ⟨46, true, (14929/125000)⟩, ⟨27, true, (22707/125000)⟩, ⟨257, true, (165147/1000000)⟩, ⟨369, true, (57617/500000)⟩, ⟨479, false, (337857/1000000)⟩, ⟨478, false, (560913/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨27, false, (387433/1000000)⟩, ⟨158, false, (52600782937/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 34, 37, 40, 41, 43, 49, 50, 52, 53, 56, 57, 73, 74, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 44, [5, 37], ⟨349, false, (177621/250000)⟩⟩, ⟨.polynomial 45, [2, 34, 75], ⟨34, true, (81141/200000)⟩⟩, ⟨.polynomial 1, [5, 83, 24], ⟨39, true, (286883/500000)⟩⟩, ⟨.polynomial 84, [20, 84, 18], ⟨69, true, (101113/250000)⟩⟩, ⟨.polynomial 46, [6, 85, 23], ⟨89, true, (463361/1000000)⟩⟩, ⟨.polynomial 47, [5, 83, 79], ⟨234, true, (182583/500000)⟩⟩, ⟨.polynomial 48, [41, 12, 72], ⟨125, true, (406959/1000000)⟩⟩, ⟨.polynomial 85, [81, 43, 16], ⟨349, true, (1591/5000)⟩⟩]
def state19 : List Endpoint := [⟨349, true, (1591/5000)⟩, ⟨125, true, (406959/1000000)⟩, ⟨234, true, (182583/500000)⟩, ⟨89, true, (463361/1000000)⟩, ⟨69, true, (101113/250000)⟩, ⟨39, true, (286883/500000)⟩, ⟨34, true, (81141/200000)⟩, ⟨349, false, (177621/250000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 86, [48, 30, 72], ⟨139, true, (200361/500000)⟩⟩, ⟨.polynomial 50, [22, 77, 75], ⟨145, true, (339917/1000000)⟩⟩, ⟨.polynomial 51, [78, 31, 74], ⟨149, true, (76347/250000)⟩⟩, ⟨.polynomial 87, [78, 20, 74], ⟨489, true, (147983/500000)⟩⟩, ⟨.polynomial 53, [78, 23, 16], ⟨158, true, (216279/500000)⟩⟩, ⟨.polynomial 54, [17, 77, 32], ⟨189, true, (172721/500000)⟩⟩, ⟨.polynomial 57, [38, 87, 94, 89, 70], ⟨138, true, (55937/500000)⟩⟩, ⟨.polynomial 58, [9, 6, 39, 7, 38], ⟨239, true, (186647/500000)⟩⟩]
def state20 : List Endpoint := [⟨239, true, (186647/500000)⟩, ⟨138, true, (55937/500000)⟩, ⟨189, true, (172721/500000)⟩, ⟨158, true, (216279/500000)⟩, ⟨489, true, (147983/500000)⟩, ⟨149, true, (76347/250000)⟩, ⟨145, true, (339917/1000000)⟩, ⟨139, true, (200361/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 88, [1, 52, 7, 87, 26], ⟨389, true, (57509/500000)⟩⟩, ⟨.polynomial 59, [11, 7, 96, 93, 40], ⟨245, true, (26747/100000)⟩⟩, ⟨.polynomial 60, [12, 7, 97, 10, 41], ⟨249, true, (190623/500000)⟩⟩, ⟨.polynomial 89, [93, 8, 11, 51, 42], ⟨469, true, (111329/1000000)⟩⟩, ⟨.polynomial 61, [59, 10, 105, 95, 68], ⟨14, true, (254663/1000000)⟩⟩, ⟨.polynomial 10, [100, 87, 14, 89, 67], ⟨127, true, (37341/250000)⟩⟩, ⟨.polynomial 62, [90, 9, 47, 88, 68], ⟨178, true, (140389/1000000)⟩⟩, ⟨.polynomial 90, [26, 100, 104, 30, 64], ⟨379, true, (158239/1000000)⟩⟩]
def state21 : List Endpoint := [⟨379, true, (158239/1000000)⟩, ⟨178, true, (140389/1000000)⟩, ⟨127, true, (37341/250000)⟩, ⟨14, true, (254663/1000000)⟩, ⟨469, true, (111329/1000000)⟩, ⟨249, true, (190623/500000)⟩, ⟨245, true, (26747/100000)⟩, ⟨389, true, (57509/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 91, [20, 101, 105, 54, 86], ⟨679, true, (108013/1000000)⟩⟩, ⟨.polynomial 92, [106, 54, 20, 102, 87], ⟨789, true, (127387/1000000)⟩⟩, ⟨.polynomial 64, [23, 95, 109, 18, 85], ⟨359, true, (170241/1000000)⟩⟩, ⟨.polynomial 65, [98, 110, 90, 114, 10, 45, 85], ⟨369, true, (123767/1000000)⟩⟩, ⟨.polynomial 68, [115, 105, 1, 62, 111, 35, 88], ⟨257, true, (10049/50000)⟩⟩, ⟨.polynomial 16, [92, 104, 15, 103, 45, 102, 28], ⟨168, true, (36771/250000)⟩⟩, ⟨.polynomial 69, [61, 15, 42, 69, 57, 70, 53], ⟨78, true, (32147/125000)⟩⟩, ⟨.polynomial 93, [57, 22, 19, 55, 12, 16, 54], ⟨289, true, (415151/1000000)⟩⟩]
def state22 : List Endpoint := [⟨289, true, (415151/1000000)⟩, ⟨78, true, (32147/125000)⟩, ⟨168, true, (36771/250000)⟩, ⟨257, true, (10049/50000)⟩, ⟨369, true, (123767/1000000)⟩, ⟨359, true, (170241/1000000)⟩, ⟨789, true, (127387/1000000)⟩, ⟨679, true, (108013/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 17, [109, 11, 113, 111, 60, 100, 75], ⟨27, true, (186463/1000000)⟩⟩, ⟨.polynomial 70, [121, 13, 30, 111, 61, 107, 87], ⟨46, true, (130023/1000000)⟩⟩, ⟨.polynomial 71, [7, 0, 117, 108, 31, 104, 95], ⟨469, true, (14467/125000)⟩⟩, ⟨.polynomial 72, [107, 113, 28, 109, 59, 105, 90], ⟨146, true, (156909/1000000)⟩⟩, ⟨.polynomial 21, [123, 104, 121, 50, 75, 49, 84], ⟨47, true, (26761/125000)⟩⟩, ⟨.polynomial 73, [51, 102, 13, 27, 29, 103, 85], ⟨479, true, (131427/1000000)⟩⟩, ⟨.polynomial 94, [36, 58, 1, 109, 41, 105, 43], ⟨68, true, (187613/1000000)⟩⟩, ⟨.polynomial 23, [33, 9, 118, 110, 63, 106, 62], ⟨268, true, (94263/500000)⟩⟩]
def state23 : List Endpoint := [⟨268, true, (94263/500000)⟩, ⟨68, true, (187613/1000000)⟩, ⟨479, true, (131427/1000000)⟩, ⟨47, true, (26761/125000)⟩, ⟨146, true, (156909/1000000)⟩, ⟨469, true, (14467/125000)⟩, ⟨46, true, (130023/1000000)⟩, ⟨27, true, (186463/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨268, true, (94263/500000)⟩, ⟨68, true, (187613/1000000)⟩, ⟨479, true, (131427/1000000)⟩, ⟨47, true, (26761/125000)⟩, ⟨146, true, (156909/1000000)⟩, ⟨469, true, (14467/125000)⟩, ⟨46, true, (130023/1000000)⟩, ⟨27, true, (186463/1000000)⟩, ⟨289, true, (415151/1000000)⟩, ⟨78, true, (32147/125000)⟩, ⟨257, true, (10049/50000)⟩, ⟨369, true, (123767/1000000)⟩, ⟨359, true, (170241/1000000)⟩, ⟨789, true, (127387/1000000)⟩, ⟨679, true, (108013/1000000)⟩, ⟨379, true, (158239/1000000)⟩, ⟨178, true, (140389/1000000)⟩, ⟨127, true, (37341/250000)⟩, ⟨249, true, (190623/500000)⟩, ⟨245, true, (26747/100000)⟩, ⟨239, true, (186647/500000)⟩, ⟨149, true, (76347/250000)⟩, ⟨145, true, (339917/1000000)⟩, ⟨139, true, (200361/500000)⟩, ⟨234, true, (182583/500000)⟩, ⟨349, false, (177621/250000)⟩, ⟨236, true, (89583/500000)⟩, ⟨36, true, (193273/1000000)⟩, ⟨37, true, (343547/1000000)⟩, ⟨169, false, (69417/125000)⟩, ⟨578, true, (205647/1000000)⟩, ⟨169, true, (318101/1000000)⟩, ⟨67, true, (25789/125000)⟩, ⟨134, false, (676539/1000000)⟩, ⟨123, true, (333809/1000000)⟩, ⟨479, false, (337857/1000000)⟩, ⟨478, false, (560913/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨27, false, (387433/1000000)⟩, ⟨158, false, (52600782937/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 24, 29, 30, 31, 34, 39, 40, 41, 43, 48, 51, 56, 57, 63, 64, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 75, [71, 59, 21, 67, 23, 63, 25], ⟨168, true, (9541/62500)⟩⟩, ⟨.polynomial 76, [25, 32, 76, 12, 35, 6, 34], ⟨269, true, (312977/1000000)⟩⟩, ⟨.polynomial 26, [9, 79, 75], ⟨29, true, (372463/1000000)⟩⟩, ⟨.polynomial 79, [30, 9, 73], ⟨34, true, (52037/125000)⟩⟩, ⟨.polynomial 80, [32, 81, 19], ⟨39, true, (297393/500000)⟩⟩, ⟨.polynomial 28, [8, 82, 7], ⟨49, true, (87703/200000)⟩⟩, ⟨.polynomial 95, [38, 83, 20], ⟨69, true, (16293/40000)⟩⟩, ⟨.polynomial 81, [16, 84, 20], ⟨89, true, (477563/1000000)⟩⟩]
def state24 : List Endpoint := [⟨89, true, (477563/1000000)⟩, ⟨69, true, (16293/40000)⟩, ⟨49, true, (87703/200000)⟩, ⟨39, true, (297393/500000)⟩, ⟨34, true, (52037/125000)⟩, ⟨29, true, (372463/1000000)⟩, ⟨269, true, (312977/1000000)⟩, ⟨168, true, (9541/62500)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 30, [18, 25, 70], ⟨125, true, (27709/62500)⟩⟩, ⟨.polynomial 31, [26, 82, 69], ⟨129, true, (83841/250000)⟩⟩, ⟨.polynomial 32, [80, 21, 15], ⟨349, true, (332503/1000000)⟩⟩, ⟨.polynomial 33, [49, 26, 71], ⟨139, true, (210871/500000)⟩⟩, ⟨.polynomial 35, [16, 75, 11], ⟨148, true, (80513/200000)⟩⟩, ⟨.polynomial 36, [77, 15, 73], ⟨149, true, (317427/1000000)⟩⟩, ⟨.polynomial 83, [76, 44, 30], ⟨158, true, (109759/250000)⟩⟩, ⟨.polynomial 96, [3, 44], ⟨136, true, (192799/1000000)⟩⟩]
def state25 : List Endpoint := [⟨136, true, (192799/1000000)⟩, ⟨158, true, (109759/250000)⟩, ⟨149, true, (317427/1000000)⟩, ⟨148, true, (80513/200000)⟩, ⟨139, true, (210871/500000)⟩, ⟨349, true, (332503/1000000)⟩, ⟨129, true, (83841/250000)⟩, ⟨125, true, (27709/62500)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 38, [40], ⟨123, true, (182583/500000)⟩⟩, ⟨.polynomial 40, [39], ⟨134, false, (660083/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [76, 91, 95, 25, 12, 36], ⟨479, true, (132949/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [77, 92, 96, 26, 20, 19, 78], ⟨678, true, (30959/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,9, false⟩, [78, 93, 97, 27, 13, 18], ⟨679, true, (116819/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [79, 94, 98, 28, 13, 29], ⟨789, true, (144781/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [76, 92, 96, 48, 29, 50, 25], ⟨67, true, (216097/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [77, 93, 97, 49, 13, 11, 9], ⟨169, true, (334653/1000000)⟩⟩]
def state26 : List Endpoint := [⟨169, true, (334653/1000000)⟩, ⟨67, true, (216097/1000000)⟩, ⟨789, true, (144781/1000000)⟩, ⟨679, true, (116819/1000000)⟩, ⟨678, true, (30959/250000)⟩, ⟨479, true, (132949/1000000)⟩, ⟨134, false, (660083/1000000)⟩, ⟨123, true, (182583/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [73, 84, 97, 41, 48, 95, 13], ⟨347, true, (179383/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [74, 85, 98, 42, 44, 47, 90], ⟨457, true, (81023/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,6, true⟩, [75, 86, 99, 43, 100, 30, 31], ⟨467, true, (21891/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [9, 31, 11, 97, 9], ⟨136, false, (205087/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [10, 32, 12, 98, 17, 14], ⟨469, true, (61881/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [11, 33, 13, 99, 74, 70], ⟨169, false, (548937/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [74, 92, 94, 4, 105, 21], ⟨127, true, (9727/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [75, 93, 95, 5, 78, 13], ⟨347, false, (513689/1000000)⟩⟩]
def state27 : List Endpoint := [⟨347, false, (513689/1000000)⟩, ⟨127, true, (9727/62500)⟩, ⟨169, false, (548937/1000000)⟩, ⟨469, true, (61881/500000)⟩, ⟨136, false, (205087/500000)⟩, ⟨467, true, (21891/200000)⟩, ⟨457, true, (81023/500000)⟩, ⟨347, true, (179383/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨347, false, (513689/1000000)⟩, ⟨127, true, (9727/62500)⟩, ⟨169, false, (548937/1000000)⟩, ⟨469, true, (61881/500000)⟩, ⟨136, false, (205087/500000)⟩, ⟨467, true, (21891/200000)⟩, ⟨457, true, (81023/500000)⟩, ⟨347, true, (179383/500000)⟩, ⟨169, true, (334653/1000000)⟩, ⟨67, true, (216097/1000000)⟩, ⟨789, true, (144781/1000000)⟩, ⟨679, true, (116819/1000000)⟩, ⟨678, true, (30959/250000)⟩, ⟨479, true, (132949/1000000)⟩, ⟨134, false, (660083/1000000)⟩, ⟨123, true, (182583/500000)⟩, ⟨158, true, (109759/250000)⟩, ⟨148, true, (80513/200000)⟩, ⟨139, true, (210871/500000)⟩, ⟨39, true, (297393/500000)⟩, ⟨34, true, (52037/125000)⟩, ⟨29, true, (372463/1000000)⟩, ⟨269, true, (312977/1000000)⟩, ⟨47, true, (26761/125000)⟩, ⟨146, true, (156909/1000000)⟩, ⟨46, true, (130023/1000000)⟩, ⟨27, true, (186463/1000000)⟩, ⟨257, true, (10049/50000)⟩, ⟨369, true, (123767/1000000)⟩, ⟨359, true, (170241/1000000)⟩, ⟨379, true, (158239/1000000)⟩, ⟨239, true, (186647/500000)⟩, ⟨234, true, (182583/500000)⟩, ⟨479, false, (337857/1000000)⟩, ⟨478, false, (560913/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨27, false, (387433/1000000)⟩, ⟨158, false, (52600782937/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 27, 28, 29, 30, 35, 36, 38, 39, 42, 43, 44, 47, 52, 56, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [42, 60, 62, 6, 17, 16], ⟨178, true, (5799/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [40, 59, 14, 63, 21, 36, 20], ⟨37, true, (44631/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [41, 60, 15, 64, 34, 17, 33], ⟨237, true, (183283/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [37, 15, 64, 8, 23, 1, 83], ⟨36, true, (41631/200000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [38, 16, 65, 9, 36, 1, 78], ⟨236, true, (39689/200000)⟩⟩, ⟨.polynomial 45, [1, 30, 73], ⟨34, true, (215589/500000)⟩⟩, ⟨.polynomial 1, [4, 81, 36], ⟨39, true, (608287/1000000)⟩⟩, ⟨.polynomial 97, [30, 82, 20], ⟨49, true, (440037/1000000)⟩⟩]
def state28 : List Endpoint := [⟨49, true, (440037/1000000)⟩, ⟨39, true, (608287/1000000)⟩, ⟨34, true, (215589/500000)⟩, ⟨236, true, (39689/200000)⟩, ⟨36, true, (41631/200000)⟩, ⟨237, true, (183283/500000)⟩, ⟨37, true, (44631/125000)⟩, ⟨178, true, (5799/40000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 84, [17, 83, 19], ⟨69, true, (106479/250000)⟩⟩, ⟨.polynomial 47, [4, 81, 77], ⟨234, true, (76889/200000)⟩⟩, ⟨.polynomial 48, [37, 11, 70], ⟨125, true, (112403/250000)⟩⟩, ⟨.polynomial 98, [12, 82, 69], ⟨129, true, (5338/15625)⟩⟩, ⟨.polynomial 85, [80, 40, 15], ⟨349, true, (340529/1000000)⟩⟩, ⟨.polynomial 50, [19, 75, 73], ⟨145, true, (174023/500000)⟩⟩, ⟨.polynomial 51, [76, 27, 72], ⟨149, true, (318949/1000000)⟩⟩, ⟨.polynomial 87, [76, 18, 72], ⟨489, true, (154881/500000)⟩⟩]
def state29 : List Endpoint := [⟨489, true, (154881/500000)⟩, ⟨149, true, (318949/1000000)⟩, ⟨145, true, (174023/500000)⟩, ⟨349, true, (340529/1000000)⟩, ⟨129, true, (5338/15625)⟩, ⟨125, true, (112403/250000)⟩, ⟨234, true, (76889/200000)⟩, ⟨69, true, (106479/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 54, [15, 74, 26], ⟨189, true, (95689/250000)⟩⟩, ⟨.polynomial 56, [7, 83, 32, 87, 31], ⟨235, true, (75363/200000)⟩⟩, ⟨.polynomial 57, [33, 85, 92, 87, 70], ⟨138, true, (29073/250000)⟩⟩, ⟨.polynomial 58, [9, 37, 34, 6, 33], ⟨239, true, (86803/200000)⟩⟩, ⟨.polynomial 88, [1, 48, 38, 85, 24], ⟨389, true, (130713/1000000)⟩⟩, ⟨.polynomial 59, [11, 7, 94, 91, 35], ⟨245, true, (361/1250)⟩⟩, ⟨.polynomial 60, [12, 7, 95, 9, 36], ⟨249, true, (211567/500000)⟩⟩, ⟨.polynomial 89, [91, 8, 10, 47, 37], ⟨469, true, (31471/250000)⟩⟩]
def state30 : List Endpoint := [⟨469, true, (31471/250000)⟩, ⟨249, true, (211567/500000)⟩, ⟨245, true, (361/1250)⟩, ⟨389, true, (130713/1000000)⟩, ⟨239, true, (86803/200000)⟩, ⟨138, true, (29073/250000)⟩, ⟨235, true, (75363/200000)⟩, ⟨189, true, (95689/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 61, [59, 10, 103, 93, 68], ⟨14, true, (257251/1000000)⟩⟩, ⟨.polynomial 90, [23, 96, 100, 22, 62], ⟨379, true, (173697/1000000)⟩⟩, ⟨.polynomial 99, [47, 55, 103, 6, 81], ⟨259, true, (11019/50000)⟩⟩, ⟨.polynomial 91, [18, 98, 102, 49, 83], ⟨679, true, (59917/500000)⟩⟩, ⟨.polynomial 64, [21, 91, 105, 15, 82], ⟨359, true, (45387/250000)⟩⟩, ⟨.polynomial 100, [44, 104, 65, 50, 26, 105, 84], ⟨127, true, (157143/1000000)⟩⟩, ⟨.polynomial 101, [95, 7, 87, 20, 9, 102, 79], ⟨369, true, (26443/200000)⟩⟩, ⟨.polynomial 102, [25, 102, 18, 57, 23, 28, 86], ⟨247, true, (316417/1000000)⟩⟩]
def state31 : List Endpoint := [⟨247, true, (316417/1000000)⟩, ⟨369, true, (26443/200000)⟩, ⟨127, true, (157143/1000000)⟩, ⟨359, true, (45387/250000)⟩, ⟨679, true, (59917/500000)⟩, ⟨259, true, (11019/50000)⟩, ⟨379, true, (173697/1000000)⟩, ⟨14, true, (257251/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 68, [113, 103, 3, 58, 109, 29, 87], ⟨257, true, (221437/1000000)⟩⟩, ⟨.polynomial 15, [19, 104, 93, 10, 95, 6, 80], ⟨457, true, (162471/1000000)⟩⟩, ⟨.polynomial 17, [105, 9, 109, 107, 55, 96, 73], ⟨27, true, (23467/125000)⟩⟩, ⟨.polynomial 70, [117, 11, 28, 107, 56, 103, 85], ⟨46, true, (68339/500000)⟩⟩, ⟨.polynomial 72, [102, 108, 25, 104, 51, 100, 87], ⟨146, true, (3321/20000)⟩⟩, ⟨.polynomial 21, [118, 99, 116, 44, 72, 3, 81], ⟨47, true, (222117/1000000)⟩⟩, ⟨.polynomial 73, [45, 97, 12, 24, 25, 98, 82], ⟨479, true, (143171/1000000)⟩⟩, ⟨.polynomial 94, [33, 51, 1, 104, 37, 100, 39], ⟨68, true, (104399/500000)⟩⟩]
def state32 : List Endpoint := [⟨68, true, (104399/500000)⟩, ⟨479, true, (143171/1000000)⟩, ⟨47, true, (222117/1000000)⟩, ⟨146, true, (3321/20000)⟩, ⟨46, true, (68339/500000)⟩, ⟨27, true, (23467/125000)⟩, ⟨457, true, (162471/1000000)⟩, ⟨257, true, (221437/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨68, true, (104399/500000)⟩, ⟨479, true, (143171/1000000)⟩, ⟨47, true, (222117/1000000)⟩, ⟨146, true, (3321/20000)⟩, ⟨46, true, (68339/500000)⟩, ⟨27, true, (23467/125000)⟩, ⟨457, true, (162471/1000000)⟩, ⟨257, true, (221437/1000000)⟩, ⟨247, true, (316417/1000000)⟩, ⟨369, true, (26443/200000)⟩, ⟨127, true, (157143/1000000)⟩, ⟨359, true, (45387/250000)⟩, ⟨679, true, (59917/500000)⟩, ⟨379, true, (173697/1000000)⟩, ⟨469, true, (31471/250000)⟩, ⟨245, true, (361/1250)⟩, ⟨389, true, (130713/1000000)⟩, ⟨239, true, (86803/200000)⟩, ⟨138, true, (29073/250000)⟩, ⟨235, true, (75363/200000)⟩, ⟨189, true, (95689/250000)⟩, ⟨489, true, (154881/500000)⟩, ⟨149, true, (318949/1000000)⟩, ⟨129, true, (5338/15625)⟩, ⟨234, true, (76889/200000)⟩, ⟨236, true, (39689/200000)⟩, ⟨36, true, (41631/200000)⟩, ⟨237, true, (183283/500000)⟩, ⟨37, true, (44631/125000)⟩, ⟨347, false, (513689/1000000)⟩, ⟨169, false, (548937/1000000)⟩, ⟨169, true, (334653/1000000)⟩, ⟨67, true, (216097/1000000)⟩, ⟨678, true, (30959/250000)⟩, ⟨134, false, (660083/1000000)⟩, ⟨123, true, (182583/500000)⟩, ⟨479, false, (337857/1000000)⟩, ⟨478, false, (560913/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨27, false, (387433/1000000)⟩, ⟨158, false, (52600782937/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 28, 30, 35, 36, 37, 38, 40, 42, 48, 49, 52, 54, 55, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 103, [24, 33, 8, 68, 27, 64, 29], ⟨268, true, (27041/125000)⟩⟩, ⟨.polynomial 104, [76, 61, 23, 0, 24, 65, 52], ⟨168, true, (163789/1000000)⟩⟩, ⟨.polynomial 76, [26, 33, 77, 11, 37, 16, 36], ⟨269, true, (356711/1000000)⟩⟩, ⟨.polynomial 78, [27, 23, 78, 19, 38, 24, 37], ⟨289, true, (121351/250000)⟩⟩, ⟨.polynomial 26, [9, 81, 77], ⟨29, true, (46717/125000)⟩⟩, ⟨.polynomial 79, [31, 9, 76], ⟨34, true, (437833/1000000)⟩⟩, ⟨.polynomial 80, [34, 83, 19], ⟨39, true, (124749/200000)⟩⟩, ⟨.polynomial 28, [9, 84, 8], ⟨49, true, (28643/62500)⟩⟩]
def state33 : List Endpoint := [⟨49, true, (28643/62500)⟩, ⟨39, true, (124749/200000)⟩, ⟨34, true, (437833/1000000)⟩, ⟨29, true, (46717/125000)⟩, ⟨289, true, (121351/250000)⟩, ⟨269, true, (356711/1000000)⟩, ⟨168, true, (163789/1000000)⟩, ⟨268, true, (27041/125000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 95, [40, 85, 20], ⟨69, true, (428931/1000000)⟩⟩, ⟨.polynomial 29, [83, 8, 73], ⟨248, true, (50291/125000)⟩⟩, ⟨.polynomial 30, [17, 20, 73], ⟨125, true, (23579/50000)⟩⟩, ⟨.polynomial 31, [21, 84, 72], ⟨129, true, (343143/1000000)⟩⟩, ⟨.polynomial 32, [83, 21, 26], ⟨349, true, (351099/1000000)⟩⟩, ⟨.polynomial 33, [52, 26, 74], ⟨139, true, (1093/2500)⟩⟩, ⟨.polynomial 34, [20, 79, 77], ⟨145, true, (348471/1000000)⟩⟩, ⟨.polynomial 35, [18, 79, 13], ⟨148, true, (422839/1000000)⟩⟩]
def state34 : List Endpoint := [⟨148, true, (422839/1000000)⟩, ⟨145, true, (348471/1000000)⟩, ⟨139, true, (1093/2500)⟩, ⟨349, true, (351099/1000000)⟩, ⟨129, true, (343143/1000000)⟩, ⟨125, true, (23579/50000)⟩, ⟨248, true, (50291/125000)⟩, ⟨69, true, (428931/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 36, [81, 17, 77], ⟨149, true, (329171/1000000)⟩⟩, ⟨.polynomial 96, [3, 47], ⟨136, true, (1013/5000)⟩⟩, ⟨.polynomial 38, [42], ⟨123, true, (76889/200000)⟩⟩, ⟨.polynomial 40, [4], ⟨134, false, (651529/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [79, 93, 97, 25, 46, 45, 29], ⟨367, true, (19409/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [80, 94, 98, 26, 21, 20, 81], ⟨678, true, (131781/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,9, false⟩, [81, 95, 99, 27, 13, 19], ⟨679, true, (15927/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [78, 94, 97, 48, 28, 51, 25], ⟨67, true, (221931/1000000)⟩⟩]
def state35 : List Endpoint := [⟨67, true, (221931/1000000)⟩, ⟨679, true, (15927/125000)⟩, ⟨678, true, (131781/1000000)⟩, ⟨367, true, (19409/125000)⟩, ⟨134, false, (651529/1000000)⟩, ⟨123, true, (76889/200000)⟩, ⟨136, true, (1013/5000)⟩, ⟨149, true, (329171/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [79, 95, 98, 49, 12, 10, 7], ⟨169, true, (173181/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [75, 86, 98, 35, 49, 97, 12], ⟨347, true, (374427/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [76, 87, 99, 36, 45, 95, 37], ⟨357, true, (54117/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [77, 88, 100, 37, 42, 12, 93], ⟨457, true, (83471/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,6, true⟩, [78, 89, 101, 38, 102, 31, 42], ⟨467, true, (57037/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [9, 32, 11, 100, 9], ⟨136, false, (392479/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [10, 33, 12, 101, 17, 13], ⟨469, true, (34117/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [11, 34, 13, 102, 77, 73], ⟨169, false, (544827/1000000)⟩⟩]
def state36 : List Endpoint := [⟨169, false, (544827/1000000)⟩, ⟨469, true, (34117/250000)⟩, ⟨136, false, (392479/1000000)⟩, ⟨467, true, (57037/500000)⟩, ⟨457, true, (83471/500000)⟩, ⟨357, true, (54117/200000)⟩, ⟨347, true, (374427/1000000)⟩, ⟨169, true, (173181/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [61, 3, 11, 103, 12, 97], ⟨146, false, (319801/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [78, 96, 98, 5, 108, 22], ⟨127, true, (10031/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [79, 97, 99, 6, 82, 14], ⟨347, false, (254041/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [80, 98, 100, 7, 22, 46, 81], ⟨379, false, (14421/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [78, 97, 37, 101, 30, 74, 29], ⟨37, true, (365747/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [79, 98, 38, 102, 61, 18, 54], ⟨237, true, (49123/125000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [75, 16, 102, 9, 32, 1, 120], ⟨36, true, (54809/250000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [76, 17, 103, 10, 63, 1, 115], ⟨236, true, (211209/1000000)⟩⟩]
def state37 : List Endpoint := [⟨236, true, (211209/1000000)⟩, ⟨36, true, (54809/250000)⟩, ⟨237, true, (49123/125000)⟩, ⟨37, true, (365747/1000000)⟩, ⟨379, false, (14421/40000)⟩, ⟨347, false, (254041/500000)⟩, ⟨127, true, (10031/62500)⟩, ⟨146, false, (319801/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨236, true, (211209/1000000)⟩, ⟨36, true, (54809/250000)⟩, ⟨237, true, (49123/125000)⟩, ⟨37, true, (365747/1000000)⟩, ⟨379, false, (14421/40000)⟩, ⟨347, false, (254041/500000)⟩, ⟨127, true, (10031/62500)⟩, ⟨146, false, (319801/1000000)⟩, ⟨169, false, (544827/1000000)⟩, ⟨469, true, (34117/250000)⟩, ⟨136, false, (392479/1000000)⟩, ⟨467, true, (57037/500000)⟩, ⟨457, true, (83471/500000)⟩, ⟨357, true, (54117/200000)⟩, ⟨347, true, (374427/1000000)⟩, ⟨169, true, (173181/500000)⟩, ⟨67, true, (221931/1000000)⟩, ⟨679, true, (15927/125000)⟩, ⟨678, true, (131781/1000000)⟩, ⟨134, false, (651529/1000000)⟩, ⟨123, true, (76889/200000)⟩, ⟨149, true, (329171/1000000)⟩, ⟨148, true, (422839/1000000)⟩, ⟨139, true, (1093/2500)⟩, ⟨248, true, (50291/125000)⟩, ⟨49, true, (28643/62500)⟩, ⟨29, true, (46717/125000)⟩, ⟨289, true, (121351/250000)⟩, ⟨269, true, (356711/1000000)⟩, ⟨268, true, (27041/125000)⟩, ⟨146, true, (3321/20000)⟩, ⟨46, true, (68339/500000)⟩, ⟨257, true, (221437/1000000)⟩, ⟨369, true, (26443/200000)⟩, ⟨359, true, (45387/250000)⟩, ⟨379, true, (173697/1000000)⟩, ⟨389, true, (130713/1000000)⟩, ⟨138, true, (29073/250000)⟩, ⟨479, false, (337857/1000000)⟩, ⟨478, false, (560913/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨27, false, (387433/1000000)⟩, ⟨158, false, (52600782937/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 26, 30, 32, 35, 36, 37, 39, 43, 44, 47, 49, 51, 53, 56, 58, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [39, 18, 64, 11, 71, 41, 37], ⟨136, true, (206059/1000000)⟩⟩, ⟨.polynomial 45, [2, 32, 71], ⟨34, true, (224457/500000)⟩⟩, ⟨.polynomial 1, [5, 78, 37], ⟨39, true, (158111/250000)⟩⟩, ⟨.polynomial 84, [19, 79, 20], ⟨69, true, (442347/1000000)⟩⟩, ⟨.polynomial 47, [4, 77, 74], ⟨234, true, (397209/1000000)⟩⟩, ⟨.polynomial 48, [37, 11, 68], ⟨125, true, (474933/1000000)⟩⟩, ⟨.polynomial 105, [76, 5, 36], ⟨134, true, (465109/1000000)⟩⟩, ⟨.polynomial 85, [77, 40, 16], ⟨349, true, (361683/1000000)⟩⟩]
def state38 : List Endpoint := [⟨349, true, (361683/1000000)⟩, ⟨134, true, (465109/1000000)⟩, ⟨125, true, (474933/1000000)⟩, ⟨234, true, (397209/1000000)⟩, ⟨69, true, (442347/1000000)⟩, ⟨39, true, (158111/250000)⟩, ⟨34, true, (224457/500000)⟩, ⟨136, true, (206059/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 106, [21, 49, 71], ⟨135, true, (66761/125000)⟩⟩, ⟨.polynomial 50, [21, 74, 72], ⟨145, true, (176471/500000)⟩⟩, ⟨.polynomial 87, [74, 19, 70], ⟨489, true, (80617/250000)⟩⟩, ⟨.polynomial 107, [93, 38, 37, 86, 64], ⟨28, true, (10611/100000)⟩⟩, ⟨.polynomial 108, [94, 48, 9, 87, 65], ⟨38, true, (18851/200000)⟩⟩, ⟨.polynomial 58, [8, 36, 33, 5, 32], ⟨239, true, (239979/500000)⟩⟩, ⟨.polynomial 109, [34, 50, 89, 37, 67], ⟨138, true, (60367/500000)⟩⟩, ⟨.polynomial 88, [0, 48, 38, 83, 25], ⟨389, true, (36067/250000)⟩⟩]
def state39 : List Endpoint := [⟨389, true, (36067/250000)⟩, ⟨138, true, (60367/500000)⟩, ⟨239, true, (239979/500000)⟩, ⟨38, true, (18851/200000)⟩, ⟨28, true, (10611/100000)⟩, ⟨489, true, (80617/250000)⟩, ⟨145, true, (176471/500000)⟩, ⟨135, true, (66761/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 60, [11, 37, 90, 8, 35], ⟨249, true, (456109/1000000)⟩⟩, ⟨.polynomial 89, [87, 38, 9, 47, 36], ⟨469, true, (27833/200000)⟩⟩, ⟨.polynomial 61, [58, 8, 98, 11, 67], ⟨14, true, (65099/250000)⟩⟩, ⟨.polynomial 110, [39, 41, 93, 4, 38], ⟨128, true, (334767/1000000)⟩⟩, ⟨.polynomial 11, [13, 83, 11, 85, 67], ⟨137, true, (172123/1000000)⟩⟩, ⟨.polynomial 90, [24, 93, 97, 23, 25], ⟨27, true, (4893/25000)⟩⟩, ⟨.polynomial 90, [25, 94, 98, 24, 64], ⟨379, true, (91063/500000)⟩⟩, ⟨.polynomial 99, [49, 57, 101, 9, 81], ⟨259, true, (120499/500000)⟩⟩]
def state40 : List Endpoint := [⟨259, true, (120499/500000)⟩, ⟨379, true, (91063/500000)⟩, ⟨27, true, (4893/25000)⟩, ⟨137, true, (172123/1000000)⟩, ⟨128, true, (334767/1000000)⟩, ⟨14, true, (65099/250000)⟩, ⟨469, true, (27833/200000)⟩, ⟨249, true, (456109/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 91, [20, 96, 100, 52, 83], ⟨679, true, (16199/125000)⟩⟩, ⟨.polynomial 64, [22, 91, 103, 17, 82], ⟨359, true, (47827/250000)⟩⟩, ⟨.polynomial 111, [21, 103, 19, 52, 46, 51, 84], ⟨124, true, (115553/250000)⟩⟩, ⟨.polynomial 100, [47, 103, 6, 53, 29, 104, 85], ⟨127, true, (163201/1000000)⟩⟩, ⟨.polynomial 101, [96, 11, 88, 23, 12, 101, 80], ⟨369, true, (140571/1000000)⟩⟩, ⟨.polynomial 102, [27, 101, 21, 7, 54, 31, 87], ⟨247, true, (349551/1000000)⟩⟩, ⟨.polynomial 68, [111, 102, 4, 8, 108, 32, 88], ⟨257, true, (23453/100000)⟩⟩, ⟨.polynomial 112, [2, 19, 27, 106, 28, 60, 81], ⟨36, true, (110023/500000)⟩⟩]
def state41 : List Endpoint := [⟨36, true, (110023/500000)⟩, ⟨257, true, (23453/100000)⟩, ⟨247, true, (349551/1000000)⟩, ⟨369, true, (140571/1000000)⟩, ⟨127, true, (163201/1000000)⟩, ⟨124, true, (115553/250000)⟩, ⟨359, true, (47827/250000)⟩, ⟨679, true, (16199/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨36, true, (110023/500000)⟩, ⟨257, true, (23453/100000)⟩, ⟨247, true, (349551/1000000)⟩, ⟨369, true, (140571/1000000)⟩, ⟨127, true, (163201/1000000)⟩, ⟨124, true, (115553/250000)⟩, ⟨359, true, (47827/250000)⟩, ⟨679, true, (16199/125000)⟩, ⟨259, true, (120499/500000)⟩, ⟨379, true, (91063/500000)⟩, ⟨27, true, (4893/25000)⟩, ⟨137, true, (172123/1000000)⟩, ⟨128, true, (334767/1000000)⟩, ⟨14, true, (65099/250000)⟩, ⟨469, true, (27833/200000)⟩, ⟨249, true, (456109/1000000)⟩, ⟨389, true, (36067/250000)⟩, ⟨138, true, (60367/500000)⟩, ⟨239, true, (239979/500000)⟩, ⟨38, true, (18851/200000)⟩, ⟨489, true, (80617/250000)⟩, ⟨145, true, (176471/500000)⟩, ⟨135, true, (66761/125000)⟩, ⟨349, true, (361683/1000000)⟩, ⟨125, true, (474933/1000000)⟩, ⟨234, true, (397209/1000000)⟩, ⟨39, true, (158111/250000)⟩, ⟨34, true, (224457/500000)⟩, ⟨136, true, (206059/1000000)⟩, ⟨236, true, (211209/1000000)⟩, ⟨237, true, (49123/125000)⟩, ⟨37, true, (365747/1000000)⟩, ⟨347, false, (254041/500000)⟩, ⟨146, false, (319801/1000000)⟩, ⟨169, false, (544827/1000000)⟩, ⟨357, true, (54117/200000)⟩, ⟨347, true, (374427/1000000)⟩, ⟨169, true, (173181/500000)⟩, ⟨67, true, (221931/1000000)⟩, ⟨678, true, (131781/1000000)⟩, ⟨134, false, (651529/1000000)⟩, ⟨123, true, (76889/200000)⟩, ⟨139, true, (1093/2500)⟩, ⟨248, true, (50291/125000)⟩, ⟨29, true, (46717/125000)⟩, ⟨479, false, (337857/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨158, false, (52600782937/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 29, 30, 31, 32, 34, 35, 37, 39, 40, 45, 46, 47, 48, 50, 51, 52, 55, 56, 58, 70, 72, 75, 76, 77, 78, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 15, [21, 73, 65, 15, 67, 8, 54], ⟨457, true, (34411/200000)⟩⟩, ⟨.polynomial 93, [44, 43, 21, 42, 16, 18, 41], ⟨289, true, (21791/40000)⟩⟩, ⟨.polynomial 70, [84, 16, 28, 76, 46, 74, 57], ⟨46, true, (141459/1000000)⟩⟩, ⟨.polynomial 72, [25, 77, 27, 75, 44, 72, 36], ⟨235, true, (101307/250000)⟩⟩, ⟨.polynomial 72, [26, 78, 28, 76, 45, 73, 60], ⟨146, true, (21513/125000)⟩⟩, ⟨.polynomial 21, [86, 72, 85, 41, 51, 4, 57], ⟨47, true, (230153/1000000)⟩⟩, ⟨.polynomial 73, [42, 70, 15, 27, 29, 71, 58], ⟨479, true, (75721/500000)⟩⟩, ⟨.polynomial 94, [34, 46, 1, 77, 38, 73, 39], ⟨68, true, (56377/250000)⟩⟩]
def state42 : List Endpoint := [⟨68, true, (56377/250000)⟩, ⟨479, true, (75721/500000)⟩, ⟨47, true, (230153/1000000)⟩, ⟨146, true, (21513/125000)⟩, ⟨235, true, (101307/250000)⟩, ⟨46, true, (141459/1000000)⟩, ⟨289, true, (21791/40000)⟩, ⟨457, true, (34411/200000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 103, [33, 47, 10, 78, 38, 74, 40], ⟨268, true, (119469/500000)⟩⟩, ⟨.polynomial 76, [34, 46, 14, 12, 50, 23, 49], ⟨269, true, (393003/1000000)⟩⟩, ⟨.polynomial 26, [20, 86, 83], ⟨29, true, (9543/25000)⟩⟩, ⟨.polynomial 79, [11, 8, 83], ⟨34, true, (90901/200000)⟩⟩, ⟨.polynomial 80, [43, 88, 21], ⟨39, true, (640873/1000000)⟩⟩, ⟨.polynomial 28, [7, 89, 6], ⟨49, true, (94919/200000)⟩⟩, ⟨.polynomial 95, [52, 90, 21], ⟨69, true, (444523/1000000)⟩⟩, ⟨.polynomial 29, [89, 6, 81], ⟨248, true, (212469/500000)⟩⟩]
def state43 : List Endpoint := [⟨248, true, (212469/500000)⟩, ⟨69, true, (444523/1000000)⟩, ⟨49, true, (94919/200000)⟩, ⟨39, true, (640873/1000000)⟩, ⟨34, true, (90901/200000)⟩, ⟨29, true, (9543/25000)⟩, ⟨269, true, (393003/1000000)⟩, ⟨268, true, (119469/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 30, [17, 20, 81], ⟨125, true, (490731/1000000)⟩⟩, ⟨.polynomial 31, [21, 90, 80], ⟨129, true, (349201/1000000)⟩⟩, ⟨.polynomial 113, [90, 46, 13], ⟨134, true, (471163/1000000)⟩⟩, ⟨.polynomial 32, [91, 22, 33], ⟨349, true, (5824/15625)⟩⟩, ⟨.polynomial 114, [52, 29, 65], ⟨349, false, (663813/1000000)⟩⟩, ⟨.polynomial 115, [56, 32, 86], ⟨135, true, (133927/250000)⟩⟩, ⟨.polynomial 33, [33, 31, 85], ⟨139, true, (447249/1000000)⟩⟩, ⟨.polynomial 34, [22, 90, 88], ⟨145, true, (71611/200000)⟩⟩]
def state44 : List Endpoint := [⟨145, true, (71611/200000)⟩, ⟨139, true, (447249/1000000)⟩, ⟨135, true, (133927/250000)⟩, ⟨349, false, (663813/1000000)⟩, ⟨349, true, (5824/15625)⟩, ⟨134, true, (471163/1000000)⟩, ⟨129, true, (349201/1000000)⟩, ⟨125, true, (490731/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 36, [91, 17, 87], ⟨149, true, (168721/500000)⟩⟩, ⟨.polynomial 96, [2, 59], ⟨136, true, (104527/500000)⟩⟩, ⟨.polynomial 38, [51], ⟨123, true, (397209/1000000)⟩⟩, ⟨.polynomial 40, [3], ⟨134, false, (128389/200000)⟩⟩, ⟨.polynomial 40, [9], ⟨145, false, (528837/1000000)⟩⟩, ⟨.polynomial 116, [7], ⟨345, false, (116073/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [91, 103, 106, 40, 30, 59, 33], ⟨367, true, (41229/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [92, 104, 107, 41, 23, 22, 93], ⟨678, true, (69079/500000)⟩⟩]
def state45 : List Endpoint := [⟨678, true, (69079/500000)⟩, ⟨367, true, (41229/250000)⟩, ⟨345, false, (116073/250000)⟩, ⟨145, false, (528837/1000000)⟩, ⟨134, false, (128389/200000)⟩, ⟨123, true, (397209/1000000)⟩, ⟨136, true, (104527/500000)⟩, ⟨149, true, (168721/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 6,9, false⟩, [93, 105, 108, 42, 17, 22], ⟨679, true, (13583/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [90, 105, 107, 62, 43, 64, 27], ⟨67, true, (230697/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [91, 106, 108, 63, 16, 11, 9], ⟨169, true, (88643/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [89, 98, 108, 39, 60, 16, 15], ⟨347, true, (392873/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [90, 99, 109, 40, 32, 14, 42], ⟨357, true, (282791/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,6, true⟩, [91, 100, 110, 41, 111, 32, 51], ⟨467, true, (23847/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [10, 33, 12, 110, 10], ⟨136, false, (376841/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [11, 34, 13, 111, 19, 14], ⟨469, true, (29763/200000)⟩⟩]
def state46 : List Endpoint := [⟨469, true, (29763/200000)⟩, ⟨136, false, (376841/1000000)⟩, ⟨467, true, (23847/200000)⟩, ⟨357, true, (282791/1000000)⟩, ⟨347, true, (392873/1000000)⟩, ⟨169, true, (88643/250000)⟩, ⟨67, true, (230697/1000000)⟩, ⟨679, true, (13583/100000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨469, true, (29763/200000)⟩, ⟨136, false, (376841/1000000)⟩, ⟨467, true, (23847/200000)⟩, ⟨357, true, (282791/1000000)⟩, ⟨347, true, (392873/1000000)⟩, ⟨169, true, (88643/250000)⟩, ⟨67, true, (230697/1000000)⟩, ⟨679, true, (13583/100000)⟩, ⟨678, true, (69079/500000)⟩, ⟨367, true, (41229/250000)⟩, ⟨345, false, (116073/250000)⟩, ⟨145, false, (528837/1000000)⟩, ⟨134, false, (128389/200000)⟩, ⟨123, true, (397209/1000000)⟩, ⟨149, true, (168721/500000)⟩, ⟨145, true, (71611/200000)⟩, ⟨135, true, (133927/250000)⟩, ⟨349, false, (663813/1000000)⟩, ⟨349, true, (5824/15625)⟩, ⟨134, true, (471163/1000000)⟩, ⟨129, true, (349201/1000000)⟩, ⟨125, true, (490731/1000000)⟩, ⟨248, true, (212469/500000)⟩, ⟨49, true, (94919/200000)⟩, ⟨39, true, (640873/1000000)⟩, ⟨34, true, (90901/200000)⟩, ⟨29, true, (9543/25000)⟩, ⟨269, true, (393003/1000000)⟩, ⟨268, true, (119469/500000)⟩, ⟨479, true, (75721/500000)⟩, ⟨146, true, (21513/125000)⟩, ⟨46, true, (141459/1000000)⟩, ⟨289, true, (21791/40000)⟩, ⟨457, true, (34411/200000)⟩, ⟨257, true, (23453/100000)⟩, ⟨369, true, (140571/1000000)⟩, ⟨124, true, (115553/250000)⟩, ⟨359, true, (47827/250000)⟩, ⟨379, true, (91063/500000)⟩, ⟨128, true, (334767/1000000)⟩, ⟨14, true, (65099/250000)⟩, ⟨389, true, (36067/250000)⟩, ⟨138, true, (60367/500000)⟩, ⟨239, true, (239979/500000)⟩, ⟨38, true, (18851/200000)⟩, ⟨234, true, (397209/1000000)⟩, ⟨347, false, (254041/500000)⟩, ⟨13, true, (279/1000)⟩, ⟨158, false, (52600782937/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 33, 35, 37, 38, 39, 41, 43, 45, 46, 49, 52, 53, 56, 57, 58, 59, 65, 72, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [46, 2, 9, 72, 12, 67], ⟨146, false, (149527/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [18, 1, 36, 73, 14, 37, 21], ⟨126, true, (76779/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [13, 67, 69, 35, 42, 82], ⟨17, true, (11857/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [14, 68, 70, 36, 39, 24], ⟨127, true, (83791/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [15, 69, 71, 37, 14, 16], ⟨347, false, (497813/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [16, 70, 72, 38, 24, 21], ⟨137, true, (35413/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [17, 71, 73, 39, 24, 43, 58], ⟨379, false, (174063/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,5, true⟩, [18, 72, 74, 40, 18], ⟨457, false, (342837/1000000)⟩⟩]
def state47 : List Endpoint := [⟨457, false, (342837/1000000)⟩, ⟨379, false, (174063/500000)⟩, ⟨137, true, (35413/200000)⟩, ⟨347, false, (497813/1000000)⟩, ⟨127, true, (83791/500000)⟩, ⟨17, true, (11857/125000)⟩, ⟨126, true, (76779/200000)⟩, ⟨146, false, (149527/500000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [19, 73, 75, 41, 59, 58], ⟨478, false, (556903/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,9, true⟩, [20, 74, 76, 42, 77, 58], ⟨479, false, (8341/25000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [59, 73, 39, 77, 35, 57, 34], ⟨37, true, (371569/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [60, 74, 40, 78, 56, 24, 54], ⟨237, true, (411463/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [61, 75, 41, 79, 34, 51, 44], ⟨278, true, (96619/250000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [4, 21, 79, 15, 38, 2, 57], ⟨36, true, (14371/62500)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [5, 22, 80, 16, 59, 2, 89], ⟨236, true, (4433/20000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [6, 23, 81, 17, 34, 9, 57], ⟨136, true, (54269/250000)⟩⟩]
def state48 : List Endpoint := [⟨136, true, (54269/250000)⟩, ⟨236, true, (4433/20000)⟩, ⟨36, true, (14371/62500)⟩, ⟨278, true, (96619/250000)⟩, ⟨237, true, (411463/1000000)⟩, ⟨37, true, (371569/1000000)⟩, ⟨479, false, (8341/25000)⟩, ⟨478, false, (556903/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 45, [2, 47, 88], ⟨34, true, (92879/200000)⟩⟩, ⟨.polynomial 1, [6, 93, 55], ⟨39, true, (129339/200000)⟩⟩, ⟨.polynomial 117, [97, 15, 83], ⟨15, true, (35107/125000)⟩⟩, ⟨.polynomial 84, [25, 95, 26], ⟨69, true, (459527/1000000)⟩⟩, ⟨.polynomial 47, [5, 94, 92], ⟨234, true, (8153/20000)⟩⟩, ⟨.polynomial 48, [55, 17, 86], ⟨125, true, (61889/125000)⟩⟩, ⟨.polynomial 98, [18, 95, 85], ⟨129, true, (176791/500000)⟩⟩, ⟨.polynomial 105, [95, 7, 53], ⟨134, true, (24109/50000)⟩⟩]
def state49 : List Endpoint := [⟨134, true, (24109/50000)⟩, ⟨129, true, (176791/500000)⟩, ⟨125, true, (61889/125000)⟩, ⟨234, true, (8153/20000)⟩, ⟨69, true, (459527/1000000)⟩, ⟨15, true, (35107/125000)⟩, ⟨39, true, (129339/200000)⟩, ⟨34, true, (92879/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 85, [96, 59, 24], ⟨349, true, (191193/500000)⟩⟩, ⟨.polynomial 106, [28, 19, 90], ⟨135, true, (69107/125000)⟩⟩, ⟨.polynomial 86, [20, 64, 89], ⟨139, true, (452191/1000000)⟩⟩, ⟨.polynomial 87, [93, 27, 89], ⟨489, true, (66963/200000)⟩⟩, ⟨.polynomial 107, [110, 60, 54, 103, 84], ⟨28, true, (114429/1000000)⟩⟩, ⟨.polynomial 108, [111, 70, 11, 104, 85], ⟨38, true, (9769/100000)⟩⟩, ⟨.polynomial 58, [9, 3, 43, 5, 42], ⟨239, true, (130939/250000)⟩⟩, ⟨.polynomial 109, [44, 72, 106, 4, 87], ⟨138, true, (8247/62500)⟩⟩]
def state50 : List Endpoint := [⟨138, true, (8247/62500)⟩, ⟨239, true, (130939/250000)⟩, ⟨38, true, (9769/100000)⟩, ⟨28, true, (114429/1000000)⟩, ⟨489, true, (66963/200000)⟩, ⟨139, true, (452191/1000000)⟩, ⟨135, true, (69107/125000)⟩, ⟨349, true, (191193/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨138, true, (8247/62500)⟩, ⟨239, true, (130939/250000)⟩, ⟨38, true, (9769/100000)⟩, ⟨28, true, (114429/1000000)⟩, ⟨489, true, (66963/200000)⟩, ⟨139, true, (452191/1000000)⟩, ⟨135, true, (69107/125000)⟩, ⟨349, true, (191193/500000)⟩, ⟨134, true, (24109/50000)⟩, ⟨129, true, (176791/500000)⟩, ⟨125, true, (61889/125000)⟩, ⟨234, true, (8153/20000)⟩, ⟨69, true, (459527/1000000)⟩, ⟨15, true, (35107/125000)⟩, ⟨39, true, (129339/200000)⟩, ⟨34, true, (92879/200000)⟩, ⟨236, true, (4433/20000)⟩, ⟨278, true, (96619/250000)⟩, ⟨237, true, (411463/1000000)⟩, ⟨37, true, (371569/1000000)⟩, ⟨479, false, (8341/25000)⟩, ⟨457, false, (342837/1000000)⟩, ⟨379, false, (174063/500000)⟩, ⟨347, false, (497813/1000000)⟩, ⟨126, true, (76779/200000)⟩, ⟨146, false, (149527/500000)⟩, ⟨136, false, (376841/1000000)⟩, ⟨357, true, (282791/1000000)⟩, ⟨347, true, (392873/1000000)⟩, ⟨169, true, (88643/250000)⟩, ⟨67, true, (230697/1000000)⟩, ⟨678, true, (69079/500000)⟩, ⟨145, false, (528837/1000000)⟩, ⟨134, false, (128389/200000)⟩, ⟨123, true, (397209/1000000)⟩, ⟨149, true, (168721/500000)⟩, ⟨145, true, (71611/200000)⟩, ⟨248, true, (212469/500000)⟩, ⟨49, true, (94919/200000)⟩, ⟨29, true, (9543/25000)⟩, ⟨269, true, (393003/1000000)⟩, ⟨268, true, (119469/500000)⟩, ⟨146, true, (21513/125000)⟩, ⟨369, true, (140571/1000000)⟩, ⟨124, true, (115553/250000)⟩, ⟨359, true, (47827/250000)⟩, ⟨13, true, (279/1000)⟩, ⟨158, false, (52600782937/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 24, 25, 27, 30, 31, 33, 35, 36, 37, 38, 40, 43, 44, 45, 46, 47, 54, 55, 58, 59, 60, 62, 67, 68, 69, 79, 80, 81, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 88, [0, 43, 5, 67, 26], ⟨389, true, (10051/62500)⟩⟩, ⟨.polynomial 60, [12, 36, 45, 8, 34], ⟨249, true, (61201/125000)⟩⟩, ⟨.polynomial 61, [48, 38, 15, 10, 52], ⟨14, true, (268479/1000000)⟩⟩, ⟨.polynomial 118, [0, 65, 16, 67, 35], ⟨17, true, (24151/250000)⟩⟩, ⟨.polynomial 119, [73, 33, 47, 46, 30], ⟨469, true, (151703/1000000)⟩⟩, ⟨.polynomial 90, [24, 75, 78, 23, 27], ⟨27, true, (104591/500000)⟩⟩, ⟨.polynomial 120, [34, 68, 33, 70, 27], ⟨137, true, (45821/250000)⟩⟩, ⟨.polynomial 99, [46, 52, 82, 8, 64], ⟨259, true, (16361/62500)⟩⟩]
def state51 : List Endpoint := [⟨259, true, (16361/62500)⟩, ⟨137, true, (45821/250000)⟩, ⟨27, true, (104591/500000)⟩, ⟨469, true, (151703/1000000)⟩, ⟨17, true, (24151/250000)⟩, ⟨14, true, (268479/1000000)⟩, ⟨249, true, (61201/125000)⟩, ⟨389, true, (10051/62500)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 63, [22, 78, 81, 9, 66], ⟨379, true, (7593/40000)⟩⟩, ⟨.polynomial 91, [21, 79, 82, 49, 67], ⟨679, true, (17283/125000)⟩⟩, ⟨.polynomial 64, [24, 75, 85, 17, 66], ⟨359, true, (199813/1000000)⟩⟩, ⟨.polynomial 121, [25, 70, 23, 10, 66], ⟨369, true, (152929/1000000)⟩⟩, ⟨.polynomial 111, [23, 86, 20, 51, 46, 50, 69], ⟨124, true, (98063/200000)⟩⟩, ⟨.polynomial 100, [47, 86, 6, 52, 31, 87, 70], ⟨127, true, (173403/1000000)⟩⟩, ⟨.polynomial 122, [78, 30, 7, 85, 42, 38, 47], ⟨267, true, (293609/1000000)⟩⟩, ⟨.polynomial 123, [50, 31, 20, 86, 22, 39, 48], ⟨269, true, (82139/200000)⟩⟩]
def state52 : List Endpoint := [⟨269, true, (82139/200000)⟩, ⟨267, true, (293609/1000000)⟩, ⟨127, true, (173403/1000000)⟩, ⟨124, true, (98063/200000)⟩, ⟨369, true, (152929/1000000)⟩, ⟨359, true, (199813/1000000)⟩, ⟨679, true, (17283/125000)⟩, ⟨379, true, (7593/40000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 102, [31, 86, 23, 10, 54, 34, 73], ⟨247, true, (38039/100000)⟩⟩, ⟨.polynomial 68, [94, 87, 6, 11, 92, 35, 74], ⟨257, true, (24589/100000)⟩⟩, ⟨.polynomial 112, [6, 21, 30, 90, 32, 59, 69], ⟨36, true, (30627/125000)⟩⟩, ⟨.polynomial 15, [55, 89, 81, 17, 83, 11, 71], ⟨457, true, (181787/1000000)⟩⟩, ⟨.polynomial 124, [5, 88, 51, 31, 37, 89, 43], ⟨268, true, (120093/500000)⟩⟩, ⟨.polynomial 93, [58, 26, 25, 55, 19, 21, 54], ⟨289, true, (303569/500000)⟩⟩, ⟨.polynomial 125, [1, 27, 81, 56, 6, 22, 73], ⟨136, true, (227887/1000000)⟩⟩, ⟨.polynomial 126, [78, 56, 25, 58, 22, 20, 37], ⟨148, false, (752319/1000000)⟩⟩]
def state53 : List Endpoint := [⟨148, false, (752319/1000000)⟩, ⟨136, true, (227887/1000000)⟩, ⟨289, true, (303569/500000)⟩, ⟨268, true, (120093/500000)⟩, ⟨457, true, (181787/1000000)⟩, ⟨36, true, (30627/125000)⟩, ⟨257, true, (24589/100000)⟩, ⟨247, true, (38039/100000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 70, [102, 19, 38, 95, 63, 93, 77], ⟨46, true, (145753/1000000)⟩⟩, ⟨.polynomial 72, [31, 96, 35, 94, 59, 91, 50], ⟨235, true, (224711/500000)⟩⟩, ⟨.polynomial 127, [60, 21, 31, 97, 35, 95, 79], ⟨146, true, (22443/125000)⟩⟩, ⟨.polynomial 21, [104, 91, 40, 55, 73, 7, 77], ⟨47, true, (119977/500000)⟩⟩, ⟨.polynomial 128, [65, 89, 32, 38, 6, 64, 75], ⟨249, true, (81/160)⟩⟩, ⟨.polynomial 73, [57, 90, 20, 65, 36, 91, 79], ⟨479, true, (159803/1000000)⟩⟩, ⟨.polynomial 94, [45, 61, 2, 97, 49, 93, 53], ⟨68, true, (121563/500000)⟩⟩, ⟨.polynomial 103, [42, 62, 14, 98, 49, 94, 54], ⟨268, true, (130533/500000)⟩⟩]
def state54 : List Endpoint := [⟨268, true, (130533/500000)⟩, ⟨68, true, (121563/500000)⟩, ⟨479, true, (159803/1000000)⟩, ⟨249, true, (81/160)⟩, ⟨47, true, (119977/500000)⟩, ⟨146, true, (22443/125000)⟩, ⟨235, true, (224711/500000)⟩, ⟨46, true, (145753/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨268, true, (130533/500000)⟩, ⟨68, true, (121563/500000)⟩, ⟨479, true, (159803/1000000)⟩, ⟨249, true, (81/160)⟩, ⟨47, true, (119977/500000)⟩, ⟨146, true, (22443/125000)⟩, ⟨235, true, (224711/500000)⟩, ⟨46, true, (145753/1000000)⟩, ⟨148, false, (752319/1000000)⟩, ⟨136, true, (227887/1000000)⟩, ⟨457, true, (181787/1000000)⟩, ⟨36, true, (30627/125000)⟩, ⟨257, true, (24589/100000)⟩, ⟨127, true, (173403/1000000)⟩, ⟨124, true, (98063/200000)⟩, ⟨369, true, (152929/1000000)⟩, ⟨359, true, (199813/1000000)⟩, ⟨679, true, (17283/125000)⟩, ⟨379, true, (7593/40000)⟩, ⟨137, true, (45821/250000)⟩, ⟨27, true, (104591/500000)⟩, ⟨469, true, (151703/1000000)⟩, ⟨17, true, (24151/250000)⟩, ⟨389, true, (10051/62500)⟩, ⟨239, true, (130939/250000)⟩, ⟨234, true, (8153/20000)⟩, ⟨236, true, (4433/20000)⟩, ⟨37, true, (371569/1000000)⟩, ⟨479, false, (8341/25000)⟩, ⟨347, false, (497813/1000000)⟩, ⟨357, true, (282791/1000000)⟩, ⟨169, true, (88643/250000)⟩, ⟨67, true, (230697/1000000)⟩, ⟨134, false, (128389/200000)⟩, ⟨123, true, (397209/1000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 31, 33, 43, 48, 51, 52, 55, 59, 61, 62, 65, 66, 80, 81, 83, 84, 85, 86, 87, 89, 90, 91, 92, 94, 95, 96, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 76, [25, 31, 14, 15, 34, 21, 33], ⟨269, true, (87167/200000)⟩⟩, ⟨.polynomial 26, [21, 56, 53], ⟨29, true, (197591/500000)⟩⟩, ⟨.polynomial 79, [13, 9, 53], ⟨34, true, (483769/1000000)⟩⟩, ⟨.polynomial 80, [30, 58, 21], ⟨39, true, (327197/500000)⟩⟩, ⟨.polynomial 27, [11, 5, 51], ⟨48, true, (481879/1000000)⟩⟩, ⟨.polynomial 28, [9, 60, 7], ⟨49, true, (492757/1000000)⟩⟩, ⟨.polynomial 129, [64, 28, 52], ⟨15, true, (70651/250000)⟩⟩, ⟨.polynomial 95, [39, 62, 24], ⟨69, true, (461961/1000000)⟩⟩]
def state55 : List Endpoint := [⟨69, true, (461961/1000000)⟩, ⟨15, true, (70651/250000)⟩, ⟨49, true, (492757/1000000)⟩, ⟨48, true, (481879/1000000)⟩, ⟨39, true, (327197/500000)⟩, ⟨34, true, (483769/1000000)⟩, ⟨29, true, (197591/500000)⟩, ⟨269, true, (87167/200000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 29, [61, 8, 55], ⟨248, true, (223533/500000)⟩⟩, ⟨.polynomial 30, [21, 22, 55], ⟨125, true, (512293/1000000)⟩⟩, ⟨.polynomial 31, [23, 62, 55], ⟨129, true, (359403/1000000)⟩⟩, ⟨.polynomial 113, [62, 20, 16], ⟨134, true, (500431/1000000)⟩⟩, ⟨.polynomial 32, [63, 27, 33], ⟨349, true, (6213/15625)⟩⟩, ⟨.polynomial 114, [42, 31, 41], ⟨349, false, (160407/250000)⟩⟩, ⟨.polynomial 115, [44, 33, 60], ⟨135, true, (22363/40000)⟩⟩, ⟨.polynomial 33, [34, 33, 60], ⟨139, true, (466109/1000000)⟩⟩]
def state56 : List Endpoint := [⟨139, true, (466109/1000000)⟩, ⟨135, true, (22363/40000)⟩, ⟨349, false, (160407/250000)⟩, ⟨349, true, (6213/15625)⟩, ⟨134, true, (500431/1000000)⟩, ⟨129, true, (359403/1000000)⟩, ⟨125, true, (512293/1000000)⟩, ⟨248, true, (223533/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 34, [26, 64, 62], ⟨145, true, (367787/1000000)⟩⟩, ⟨.polynomial 36, [65, 19, 62], ⟨149, true, (345803/1000000)⟩⟩, ⟨.polynomial 82, [65, 39, 62], ⟨489, true, (337703/1000000)⟩⟩, ⟨.polynomial 38, [44], ⟨123, true, (8153/20000)⟩⟩, ⟨.polynomial 39, [13], ⟨13, true, (70651/250000)⟩⟩, ⟨.polynomial 40, [4], ⟨134, false, (632213/1000000)⟩⟩, ⟨.polynomial 40, [10], ⟨145, false, (499569/1000000)⟩⟩, ⟨.polynomial 116, [8], ⟨345, false, (17637/40000)⟩⟩]
def state57 : List Endpoint := [⟨345, false, (17637/40000)⟩, ⟨145, false, (499569/1000000)⟩, ⟨134, false, (632213/1000000)⟩, ⟨13, true, (70651/250000)⟩, ⟨123, true, (8153/20000)⟩, ⟨489, true, (337703/1000000)⟩, ⟨149, true, (345803/1000000)⟩, ⟨145, true, (367787/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [67, 76, 79, 44, 35, 50, 39], ⟨367, true, (179009/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [68, 77, 80, 45, 21, 49], ⟨379, true, (191073/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,8, true⟩, [69, 78, 81, 46, 21, 17, 7], ⟨478, true, (189411/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [70, 79, 82, 47, 21, 30], ⟨479, true, (8101/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [71, 80, 83, 48, 29, 28, 72], ⟨678, true, (36151/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,9, false⟩, [72, 81, 84, 49, 21, 28], ⟨679, true, (29121/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [70, 81, 83, 56, 50, 57, 34], ⟨67, true, (121199/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [71, 82, 84, 57, 20, 15, 13], ⟨169, true, (364671/1000000)⟩⟩]
def state58 : List Endpoint := [⟨169, true, (364671/1000000)⟩, ⟨67, true, (121199/500000)⟩, ⟨679, true, (29121/200000)⟩, ⟨678, true, (36151/250000)⟩, ⟨479, true, (8101/50000)⟩, ⟨478, true, (189411/500000)⟩, ⟨379, true, (191073/1000000)⟩, ⟨367, true, (179009/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨169, true, (364671/1000000)⟩, ⟨67, true, (121199/500000)⟩, ⟨679, true, (29121/200000)⟩, ⟨678, true, (36151/250000)⟩, ⟨479, true, (8101/50000)⟩, ⟨478, true, (189411/500000)⟩, ⟨379, true, (191073/1000000)⟩, ⟨367, true, (179009/1000000)⟩, ⟨345, false, (17637/40000)⟩, ⟨145, false, (499569/1000000)⟩, ⟨134, false, (632213/1000000)⟩, ⟨13, true, (70651/250000)⟩, ⟨123, true, (8153/20000)⟩, ⟨149, true, (345803/1000000)⟩, ⟨145, true, (367787/1000000)⟩, ⟨135, true, (22363/40000)⟩, ⟨349, false, (160407/250000)⟩, ⟨349, true, (6213/15625)⟩, ⟨134, true, (500431/1000000)⟩, ⟨129, true, (359403/1000000)⟩, ⟨125, true, (512293/1000000)⟩, ⟨39, true, (327197/500000)⟩, ⟨34, true, (483769/1000000)⟩, ⟨29, true, (197591/500000)⟩, ⟨146, true, (22443/125000)⟩, ⟨235, true, (224711/500000)⟩, ⟨148, false, (752319/1000000)⟩, ⟨136, true, (227887/1000000)⟩, ⟨457, true, (181787/1000000)⟩, ⟨127, true, (173403/1000000)⟩, ⟨124, true, (98063/200000)⟩, ⟨369, true, (152929/1000000)⟩, ⟨359, true, (199813/1000000)⟩, ⟨389, true, (10051/62500)⟩, ⟨239, true, (130939/250000)⟩, ⟨234, true, (8153/20000)⟩, ⟨347, false, (497813/1000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 22, 28, 29, 30, 37, 38, 40, 41, 42, 45, 46, 47, 48, 55, 56, 57, 61, 67, 68, 69, 70, 71, 73, 74, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [40, 45, 51, 29, 35, 18, 17], ⟨347, true, (416117/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [41, 46, 52, 30, 26, 16, 33], ⟨357, true, (299579/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [12, 26, 29, 52, 12], ⟨136, false, (359669/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,7, false⟩, [13, 27, 30, 53, 2, 50], ⟨467, true, (65927/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [14, 28, 31, 54, 21, 17], ⟨469, true, (163793/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,8, true⟩, [41, 1, 12, 55, 54, 10], ⟨468, true, (95403/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [22, 1, 37, 56, 18, 36, 25], ⟨126, true, (402921/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [16, 53, 54, 35, 37, 27], ⟨127, true, (37329/200000)⟩⟩]
def state59 : List Endpoint := [⟨127, true, (37329/200000)⟩, ⟨126, true, (402921/1000000)⟩, ⟨468, true, (95403/1000000)⟩, ⟨469, true, (163793/1000000)⟩, ⟨467, true, (65927/500000)⟩, ⟨136, false, (359669/1000000)⟩, ⟨357, true, (299579/1000000)⟩, ⟨347, true, (416117/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [17, 54, 55, 36, 16, 18], ⟨347, false, (47891/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [18, 55, 56, 37, 27, 24], ⟨137, true, (98619/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,5, true⟩, [19, 56, 57, 38, 19], ⟨457, false, (313569/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [20, 57, 58, 39, 49, 37], ⟨478, false, (108999/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [49, 57, 16, 59, 34, 23, 33], ⟨37, true, (190651/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [50, 58, 17, 60, 48, 25, 47], ⟨237, true, (8553/20000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [2, 17, 8, 10, 49, 0, 67], ⟨236, true, (235067/1000000)⟩⟩, ⟨.polynomial 1, [2, 69, 21], ⟨39, true, (5323/8000)⟩⟩]
def state60 : List Endpoint := [⟨39, true, (5323/8000)⟩, ⟨236, true, (235067/1000000)⟩, ⟨237, true, (8553/20000)⟩, ⟨37, true, (190651/500000)⟩, ⟨478, false, (108999/200000)⟩, ⟨457, false, (313569/1000000)⟩, ⟨137, true, (98619/500000)⟩, ⟨347, false, (47891/100000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 84, [17, 70, 18], ⟨69, true, (481003/1000000)⟩⟩, ⟨.polynomial 47, [2, 69, 67], ⟨234, true, (421067/1000000)⟩⟩, ⟨.polynomial 98, [10, 69, 63], ⟨129, true, (74529/200000)⟩⟩, ⟨.polynomial 85, [69, 50, 14], ⟨349, true, (204861/500000)⟩⟩, ⟨.polynomial 106, [18, 10, 66], ⟨135, true, (589817/1000000)⟩⟩, ⟨.polynomial 86, [11, 27, 66], ⟨139, true, (481311/1000000)⟩⟩, ⟨.polynomial 51, [69, 26, 67], ⟨149, true, (17401/50000)⟩⟩, ⟨.polynomial 58, [5, 1, 35, 3, 33], ⟨239, true, (584751/1000000)⟩⟩]
def state61 : List Endpoint := [⟨239, true, (584751/1000000)⟩, ⟨149, true, (17401/50000)⟩, ⟨139, true, (481311/1000000)⟩, ⟨135, true, (589817/1000000)⟩, ⟨349, true, (204861/500000)⟩, ⟨129, true, (74529/200000)⟩, ⟨234, true, (421067/1000000)⟩, ⟨69, true, (481003/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨239, true, (584751/1000000)⟩, ⟨149, true, (17401/50000)⟩, ⟨139, true, (481311/1000000)⟩, ⟨135, true, (589817/1000000)⟩, ⟨349, true, (204861/500000)⟩, ⟨129, true, (74529/200000)⟩, ⟨234, true, (421067/1000000)⟩, ⟨69, true, (481003/1000000)⟩, ⟨39, true, (5323/8000)⟩, ⟨237, true, (8553/20000)⟩, ⟨457, false, (313569/1000000)⟩, ⟨347, false, (47891/100000)⟩, ⟨126, true, (402921/1000000)⟩, ⟨136, false, (359669/1000000)⟩, ⟨357, true, (299579/1000000)⟩, ⟨347, true, (416117/1000000)⟩, ⟨169, true, (364671/1000000)⟩, ⟨678, true, (36151/250000)⟩, ⟨478, true, (189411/500000)⟩, ⟨367, true, (179009/1000000)⟩, ⟨134, false, (632213/1000000)⟩, ⟨123, true, (8153/20000)⟩, ⟨145, true, (367787/1000000)⟩, ⟨29, true, (197591/500000)⟩, ⟨146, true, (22443/125000)⟩, ⟨124, true, (98063/200000)⟩, ⟨369, true, (152929/1000000)⟩, ⟨359, true, (199813/1000000)⟩, ⟨389, true, (10051/62500)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 15, 17, 21, 22, 23, 24, 27, 29, 31, 34, 36, 38, 47, 48, 54, 55, 56, 57, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 130, [6, 19, 9, 40, 11], ⟨236, true, (240433/1000000)⟩⟩, ⟨.polynomial 131, [32, 14, 22, 27, 3], ⟨236, false, (433161/1000000)⟩⟩, ⟨.polynomial 109, [23, 30, 45, 4, 33], ⟨138, true, (146507/1000000)⟩⟩, ⟨.polynomial 132, [12, 41, 46, 22, 1], ⟨378, true, (521/4000)⟩⟩, ⟨.polynomial 88, [1, 30, 6, 42, 17], ⟨389, true, (93373/500000)⟩⟩, ⟨.polynomial 133, [11, 42, 30, 20, 25], ⟨247, true, (19233/50000)⟩⟩, ⟨.polynomial 60, [12, 7, 31, 10, 26], ⟨249, true, (549549/1000000)⟩⟩, ⟨.polynomial 119, [47, 23, 33, 31, 20], ⟨469, true, (85317/500000)⟩⟩]
def state62 : List Endpoint := [⟨469, true, (85317/500000)⟩, ⟨249, true, (549549/1000000)⟩, ⟨247, true, (19233/50000)⟩, ⟨389, true, (93373/500000)⟩, ⟨378, true, (521/4000)⟩, ⟨138, true, (146507/1000000)⟩, ⟨236, false, (433161/1000000)⟩, ⟨236, true, (240433/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 134, [17, 26, 2, 4, 19], ⟨278, true, (442891/1000000)⟩⟩, ⟨.polynomial 120, [24, 45, 23, 46, 19], ⟨137, true, (42453/200000)⟩⟩, ⟨.polynomial 99, [33, 37, 56, 10, 43], ⟨259, true, (144597/500000)⟩⟩, ⟨.polynomial 121, [19, 45, 18, 6, 43], ⟨369, true, (173081/1000000)⟩⟩, ⟨.polynomial 100, [33, 56, 2, 35, 21, 57, 45], ⟨127, true, (48247/250000)⟩⟩, ⟨.polynomial 122, [50, 12, 3, 55, 28, 25, 33], ⟨267, true, (331791/1000000)⟩⟩, ⟨.polynomial 123, [15, 13, 16, 56, 18, 26, 34], ⟨269, true, (232139/500000)⟩⟩, ⟨.polynomial 135, [18, 56, 51, 15, 5, 4, 45], ⟨357, true, (300613/1000000)⟩⟩]
def state63 : List Endpoint := [⟨357, true, (300613/1000000)⟩, ⟨269, true, (232139/500000)⟩, ⟨267, true, (331791/1000000)⟩, ⟨127, true, (48247/250000)⟩, ⟨369, true, (173081/1000000)⟩, ⟨259, true, (144597/500000)⟩, ⟨137, true, (42453/200000)⟩, ⟨278, true, (442891/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨357, true, (300613/1000000)⟩, ⟨269, true, (232139/500000)⟩, ⟨267, true, (331791/1000000)⟩, ⟨127, true, (48247/250000)⟩, ⟨369, true, (173081/1000000)⟩, ⟨259, true, (144597/500000)⟩, ⟨137, true, (42453/200000)⟩, ⟨278, true, (442891/1000000)⟩, ⟨469, true, (85317/500000)⟩, ⟨249, true, (549549/1000000)⟩, ⟨138, true, (146507/1000000)⟩, ⟨236, true, (240433/1000000)⟩, ⟨139, true, (481311/1000000)⟩, ⟨129, true, (74529/200000)⟩, ⟨234, true, (421067/1000000)⟩, ⟨347, false, (47891/100000)⟩, ⟨678, true, (36151/250000)⟩, ⟨123, true, (8153/20000)⟩, ⟨145, true, (367787/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 15, 18, 21, 22, 27, 33, 37, 38, 45, 46, 47, 50, 51, 52, 53, 55, 56, 57, 58] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 15, [18, 28, 24, 9, 25, 5, 20], ⟨457, true, (39539/200000)⟩⟩, ⟨.polynomial 124, [3, 27, 17, 15, 8, 28, 16], ⟨268, true, (138787/500000)⟩⟩, ⟨.polynomial 125, [0, 14, 24, 19, 3, 12, 21], ⟨136, true, (136641/500000)⟩⟩, ⟨.polynomial 127, [20, 11, 15, 32, 16, 30, 24], ⟨146, true, (197847/1000000)⟩⟩, ⟨.polynomial 136, [15, 33, 31], ⟨234, true, (426433/1000000)⟩⟩, ⟨.polynomial 113, [32, 2, 1], ⟨134, true, (564129/1000000)⟩⟩, ⟨.polynomial 32, [33, 10, 14], ⟨349, true, (87343/200000)⟩⟩, ⟨.polynomial 115, [7, 13, 31], ⟨135, true, (302939/500000)⟩⟩]
def state64 : List Endpoint := [⟨135, true, (302939/500000)⟩, ⟨349, true, (87343/200000)⟩, ⟨134, true, (564129/1000000)⟩, ⟨234, true, (426433/1000000)⟩, ⟨146, true, (197847/1000000)⟩, ⟨136, true, (136641/500000)⟩, ⟨268, true, (138787/500000)⟩, ⟨457, true, (39539/200000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 34, [7, 33, 32], ⟨145, true, (76739/200000)⟩⟩, ⟨.polynomial 40, [0], ⟨134, false, (123261/200000)⟩⟩, ⟨.polynomial 40, [4], ⟨145, false, (435871/1000000)⟩⟩, ⟨.polynomial 116, [3], ⟨345, false, (197061/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [32, 35, 40, 15, 7, 6, 5], ⟨347, true, (452491/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [2, 37, 38, 12, 1, 3], ⟨347, false, (437401/1000000)⟩⟩]
def state65 : List Endpoint := [⟨347, false, (437401/1000000)⟩, ⟨347, true, (452491/1000000)⟩, ⟨345, false, (197061/500000)⟩, ⟨145, false, (435871/1000000)⟩, ⟨134, false, (123261/200000)⟩, ⟨145, true, (76739/200000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : BoundsRmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBEP hBQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  exact false_of_endpoints (index := areaIndex (3,4,7))
    (l := 1) (u := 0) (low := (452491/1000000)) (high := (437401/1000000))
    hstate65 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : False := by
  have hbox := BoundsRmmpmp.bounds_hold p hc  hEHQ hAFP hAFQ hAEP hAQS
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBEP hBQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmpmpmm
