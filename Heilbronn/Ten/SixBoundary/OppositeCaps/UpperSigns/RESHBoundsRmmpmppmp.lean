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

/-! The scalar contradiction of the RE/SH route BoundsRmmpmppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.BoundsRmmpmppmp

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

def facts : List SFact := [Bracket.fact (6,3,9) false, Bracket.fact (8,9,6) false, Bracket.fact (8,9,7) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (6,2,8) true, Bracket.fact (7,0,4) true, Bracket.fact (1,6,4) true, Bracket.fact (6,0,8) true, Bracket.fact (3,7,5) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true] ++ base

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
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb16 := (Bracket.fact (6,9,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,2,8) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,4) true) :: (Bracket.fact (6,0,8) true) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (2,7,5) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 3, false, false⟩, ⟨3, .hull 5, .central false, .hull 4, false, true⟩, ⟨4, .central false, .hull 3, .hull 4, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .hull 6, .central false, .hull 4, false, true⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩]) ht8 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 3) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 4 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 3 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 8 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,9,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (8,9,7) true
    change 0 < sarea (W 8) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (8,9,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (8,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 3) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (1,8,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (8,9,6) false
    exact h
  let tb18 := (Bracket.fact (8,9,6) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (6,3,9) false) :=
    Plucker.infer_sound (p := ⟨6,0,3,8,9⟩) ht18
      (by decide : Plucker.infer ⟨6,0,3,8,9⟩ tb18 = some (Bracket.fact (6,3,9) false))
  let tb19 := (Bracket.fact (6,3,9) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨38, false, (460531675513/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨289, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨125, true, (77908353192783/251000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (75752365192783/251000000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false (43898356731/63001000000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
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
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (77908353192783/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-77908353192783/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(1,[24, 469]), (-1,[46, 249]), (-1,[49, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [[(-1,[12, 145]), (1,[14, 125]), (-1,[15, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (1,[269, 479]), (-1,[279, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 4 1 6 8 9
def clause : Clause := [[(1,[168, 349]), (-1,[689, 134]), (-1,[189, 346]), (-1,[169, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(1,[267, 149]), (-1,[679, 124]), (-1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 1 2 7 8 9
def clause : Clause := [[(1,[278, 149]), (-1,[789, 124]), (-1,[289, 147]), (-1,[279, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(-1,[35, 167]), (1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 7 9 0 2 4 6
def clause : Clause := [[(-1,[24, 679]), (-1,[246, 79]), (-1,[46, 279]), (1,[26, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := earSupportTerms (0,1,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := earSupportTerms (0,7,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (4,8,9) 6
def clause : Clause := [[(1,[489]), (-1,[468]), (-1,[689]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(-1,[34, 678]), (1,[347, 68]), (-1,[47, 368]), (-1,[37, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 6 8 3 4 1 7
def clause : Clause := [[(-1,[134, 678]), (-1,[147, 368]), (-1,[137, 468]), (1,[347, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 8 9 0 2 4 6
def clause : Clause := [[(-1,[24, 689]), (-1,[246, 89]), (-1,[46, 289]), (1,[26, 489])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.supportPent (0,3,8,6,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    signed_clause hs C25.terms (by simpa [C25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C26.terms (by
      have h := p.upper_area.1
      norm_num [C26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 1 4 8 3 false (38/125) (66/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,1,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 7 4 8 3 false (38/125) (66/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,7,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,7,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (7,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (7,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,3,8,6,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [22, 69, 59], ⟨26, false, (63/125)⟩⟩, ⟨.polynomial 1, [12, 60, 36], ⟨269, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [3, 41, 30], ⟨479, false, (353877/1000000)⟩⟩, ⟨.polynomial 3, [81, 70, 78, 75, 24], ⟨13, true, (54497/500000)⟩⟩, ⟨.polynomial 4, [81, 60, 79, 62, 17], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [74, 63, 73, 64, 27], ⟨469, true, (131143/1000000)⟩⟩, ⟨.polynomial 6, [81, 50, 73, 66, 16], ⟨14, true, (91931/500000)⟩⟩, ⟨.polynomial 7, [67, 41, 64, 46, 11], ⟨127, true, (13273/100000)⟩⟩]
def state0 : List Endpoint := [⟨127, true, (13273/100000)⟩, ⟨14, true, (91931/500000)⟩, ⟨469, true, (131143/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨13, true, (54497/500000)⟩, ⟨479, false, (353877/1000000)⟩, ⟨269, false, (138099/200000)⟩, ⟨26, false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [60, 42, 56, 47, 12], ⟨137, true, (170503/1000000)⟩⟩, ⟨.polynomial 9, [4, 46, 73, 67, 25], ⟨129, true, (111801/1000000)⟩⟩, ⟨.polynomial 10, [68, 35, 64, 4, 8], ⟨479, true, (22227/200000)⟩⟩, ⟨.polynomial 11, [35, 63, 38, 62, 40, 60, 17], ⟨168, true, (22917/200000)⟩⟩, ⟨.polynomial 12, [37, 72, 66, 52, 67, 51, 13], ⟨267, true, (71671/500000)⟩⟩, ⟨.polynomial 13, [36, 73, 66, 52, 67, 51, 14], ⟨278, true, (175383/1000000)⟩⟩, ⟨.polynomial 14, [62, 83, 81, 65, 10, 57, 32], ⟨146, true, (12171/125000)⟩⟩, ⟨.polynomial 15, [87, 54, 82, 65, 11, 57, 20], ⟨47, true, (78287/500000)⟩⟩]
def state1 : List Endpoint := [⟨47, true, (78287/500000)⟩, ⟨146, true, (12171/125000)⟩, ⟨278, true, (175383/1000000)⟩, ⟨267, true, (71671/500000)⟩, ⟨168, true, (22917/200000)⟩, ⟨479, true, (22227/200000)⟩, ⟨129, true, (111801/1000000)⟩, ⟨137, true, (170503/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [93, 47, 74, 82, 11, 58, 32], ⟨257, true, (2997/25000)⟩⟩, ⟨.polynomial 17, [89, 47, 84, 63, 13, 49, 22], ⟨67, true, (12171/125000)⟩⟩, ⟨.polynomial 18, [95, 43, 77, 81, 87, 72, 15], ⟨26, true, (122203/1000000)⟩⟩, ⟨.polynomial 19, [0, 88, 78], ⟨24, true, (308203/1000000)⟩⟩, ⟨.polynomial 20, [4, 83, 9], ⟨49, true, (360709/1000000)⟩⟩, ⟨.polynomial 21, [3, 84, 46], ⟨69, true, (35421/125000)⟩⟩, ⟨.polynomial 22, [9, 76, 47], ⟨269, true, (164671/500000)⟩⟩, ⟨.polynomial 23, [9, 77, 46], ⟨289, true, (361383/1000000)⟩⟩]
def state2 : List Endpoint := [⟨289, true, (361383/1000000)⟩, ⟨269, true, (164671/500000)⟩, ⟨69, true, (35421/125000)⟩, ⟨49, true, (360709/1000000)⟩, ⟨24, true, (308203/1000000)⟩, ⟨26, true, (122203/1000000)⟩, ⟨67, true, (12171/125000)⟩, ⟨257, true, (2997/25000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [9, 60, 12], ⟨148, true, (304953/1000000)⟩⟩, ⟨.polynomial 25, [92], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 26, [70], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,9, false⟩, [49, 86, 96, 8, 47, 43], ⟨69, false, (85893/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [50, 87, 97, 9, 23, 39], ⟨269, false, (626307/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [51, 88, 98, 10, 8, 87], ⟨469, true, (35539/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [49, 81, 99, 101, 95, 21, 69], ⟨167, true, (50861/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [46, 62, 94, 97, 100, 74, 1], ⟨467, true, (49963/500000)⟩⟩]
def state3 : List Endpoint := [⟨467, true, (49963/500000)⟩, ⟨167, true, (50861/500000)⟩, ⟨469, true, (35539/250000)⟩, ⟨269, false, (626307/1000000)⟩, ⟨69, false, (85893/125000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨148, true, (304953/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,2, false⟩, [43, 2, 9, 91, 12, 27], ⟨26, true, (126761/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [44, 3, 10, 92, 41, 34], ⟨169, false, (248473/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, true⟩, [44, 68, 26, 17, 48, 41, 7], ⟨347, false, (3373/5000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [44, 66, 89, 18, 110, 102, 99], ⟨17, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [7, 61, 90, 23, 35, 56], ⟨27, false, (238987/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [8, 62, 91, 24, 17, 106, 53], ⟨47, false, (16481/31250)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,6, true⟩, [9, 63, 92, 25, 5, 10], ⟨67, false, (92851/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [10, 64, 93, 26, 100, 82, 80], ⟨457, true, (120619/1000000)⟩⟩]
def state4 : List Endpoint := [⟨457, true, (120619/1000000)⟩, ⟨67, false, (92851/200000)⟩, ⟨47, false, (16481/31250)⟩, ⟨27, false, (238987/500000)⟩, ⟨17, true, (28993/250000)⟩, ⟨347, false, (3373/5000)⟩, ⟨169, false, (248473/500000)⟩, ⟨26, true, (126761/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨457, true, (120619/1000000)⟩, ⟨67, false, (92851/200000)⟩, ⟨47, false, (16481/31250)⟩, ⟨27, false, (238987/500000)⟩, ⟨17, true, (28993/250000)⟩, ⟨347, false, (3373/5000)⟩, ⟨169, false, (248473/500000)⟩, ⟨467, true, (49963/500000)⟩, ⟨167, true, (50861/500000)⟩, ⟨469, true, (35539/250000)⟩, ⟨269, false, (626307/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨148, true, (304953/1000000)⟩, ⟨289, true, (361383/1000000)⟩, ⟨269, true, (164671/500000)⟩, ⟨69, true, (35421/125000)⟩, ⟨24, true, (308203/1000000)⟩, ⟨47, true, (78287/500000)⟩, ⟨146, true, (12171/125000)⟩, ⟨267, true, (71671/500000)⟩, ⟨129, true, (111801/1000000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨14, true, (91931/500000)⟩, ⟨26, false, (63/125)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨38, false, (460531675513/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (75752365192783/251000000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 24, 25, 27, 30, 31, 33, 39, 40, 41, 42, 43, 44, 45, 47, 48, 49, 51, 52, 53, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 68, 71, 73, 74, 76, 79, 81, 83, 84, 85, 86, 87, 88, 89, 91, 92, 94, 98, 99, 100, 102, 103, 104, 106, 109, 110, 112, 113, 114, 115, 116, 118] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [10, 46, 64, 20, 65, 9], ⟨479, true, (388/3125)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [6, 8, 59, 63, 13, 24, 5], ⟨16, true, (3737/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [31, 53, 55, 2, 19, 80, 79], ⟨27, true, (143967/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [32, 54, 56, 3, 78, 77, 15], ⟨37, true, (81527/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [33, 55, 57, 4, 35, 15], ⟨347, false, (553619/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [34, 56, 58, 5, 33, 32], ⟨478, false, (560913/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [32, 54, 5, 59, 78, 4, 22], ⟨67, true, (69391/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,2, false⟩, [1, 54, 59, 14, 24, 4, 83], ⟨26, true, (137131/1000000)⟩⟩]
def state5 : List Endpoint := [⟨26, true, (137131/1000000)⟩, ⟨67, true, (69391/500000)⟩, ⟨478, false, (560913/1000000)⟩, ⟨347, false, (553619/1000000)⟩, ⟨37, true, (81527/250000)⟩, ⟨27, true, (143967/1000000)⟩, ⟨16, true, (3737/25000)⟩, ⟨479, true, (388/3125)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [2, 55, 60, 15, 83, 4, 81], ⟨36, true, (166269/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [3, 56, 61, 16, 72, 31, 68], ⟨136, true, (166719/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [16, 56, 58, 18, 66, 65, 64], ⟨457, true, (1997/15625)⟩⟩, ⟨.polynomial 27, [23, 50], ⟨18, true, (89717/500000)⟩⟩, ⟨.polynomial 28, [8, 51], ⟨78, true, (209731/1000000)⟩⟩, ⟨.polynomial 0, [5, 85, 79], ⟨24, true, (323131/1000000)⟩⟩, ⟨.polynomial 29, [5, 86, 76], ⟨34, true, (352269/1000000)⟩⟩, ⟨.polynomial 30, [33, 84, 14], ⟨49, true, (186867/500000)⟩⟩]
def state6 : List Endpoint := [⟨49, true, (186867/500000)⟩, ⟨34, true, (352269/1000000)⟩, ⟨24, true, (323131/1000000)⟩, ⟨78, true, (209731/1000000)⟩, ⟨18, true, (89717/500000)⟩, ⟨457, true, (1997/15625)⟩, ⟨136, true, (166719/1000000)⟩, ⟨36, true, (166269/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 31, [87, 20, 67], ⟨15, true, (75493/250000)⟩⟩, ⟨.polynomial 32, [10, 86, 63], ⟨69, true, (162391/500000)⟩⟩, ⟨.polynomial 33, [5, 87, 62], ⟨89, true, (395731/1000000)⟩⟩, ⟨.polynomial 34, [81, 77, 26], ⟨347, true, (142963/500000)⟩⟩, ⟨.polynomial 35, [9, 73, 71], ⟨145, true, (19613/62500)⟩⟩, ⟨.polynomial 2, [74, 20, 69], ⟨149, true, (3877/12500)⟩⟩, ⟨.polynomial 36, [74, 31, 67], ⟨489, true, (82039/250000)⟩⟩, ⟨.polynomial 4, [9, 44, 100, 88, 59], ⟨29, true, (114853/1000000)⟩⟩]
def state7 : List Endpoint := [⟨29, true, (114853/1000000)⟩, ⟨489, true, (82039/250000)⟩, ⟨149, true, (3877/12500)⟩, ⟨145, true, (19613/62500)⟩, ⟨347, true, (142963/500000)⟩, ⟨89, true, (395731/1000000)⟩, ⟨69, true, (162391/500000)⟩, ⟨15, true, (75493/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 5, [96, 89, 8, 90, 67], ⟨469, true, (143911/1000000)⟩⟩, ⟨.polynomial 37, [37, 4, 8, 88, 55], ⟨14, true, (64603/250000)⟩⟩, ⟨.polynomial 38, [94, 3, 40, 87, 61], ⟨389, true, (97163/1000000)⟩⟩, ⟨.polynomial 9, [3, 5, 97, 92, 65], ⟨129, true, (119969/1000000)⟩⟩, ⟨.polynomial 10, [93, 74, 92, 3, 38], ⟨479, true, (6221/50000)⟩⟩, ⟨.polynomial 12, [75, 96, 93, 48, 44, 82, 55], ⟨267, true, (152767/1000000)⟩⟩, ⟨.polynomial 13, [74, 97, 44, 83, 94, 43, 56], ⟨278, true, (38809/200000)⟩⟩, ⟨.polynomial 14, [91, 103, 14, 93, 43, 86, 71], ⟨146, true, (29461/250000)⟩⟩]
def state8 : List Endpoint := [⟨146, true, (29461/250000)⟩, ⟨278, true, (38809/200000)⟩, ⟨267, true, (152767/1000000)⟩, ⟨479, true, (6221/50000)⟩, ⟨129, true, (119969/1000000)⟩, ⟨389, true, (97163/1000000)⟩, ⟨14, true, (64603/250000)⟩, ⟨469, true, (143911/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨146, true, (29461/250000)⟩, ⟨278, true, (38809/200000)⟩, ⟨267, true, (152767/1000000)⟩, ⟨479, true, (6221/50000)⟩, ⟨129, true, (119969/1000000)⟩, ⟨389, true, (97163/1000000)⟩, ⟨14, true, (64603/250000)⟩, ⟨29, true, (114853/1000000)⟩, ⟨145, true, (19613/62500)⟩, ⟨347, true, (142963/500000)⟩, ⟨89, true, (395731/1000000)⟩, ⟨69, true, (162391/500000)⟩, ⟨15, true, (75493/250000)⟩, ⟨34, true, (352269/1000000)⟩, ⟨24, true, (323131/1000000)⟩, ⟨18, true, (89717/500000)⟩, ⟨457, true, (1997/15625)⟩, ⟨136, true, (166719/1000000)⟩, ⟨478, false, (560913/1000000)⟩, ⟨347, false, (553619/1000000)⟩, ⟨37, true, (81527/250000)⟩, ⟨67, false, (92851/200000)⟩, ⟨47, false, (16481/31250)⟩, ⟨27, false, (238987/500000)⟩, ⟨17, true, (28993/250000)⟩, ⟨13, true, (279/1000)⟩, ⟨289, true, (361383/1000000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨26, false, (63/125)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨38, false, (460531675513/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 26, 27, 28, 33, 34, 35, 36, 44, 46, 54, 56, 57, 58, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 109, 111] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 15, [74, 55, 12, 9, 25, 16, 32], ⟨47, true, (195391/1000000)⟩⟩, ⟨.polynomial 16, [15, 52, 66, 72, 8, 17, 41], ⟨257, true, (130877/1000000)⟩⟩, ⟨.polynomial 39, [15, 51, 1, 60, 22, 56, 21], ⟨68, true, (7339/50000)⟩⟩, ⟨.polynomial 40, [66, 52, 58, 61, 30, 57, 22], ⟨168, true, (60779/500000)⟩⟩, ⟨.polynomial 41, [18, 51, 70, 14, 76, 30, 33], ⟨26, true, (144179/1000000)⟩⟩, ⟨.polynomial 19, [0, 77, 71], ⟨24, true, (330179/1000000)⟩⟩, ⟨.polynomial 42, [78, 3, 60], ⟨48, true, (16639/50000)⟩⟩, ⟨.polynomial 20, [6, 76, 10], ⟨49, true, (412811/1000000)⟩⟩]
def state9 : List Endpoint := [⟨49, true, (412811/1000000)⟩, ⟨48, true, (16639/50000)⟩, ⟨24, true, (330179/1000000)⟩, ⟨26, true, (144179/1000000)⟩, ⟨168, true, (60779/500000)⟩, ⟨68, true, (7339/50000)⟩, ⟨257, true, (130877/1000000)⟩, ⟨47, true, (195391/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 43, [44, 72, 11], ⟨247, false, (26363/40000)⟩⟩, ⟨.polynomial 22, [11, 73, 57], ⟨269, true, (338767/1000000)⟩⟩, ⟨.polynomial 23, [11, 74, 56], ⟨289, true, (76009/200000)⟩⟩, ⟨.polynomial 24, [11, 65, 7], ⟨148, true, (166201/500000)⟩⟩, ⟨.polynomial 44, [32, 33], ⟨36, true, (89057/500000)⟩⟩, ⟨.polynomial 25, [25], ⟨13, true, (75493/250000)⟩⟩, ⟨.polynomial 26, [22], ⟨134, false, (42887/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [60, 81, 87, 10, 22, 51], ⟨269, false, (312371/500000)⟩⟩]
def state10 : List Endpoint := [⟨269, false, (312371/500000)⟩, ⟨134, false, (42887/62500)⟩, ⟨13, true, (75493/250000)⟩, ⟨36, true, (89057/500000)⟩, ⟨148, true, (166201/500000)⟩, ⟨289, true, (76009/200000)⟩, ⟨269, true, (338767/1000000)⟩, ⟨247, false, (26363/40000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [61, 82, 88, 11, 8, 81], ⟨469, true, (74589/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [60, 79, 89, 4, 41, 44, 72], ⟨167, true, (26077/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [57, 69, 87, 89, 90, 75, 1], ⟨467, true, (25229/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [10, 0, 21, 85, 42, 41], ⟨67, false, (445407/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [56, 3, 10, 86, 88, 81, 25], ⟨368, true, (93441/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [57, 4, 11, 87, 55, 51], ⟨169, false, (62081/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [57, 73, 86, 20, 97, 34, 92], ⟨17, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [7, 71, 87, 25, 51, 67], ⟨27, false, (95547/200000)⟩⟩]
def state11 : List Endpoint := [⟨27, false, (95547/200000)⟩, ⟨17, true, (118809/1000000)⟩, ⟨169, false, (62081/125000)⟩, ⟨368, true, (93441/1000000)⟩, ⟨67, false, (445407/1000000)⟩, ⟨467, true, (25229/250000)⟩, ⟨167, true, (26077/250000)⟩, ⟨469, true, (74589/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [8, 72, 88, 26, 18, 96, 64], ⟨47, false, (523351/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [9, 73, 89, 27, 90, 8], ⟨479, true, (31379/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [11, 26, 43, 88, 102, 20, 101], ⟨26, true, (241/1600)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [46, 8, 86, 89, 13, 33, 4], ⟨16, true, (5489/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [59, 81, 83, 44, 41, 102, 14], ⟨37, true, (349859/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [60, 82, 84, 45, 62, 14], ⟨347, false, (530803/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [60, 80, 4, 85, 102, 2, 41], ⟨67, true, (152141/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [61, 81, 5, 86, 24, 46, 41], ⟨78, true, (243109/1000000)⟩⟩]
def state12 : List Endpoint := [⟨78, true, (243109/1000000)⟩, ⟨67, true, (152141/1000000)⟩, ⟨347, false, (530803/1000000)⟩, ⟨37, true, (349859/1000000)⟩, ⟨16, true, (5489/31250)⟩, ⟨26, true, (241/1600)⟩, ⟨479, true, (31379/250000)⟩, ⟨47, false, (523351/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨78, true, (243109/1000000)⟩, ⟨67, true, (152141/1000000)⟩, ⟨347, false, (530803/1000000)⟩, ⟨37, true, (349859/1000000)⟩, ⟨26, true, (241/1600)⟩, ⟨479, true, (31379/250000)⟩, ⟨47, false, (523351/1000000)⟩, ⟨27, false, (95547/200000)⟩, ⟨17, true, (118809/1000000)⟩, ⟨169, false, (62081/125000)⟩, ⟨368, true, (93441/1000000)⟩, ⟨67, false, (445407/1000000)⟩, ⟨467, true, (25229/250000)⟩, ⟨167, true, (26077/250000)⟩, ⟨469, true, (74589/500000)⟩, ⟨269, false, (312371/500000)⟩, ⟨13, true, (75493/250000)⟩, ⟨148, true, (166201/500000)⟩, ⟨289, true, (76009/200000)⟩, ⟨269, true, (338767/1000000)⟩, ⟨47, true, (195391/1000000)⟩, ⟨146, true, (29461/250000)⟩, ⟨129, true, (119969/1000000)⟩, ⟨145, true, (19613/62500)⟩, ⟨34, true, (352269/1000000)⟩, ⟨136, true, (166719/1000000)⟩, ⟨478, false, (560913/1000000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨26, false, (63/125)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨38, false, (460531675513/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 31, 32, 36, 40, 45, 49, 50, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [26, 49, 54, 12, 24, 3, 72], ⟨36, true, (89287/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [10, 49, 51, 14, 24, 58, 57], ⟨457, true, (134347/1000000)⟩⟩, ⟨.polynomial 27, [18, 43], ⟨18, true, (194209/1000000)⟩⟩, ⟨.polynomial 0, [7, 74, 68], ⟨24, true, (2693/8000)⟩⟩, ⟨.polynomial 29, [3, 75, 65], ⟨34, true, (182287/500000)⟩⟩, ⟨.polynomial 30, [25, 73, 10], ⟨49, true, (413907/1000000)⟩⟩, ⟨.polynomial 31, [76, 14, 59], ⟨15, true, (304809/1000000)⟩⟩, ⟨.polynomial 32, [8, 75, 55], ⟨69, true, (338141/1000000)⟩⟩]
def state13 : List Endpoint := [⟨69, true, (338141/1000000)⟩, ⟨15, true, (304809/1000000)⟩, ⟨49, true, (413907/1000000)⟩, ⟨34, true, (182287/500000)⟩, ⟨24, true, (2693/8000)⟩, ⟨18, true, (194209/1000000)⟩, ⟨457, true, (134347/1000000)⟩, ⟨36, true, (89287/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 33, [8, 76, 54], ⟨89, true, (429109/1000000)⟩⟩, ⟨.polynomial 34, [70, 67, 21], ⟨347, true, (71729/250000)⟩⟩, ⟨.polynomial 35, [8, 65, 63], ⟨145, true, (320347/1000000)⟩⟩, ⟨.polynomial 2, [66, 16, 61], ⟨149, true, (77879/250000)⟩⟩, ⟨.polynomial 36, [66, 26, 59], ⟨489, true, (167589/500000)⟩⟩, ⟨.polynomial 4, [9, 35, 87, 77, 51], ⟨29, true, (119711/1000000)⟩⟩, ⟨.polynomial 5, [85, 78, 8, 79, 59], ⟨469, true, (74663/500000)⟩⟩, ⟨.polynomial 37, [31, 4, 8, 77, 47], ⟨14, true, (135189/500000)⟩⟩]
def state14 : List Endpoint := [⟨14, true, (135189/500000)⟩, ⟨469, true, (74663/500000)⟩, ⟨29, true, (119711/1000000)⟩, ⟨489, true, (167589/500000)⟩, ⟨149, true, (77879/250000)⟩, ⟨145, true, (320347/1000000)⟩, ⟨347, true, (71729/250000)⟩, ⟨89, true, (429109/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 38, [83, 3, 34, 76, 53], ⟨389, true, (100783/1000000)⟩⟩, ⟨.polynomial 9, [3, 5, 86, 81, 57], ⟨129, true, (7623/62500)⟩⟩, ⟨.polynomial 10, [82, 66, 81, 3, 33], ⟨479, true, (62769/500000)⟩⟩, ⟨.polynomial 12, [67, 85, 82, 40, 38, 74, 49], ⟨267, true, (157917/1000000)⟩⟩, ⟨.polynomial 13, [66, 86, 38, 75, 83, 37, 50], ⟨278, true, (50497/250000)⟩⟩, ⟨.polynomial 14, [80, 92, 14, 82, 37, 78, 63], ⟨146, true, (60291/500000)⟩⟩, ⟨.polynomial 15, [95, 77, 15, 12, 38, 20, 54], ⟨47, true, (202263/1000000)⟩⟩, ⟨.polynomial 16, [19, 74, 87, 93, 9, 21, 63], ⟨257, true, (134061/1000000)⟩⟩]
def state15 : List Endpoint := [⟨257, true, (134061/1000000)⟩, ⟨47, true, (202263/1000000)⟩, ⟨146, true, (60291/500000)⟩, ⟨278, true, (50497/250000)⟩, ⟨267, true, (157917/1000000)⟩, ⟨479, true, (62769/500000)⟩, ⟨129, true, (7623/62500)⟩, ⟨389, true, (100783/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 39, [19, 73, 1, 34, 27, 78, 26], ⟨68, true, (80389/500000)⟩⟩, ⟨.polynomial 40, [87, 74, 80, 35, 52, 79, 27], ⟨168, true, (126861/1000000)⟩⟩, ⟨.polynomial 41, [22, 73, 91, 17, 97, 44, 55], ⟨26, true, (76463/500000)⟩⟩, ⟨.polynomial 19, [0, 98, 92], ⟨24, true, (169463/500000)⟩⟩, ⟨.polynomial 42, [99, 3, 82], ⟨48, true, (173389/500000)⟩⟩, ⟨.polynomial 20, [6, 97, 10], ⟨49, true, (420801/1000000)⟩⟩, ⟨.polynomial 43, [66, 93, 11], ⟨247, false, (657957/1000000)⟩⟩, ⟨.polynomial 22, [11, 94, 79], ⟨269, true, (343917/1000000)⟩⟩]
def state16 : List Endpoint := [⟨269, true, (343917/1000000)⟩, ⟨247, false, (657957/1000000)⟩, ⟨49, true, (420801/1000000)⟩, ⟨48, true, (173389/500000)⟩, ⟨24, true, (169463/500000)⟩, ⟨26, true, (76463/500000)⟩, ⟨168, true, (126861/1000000)⟩, ⟨68, true, (80389/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 23, [11, 95, 78], ⟨289, true, (96997/250000)⟩⟩, ⟨.polynomial 24, [11, 87, 7], ⟨148, true, (340443/1000000)⟩⟩, ⟨.polynomial 44, [37, 45], ⟨36, true, (49383/250000)⟩⟩, ⟨.polynomial 25, [28], ⟨13, true, (304809/1000000)⟩⟩, ⟨.polynomial 26, [25], ⟨134, false, (679653/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [82, 102, 108, 10, 23, 73], ⟨269, false, (624087/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [83, 103, 109, 11, 8, 102], ⟨469, true, (30051/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [82, 100, 110, 4, 47, 66, 94], ⟨167, true, (104627/1000000)⟩⟩]
def state17 : List Endpoint := [⟨167, true, (104627/1000000)⟩, ⟨469, true, (30051/200000)⟩, ⟨269, false, (624087/1000000)⟩, ⟨134, false, (679653/1000000)⟩, ⟨13, true, (304809/1000000)⟩, ⟨36, true, (49383/250000)⟩, ⟨148, true, (340443/1000000)⟩, ⟨289, true, (96997/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨167, true, (104627/1000000)⟩, ⟨469, true, (30051/200000)⟩, ⟨269, false, (624087/1000000)⟩, ⟨134, false, (679653/1000000)⟩, ⟨13, true, (304809/1000000)⟩, ⟨36, true, (49383/250000)⟩, ⟨148, true, (340443/1000000)⟩, ⟨289, true, (96997/250000)⟩, ⟨269, true, (343917/1000000)⟩, ⟨247, false, (657957/1000000)⟩, ⟨48, true, (173389/500000)⟩, ⟨24, true, (169463/500000)⟩, ⟨257, true, (134061/1000000)⟩, ⟨47, true, (202263/1000000)⟩, ⟨146, true, (60291/500000)⟩, ⟨267, true, (157917/1000000)⟩, ⟨129, true, (7623/62500)⟩, ⟨389, true, (100783/1000000)⟩, ⟨14, true, (135189/500000)⟩, ⟨145, true, (320347/1000000)⟩, ⟨89, true, (429109/1000000)⟩, ⟨69, true, (338141/1000000)⟩, ⟨15, true, (304809/1000000)⟩, ⟨34, true, (182287/500000)⟩, ⟨18, true, (194209/1000000)⟩, ⟨457, true, (134347/1000000)⟩, ⟨347, false, (530803/1000000)⟩, ⟨47, false, (523351/1000000)⟩, ⟨27, false, (95547/200000)⟩, ⟨136, true, (166719/1000000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨26, false, (63/125)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨38, false, (460531675513/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 16, 17, 18, 20, 22, 23, 24, 29, 31, 32, 33, 35, 37, 38, 42, 46, 47, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [42, 54, 71, 73, 74, 60, 1], ⟨467, true, (101067/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [10, 0, 16, 69, 29, 28], ⟨67, false, (442371/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [41, 3, 10, 70, 72, 65, 19], ⟨368, true, (3753/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [42, 4, 11, 71, 40, 36], ⟨169, false, (99297/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [42, 58, 70, 16, 80, 26, 76], ⟨17, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [7, 56, 71, 20, 36, 52], ⟨27, false, (95527/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [8, 57, 72, 21, 17, 80, 49], ⟨47, false, (13043/25000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [9, 58, 73, 22, 74, 8], ⟨479, true, (7863/62500)⟩⟩]
def state18 : List Endpoint := [⟨479, true, (7863/62500)⟩, ⟨47, false, (13043/25000)⟩, ⟨27, false, (95527/200000)⟩, ⟨17, true, (2979/25000)⟩, ⟨169, false, (99297/200000)⟩, ⟨368, true, (3753/40000)⟩, ⟨67, false, (442371/1000000)⟩, ⟨467, true, (101067/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [11, 22, 37, 72, 85, 19, 84], ⟨26, true, (6133/40000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [35, 8, 70, 73, 13, 27, 4], ⟨16, true, (90501/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [44, 66, 68, 35, 33, 85, 14], ⟨37, true, (353839/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [45, 67, 69, 36, 47, 14], ⟨347, false, (526517/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [45, 65, 4, 70, 86, 2, 33], ⟨67, true, (31147/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [46, 66, 5, 71, 23, 37, 33], ⟨78, true, (130477/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [10, 65, 67, 14, 33, 74, 73], ⟨457, true, (27117/200000)⟩⟩, ⟨.polynomial 27, [19, 59], ⟨18, true, (196033/1000000)⟩⟩]
def state19 : List Endpoint := [⟨18, true, (196033/1000000)⟩, ⟨457, true, (27117/200000)⟩, ⟨78, true, (130477/500000)⟩, ⟨67, true, (31147/200000)⟩, ⟨347, false, (526517/1000000)⟩, ⟨37, true, (353839/1000000)⟩, ⟨16, true, (90501/500000)⟩, ⟨26, true, (6133/40000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 0, [7, 90, 84], ⟨24, true, (13573/40000)⟩⟩, ⟨.polynomial 29, [22, 91, 81], ⟨34, true, (95883/250000)⟩⟩, ⟨.polynomial 30, [31, 89, 10], ⟨49, true, (421071/1000000)⟩⟩, ⟨.polynomial 31, [92, 14, 75], ⟨15, true, (7629/25000)⟩⟩, ⟨.polynomial 32, [7, 91, 71], ⟨69, true, (68347/200000)⟩⟩, ⟨.polynomial 33, [7, 92, 70], ⟨89, true, (223477/500000)⟩⟩, ⟨.polynomial 34, [86, 83, 21], ⟨347, true, (287067/1000000)⟩⟩, ⟨.polynomial 35, [8, 81, 79], ⟨145, true, (64317/200000)⟩⟩]
def state20 : List Endpoint := [⟨145, true, (64317/200000)⟩, ⟨347, true, (287067/1000000)⟩, ⟨89, true, (223477/500000)⟩, ⟨69, true, (68347/200000)⟩, ⟨15, true, (7629/25000)⟩, ⟨49, true, (421071/1000000)⟩, ⟨34, true, (95883/250000)⟩, ⟨24, true, (13573/40000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 2, [82, 16, 77], ⟨149, true, (4872/15625)⟩⟩, ⟨.polynomial 36, [82, 26, 75], ⟨489, true, (67251/200000)⟩⟩, ⟨.polynomial 4, [9, 42, 102, 93, 67], ⟨29, true, (24171/200000)⟩⟩, ⟨.polynomial 5, [101, 94, 8, 95, 75], ⟨469, true, (37573/250000)⟩⟩, ⟨.polynomial 37, [32, 4, 8, 93, 63], ⟨14, true, (27203/100000)⟩⟩, ⟨.polynomial 38, [99, 3, 36, 92, 69], ⟨389, true, (51027/500000)⟩⟩, ⟨.polynomial 9, [3, 5, 102, 97, 73], ⟨129, true, (122437/1000000)⟩⟩, ⟨.polynomial 10, [98, 82, 97, 3, 33], ⟨479, true, (62907/500000)⟩⟩]
def state21 : List Endpoint := [⟨479, true, (62907/500000)⟩, ⟨129, true, (122437/1000000)⟩, ⟨389, true, (51027/500000)⟩, ⟨14, true, (27203/100000)⟩, ⟨469, true, (37573/250000)⟩, ⟨29, true, (24171/200000)⟩, ⟨489, true, (67251/200000)⟩, ⟨149, true, (4872/15625)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨479, true, (62907/500000)⟩, ⟨129, true, (122437/1000000)⟩, ⟨389, true, (51027/500000)⟩, ⟨14, true, (27203/100000)⟩, ⟨29, true, (24171/200000)⟩, ⟨145, true, (64317/200000)⟩, ⟨347, true, (287067/1000000)⟩, ⟨89, true, (223477/500000)⟩, ⟨69, true, (68347/200000)⟩, ⟨15, true, (7629/25000)⟩, ⟨34, true, (95883/250000)⟩, ⟨24, true, (13573/40000)⟩, ⟨18, true, (196033/1000000)⟩, ⟨457, true, (27117/200000)⟩, ⟨347, false, (526517/1000000)⟩, ⟨37, true, (353839/1000000)⟩, ⟨47, false, (13043/25000)⟩, ⟨27, false, (95527/200000)⟩, ⟨17, true, (2979/25000)⟩, ⟨368, true, (3753/40000)⟩, ⟨67, false, (442371/1000000)⟩, ⟨13, true, (304809/1000000)⟩, ⟨148, true, (340443/1000000)⟩, ⟨289, true, (96997/250000)⟩, ⟨269, true, (343917/1000000)⟩, ⟨146, true, (60291/500000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨26, false, (63/125)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨38, false, (460531675513/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 5, 8, 9, 10, 11, 12, 14, 15, 16, 17, 20, 21, 25, 26, 27, 29, 30, 36, 38, 39, 40, 46, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 12, [47, 65, 62, 25, 24, 54, 29], ⟨267, true, (39819/250000)⟩⟩, ⟨.polynomial 13, [46, 66, 24, 55, 63, 23, 30], ⟨278, true, (102371/500000)⟩⟩, ⟨.polynomial 14, [60, 72, 11, 62, 23, 58, 43], ⟨146, true, (3023/25000)⟩⟩, ⟨.polynomial 15, [74, 57, 12, 9, 24, 16, 34], ⟨47, true, (6353/31250)⟩⟩, ⟨.polynomial 16, [15, 54, 67, 73, 8, 17, 43], ⟨257, true, (5389/40000)⟩⟩, ⟨.polynomial 39, [15, 53, 1, 24, 20, 58, 19], ⟨68, true, (16647/100000)⟩⟩, ⟨.polynomial 40, [67, 54, 60, 25, 32, 59, 20], ⟨168, true, (127961/1000000)⟩⟩, ⟨.polynomial 41, [18, 53, 71, 14, 77, 30, 35], ⟨26, true, (19591/125000)⟩⟩]
def state22 : List Endpoint := [⟨26, true, (19591/125000)⟩, ⟨168, true, (127961/1000000)⟩, ⟨68, true, (16647/100000)⟩, ⟨257, true, (5389/40000)⟩, ⟨47, true, (6353/31250)⟩, ⟨146, true, (3023/25000)⟩, ⟨278, true, (102371/500000)⟩, ⟨267, true, (39819/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 19, [0, 78, 72], ⟨24, true, (42841/125000)⟩⟩, ⟨.polynomial 42, [79, 3, 62], ⟨48, true, (35247/100000)⟩⟩, ⟨.polynomial 20, [6, 77, 10], ⟨49, true, (42211/100000)⟩⟩, ⟨.polynomial 43, [46, 73, 11], ⟨247, false, (657681/1000000)⟩⟩, ⟨.polynomial 22, [11, 74, 59], ⟨269, true, (86319/250000)⟩⟩, ⟨.polynomial 23, [11, 75, 58], ⟨289, true, (195371/500000)⟩⟩, ⟨.polynomial 24, [11, 67, 7], ⟨148, true, (341881/1000000)⟩⟩, ⟨.polynomial 44, [30, 35], ⟨36, true, (20083/100000)⟩⟩]
def state23 : List Endpoint := [⟨36, true, (20083/100000)⟩, ⟨148, true, (341881/1000000)⟩, ⟨289, true, (195371/500000)⟩, ⟨269, true, (86319/250000)⟩, ⟨247, false, (657681/1000000)⟩, ⟨49, true, (42211/100000)⟩, ⟨48, true, (35247/100000)⟩, ⟨24, true, (42841/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 25, [25], ⟨13, true, (7629/25000)⟩⟩, ⟨.polynomial 26, [22], ⟨134, false, (135683/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [62, 82, 88, 10, 22, 53], ⟨269, false, (623933/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [63, 83, 89, 11, 8, 82], ⟨469, true, (4701/31250)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [62, 80, 90, 4, 38, 46, 74], ⟨167, true, (52333/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [59, 71, 88, 90, 91, 77, 1], ⟨467, true, (25273/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [10, 0, 21, 86, 39, 38], ⟨67, false, (44117/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [58, 3, 10, 87, 89, 82, 25], ⟨368, true, (2349/25000)⟩⟩]
def state24 : List Endpoint := [⟨368, true, (2349/25000)⟩, ⟨67, false, (44117/100000)⟩, ⟨467, true, (25273/250000)⟩, ⟨167, true, (52333/500000)⟩, ⟨469, true, (4701/31250)⟩, ⟨269, false, (623933/1000000)⟩, ⟨134, false, (135683/200000)⟩, ⟨13, true, (7629/25000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [59, 4, 11, 88, 57, 53], ⟨169, false, (248221/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [59, 75, 87, 20, 97, 34, 93], ⟨17, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [7, 73, 88, 25, 53, 69], ⟨27, false, (477611/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [8, 74, 89, 26, 18, 97, 66], ⟨47, false, (130269/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [9, 75, 90, 27, 91, 8], ⟨479, true, (62933/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [43, 7, 86, 89, 12, 32, 3], ⟨16, true, (181901/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [60, 82, 84, 43, 40, 101, 13], ⟨37, true, (71467/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [61, 83, 85, 44, 63, 13], ⟨347, false, (262853/500000)⟩⟩]
def state25 : List Endpoint := [⟨347, false, (262853/500000)⟩, ⟨37, true, (71467/200000)⟩, ⟨16, true, (181901/1000000)⟩, ⟨479, true, (62933/500000)⟩, ⟨47, false, (130269/250000)⟩, ⟨27, false, (477611/1000000)⟩, ⟨17, true, (119203/1000000)⟩, ⟨169, false, (248221/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [61, 81, 3, 86, 102, 2, 40], ⟨67, true, (156573/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [62, 82, 4, 87, 23, 45, 40], ⟨78, true, (53241/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [9, 81, 83, 13, 39, 90, 89], ⟨457, true, (135821/1000000)⟩⟩, ⟨.polynomial 27, [18, 75], ⟨18, true, (196259/1000000)⟩⟩, ⟨.polynomial 29, [20, 106, 96], ⟨34, true, (38683/100000)⟩⟩, ⟨.polynomial 30, [33, 104, 8], ⟨49, true, (211081/500000)⟩⟩, ⟨.polynomial 31, [107, 12, 90], ⟨15, true, (305203/1000000)⟩⟩, ⟨.polynomial 32, [6, 106, 86], ⟨69, true, (342573/1000000)⟩⟩]
def state26 : List Endpoint := [⟨69, true, (342573/1000000)⟩, ⟨15, true, (305203/1000000)⟩, ⟨49, true, (211081/500000)⟩, ⟨34, true, (38683/100000)⟩, ⟨18, true, (196259/1000000)⟩, ⟨457, true, (135821/1000000)⟩, ⟨78, true, (53241/200000)⟩, ⟨67, true, (156573/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨69, true, (342573/1000000)⟩, ⟨15, true, (305203/1000000)⟩, ⟨49, true, (211081/500000)⟩, ⟨34, true, (38683/100000)⟩, ⟨18, true, (196259/1000000)⟩, ⟨457, true, (135821/1000000)⟩, ⟨78, true, (53241/200000)⟩, ⟨347, false, (262853/500000)⟩, ⟨37, true, (71467/200000)⟩, ⟨479, true, (62933/500000)⟩, ⟨47, false, (130269/250000)⟩, ⟨27, false, (477611/1000000)⟩, ⟨17, true, (119203/1000000)⟩, ⟨368, true, (2349/25000)⟩, ⟨67, false, (44117/100000)⟩, ⟨467, true, (25273/250000)⟩, ⟨469, true, (4701/31250)⟩, ⟨269, false, (623933/1000000)⟩, ⟨13, true, (7629/25000)⟩, ⟨148, true, (341881/1000000)⟩, ⟨289, true, (195371/500000)⟩, ⟨269, true, (86319/250000)⟩, ⟨24, true, (42841/125000)⟩, ⟨146, true, (3023/25000)⟩, ⟨129, true, (122437/1000000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨26, false, (63/125)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨38, false, (460531675513/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 16, 17, 18, 20, 21, 23, 25, 26, 27, 31, 37, 41, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 33, [6, 66, 44], ⟨89, true, (90441/200000)⟩⟩, ⟨.polynomial 34, [60, 57, 16], ⟨347, true, (71773/250000)⟩⟩, ⟨.polynomial 35, [7, 55, 53], ⟨145, true, (321821/1000000)⟩⟩, ⟨.polynomial 2, [56, 12, 51], ⟨149, true, (155933/500000)⟩⟩, ⟨.polynomial 36, [56, 20, 49], ⟨489, true, (21027/62500)⟩⟩, ⟨.polynomial 4, [27, 29, 76, 67, 41], ⟨29, true, (15189/125000)⟩⟩, ⟨.polynomial 5, [75, 68, 8, 69, 49], ⟨469, true, (150439/1000000)⟩⟩, ⟨.polynomial 37, [25, 4, 8, 67, 37], ⟨14, true, (34033/125000)⟩⟩]
def state27 : List Endpoint := [⟨14, true, (34033/125000)⟩, ⟨469, true, (150439/1000000)⟩, ⟨29, true, (15189/125000)⟩, ⟨489, true, (21027/62500)⟩, ⟨149, true, (155933/500000)⟩, ⟨145, true, (321821/1000000)⟩, ⟨347, true, (71773/250000)⟩, ⟨89, true, (90441/200000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 38, [73, 3, 28, 66, 43], ⟨389, true, (102467/1000000)⟩⟩, ⟨.polynomial 9, [3, 5, 76, 71, 47], ⟨129, true, (122691/1000000)⟩⟩, ⟨.polynomial 10, [72, 56, 71, 3, 27], ⟨479, true, (125867/1000000)⟩⟩, ⟨.polynomial 12, [57, 75, 72, 34, 32, 64, 39], ⟨267, true, (159569/1000000)⟩⟩, ⟨.polynomial 13, [56, 76, 32, 65, 73, 31, 40], ⟨278, true, (25683/125000)⟩⟩, ⟨.polynomial 14, [70, 82, 14, 72, 31, 68, 53], ⟨146, true, (60481/500000)⟩⟩, ⟨.polynomial 15, [84, 67, 15, 12, 32, 19, 44], ⟨47, true, (40691/200000)⟩⟩, ⟨.polynomial 16, [37, 64, 77, 83, 9, 20, 53], ⟨257, true, (67623/500000)⟩⟩]
def state28 : List Endpoint := [⟨257, true, (67623/500000)⟩, ⟨47, true, (40691/200000)⟩, ⟨146, true, (60481/500000)⟩, ⟨278, true, (25683/125000)⟩, ⟨267, true, (159569/1000000)⟩, ⟨479, true, (125867/1000000)⟩, ⟨129, true, (122691/1000000)⟩, ⟨389, true, (102467/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 39, [19, 63, 1, 29, 24, 68, 23], ⟨68, true, (16801/100000)⟩⟩, ⟨.polynomial 40, [77, 64, 70, 30, 42, 69, 24], ⟨168, true, (64091/500000)⟩⟩, ⟨.polynomial 41, [40, 63, 81, 17, 87, 38, 45], ⟨26, true, (158251/1000000)⟩⟩, ⟨.polynomial 19, [0, 88, 82], ⟨24, true, (344251/1000000)⟩⟩, ⟨.polynomial 42, [89, 3, 72], ⟨48, true, (35401/100000)⟩⟩, ⟨.polynomial 20, [6, 87, 10], ⟨49, true, (211161/500000)⟩⟩, ⟨.polynomial 43, [56, 83, 11], ⟨247, false, (164407/250000)⟩⟩, ⟨.polynomial 22, [11, 84, 69], ⟨269, true, (345569/1000000)⟩⟩]
def state29 : List Endpoint := [⟨269, true, (345569/1000000)⟩, ⟨247, false, (164407/250000)⟩, ⟨49, true, (211161/500000)⟩, ⟨48, true, (35401/100000)⟩, ⟨24, true, (344251/1000000)⟩, ⟨26, true, (158251/1000000)⟩, ⟨168, true, (64091/500000)⟩, ⟨68, true, (16801/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 23, [11, 85, 68], ⟨289, true, (48933/125000)⟩⟩, ⟨.polynomial 24, [11, 77, 7], ⟨148, true, (5346/15625)⟩⟩, ⟨.polynomial 44, [34, 40], ⟨36, true, (203233/1000000)⟩⟩, ⟨.polynomial 25, [28], ⟨13, true, (305203/1000000)⟩⟩, ⟨.polynomial 26, [25], ⟨134, false, (678179/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [72, 92, 98, 10, 23, 63], ⟨269, false, (124769/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [73, 93, 99, 11, 8, 92], ⟨469, true, (7523/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [72, 90, 100, 4, 43, 56, 84], ⟨167, true, (104671/1000000)⟩⟩]
def state30 : List Endpoint := [⟨167, true, (104671/1000000)⟩, ⟨469, true, (7523/50000)⟩, ⟨269, false, (124769/200000)⟩, ⟨134, false, (678179/1000000)⟩, ⟨13, true, (305203/1000000)⟩, ⟨36, true, (203233/1000000)⟩, ⟨148, true, (5346/15625)⟩, ⟨289, true, (48933/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [69, 81, 98, 100, 101, 87, 1], ⟨467, true, (12637/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [10, 0, 21, 96, 44, 43], ⟨67, false, (220353/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [68, 3, 10, 97, 99, 92, 25], ⟨368, true, (23501/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [69, 4, 11, 98, 67, 63], ⟨169, false, (496433/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [69, 85, 97, 20, 107, 37, 103], ⟨17, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [7, 83, 98, 25, 63, 79], ⟨27, false, (238799/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [8, 84, 99, 26, 18, 107, 76], ⟨47, false, (104161/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [9, 85, 100, 27, 101, 8], ⟨479, true, (1967/15625)⟩⟩]
def state31 : List Endpoint := [⟨479, true, (1967/15625)⟩, ⟨47, false, (104161/200000)⟩, ⟨27, false, (238799/500000)⟩, ⟨17, true, (14901/125000)⟩, ⟨169, false, (496433/1000000)⟩, ⟨368, true, (23501/250000)⟩, ⟨67, false, (220353/500000)⟩, ⟨467, true, (12637/125000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨479, true, (1967/15625)⟩, ⟨47, false, (104161/200000)⟩, ⟨27, false, (238799/500000)⟩, ⟨17, true, (14901/125000)⟩, ⟨169, false, (496433/1000000)⟩, ⟨368, true, (23501/250000)⟩, ⟨67, false, (220353/500000)⟩, ⟨467, true, (12637/125000)⟩, ⟨167, true, (104671/1000000)⟩, ⟨469, true, (7523/50000)⟩, ⟨134, false, (678179/1000000)⟩, ⟨13, true, (305203/1000000)⟩, ⟨36, true, (203233/1000000)⟩, ⟨148, true, (5346/15625)⟩, ⟨289, true, (48933/125000)⟩, ⟨269, true, (345569/1000000)⟩, ⟨48, true, (35401/100000)⟩, ⟨24, true, (344251/1000000)⟩, ⟨146, true, (60481/500000)⟩, ⟨129, true, (122691/1000000)⟩, ⟨14, true, (34033/125000)⟩, ⟨145, true, (321821/1000000)⟩, ⟨89, true, (90441/200000)⟩, ⟨69, true, (342573/1000000)⟩, ⟨34, true, (38683/100000)⟩, ⟨18, true, (196259/1000000)⟩, ⟨457, true, (135821/1000000)⟩, ⟨347, false, (262853/500000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨26, false, (63/125)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨38, false, (460531675513/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 19, 20, 26, 30, 32, 37, 39, 40, 43, 44, 45, 47, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [27, 7, 59, 62, 11, 20, 3], ⟨16, true, (45513/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [33, 55, 57, 27, 25, 74, 12], ⟨37, true, (357931/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [34, 56, 58, 28, 36, 12], ⟨347, false, (525551/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [34, 54, 3, 59, 75, 2, 26], ⟨67, true, (39189/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [35, 55, 4, 60, 20, 29, 26], ⟨78, true, (267523/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [9, 54, 56, 13, 26, 63, 62], ⟨457, true, (67933/500000)⟩⟩, ⟨.polynomial 27, [17, 48], ⟨18, true, (196287/1000000)⟩⟩, ⟨.polynomial 29, [19, 79, 69], ⟨34, true, (389233/1000000)⟩⟩]
def state32 : List Endpoint := [⟨34, true, (389233/1000000)⟩, ⟨18, true, (196287/1000000)⟩, ⟨457, true, (67933/500000)⟩, ⟨78, true, (267523/1000000)⟩, ⟨67, true, (39189/250000)⟩, ⟨347, false, (525551/1000000)⟩, ⟨37, true, (357931/1000000)⟩, ⟨16, true, (45513/250000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 31, [79, 11, 62], ⟨15, true, (38151/125000)⟩⟩, ⟨.polynomial 32, [5, 78, 58], ⟨69, true, (85689/250000)⟩⟩, ⟨.polynomial 33, [5, 79, 57], ⟨89, true, (453523/1000000)⟩⟩, ⟨.polynomial 45, [48, 75, 11], ⟨247, false, (657607/1000000)⟩⟩, ⟨.polynomial 34, [74, 71, 19], ⟨347, true, (35887/125000)⟩⟩, ⟨.polynomial 35, [7, 69, 67], ⟨145, true, (160933/500000)⟩⟩, ⟨.polynomial 2, [70, 14, 65], ⟨149, true, (19493/62500)⟩⟩, ⟨.polynomial 36, [70, 24, 63], ⟨489, true, (16823/50000)⟩⟩]
def state33 : List Endpoint := [⟨489, true, (16823/50000)⟩, ⟨149, true, (19493/62500)⟩, ⟨145, true, (160933/500000)⟩, ⟨347, true, (35887/125000)⟩, ⟨247, false, (657607/1000000)⟩, ⟨89, true, (453523/1000000)⟩, ⟨69, true, (85689/250000)⟩, ⟨15, true, (38151/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 4, [33, 35, 90, 81, 55], ⟨29, true, (3807/31250)⟩⟩, ⟨.polynomial 37, [28, 3, 8, 80, 50], ⟨14, true, (136149/500000)⟩⟩, ⟨.polynomial 38, [86, 2, 32, 79, 56], ⟨389, true, (25643/250000)⟩⟩, ⟨.polynomial 9, [2, 4, 89, 84, 60], ⟨129, true, (122811/1000000)⟩⟩, ⟨.polynomial 12, [69, 87, 84, 38, 35, 76, 51], ⟨267, true, (79813/500000)⟩⟩, ⟨.polynomial 13, [68, 88, 35, 77, 85, 34, 52], ⟨278, true, (205633/1000000)⟩⟩, ⟨.polynomial 14, [82, 94, 13, 84, 33, 80, 65], ⟨146, true, (120967/1000000)⟩⟩, ⟨.polynomial 15, [96, 79, 14, 10, 34, 17, 56], ⟨47, true, (203481/1000000)⟩⟩]
def state34 : List Endpoint := [⟨47, true, (203481/1000000)⟩, ⟨146, true, (120967/1000000)⟩, ⟨278, true, (205633/1000000)⟩, ⟨267, true, (79813/500000)⟩, ⟨129, true, (122811/1000000)⟩, ⟨389, true, (25643/250000)⟩, ⟨14, true, (136149/500000)⟩, ⟨29, true, (3807/31250)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 16, [41, 76, 89, 95, 7, 18, 65], ⟨257, true, (8467/62500)⟩⟩, ⟨.polynomial 39, [17, 75, 1, 30, 23, 80, 22], ⟨68, true, (42153/250000)⟩⟩, ⟨.polynomial 40, [89, 76, 82, 31, 54, 81, 23], ⟨168, true, (32057/250000)⟩⟩, ⟨.polynomial 41, [44, 75, 93, 16, 99, 41, 57], ⟨26, true, (158727/1000000)⟩⟩, ⟨.polynomial 19, [0, 100, 94], ⟨24, true, (344727/1000000)⟩⟩, ⟨.polynomial 42, [101, 3, 84], ⟨48, true, (88653/250000)⟩⟩, ⟨.polynomial 20, [6, 99, 30], ⟨49, true, (422369/1000000)⟩⟩, ⟨.polynomial 22, [10, 95, 80], ⟨269, true, (172813/500000)⟩⟩]
def state35 : List Endpoint := [⟨269, true, (172813/500000)⟩, ⟨49, true, (422369/1000000)⟩, ⟨48, true, (88653/250000)⟩, ⟨24, true, (344727/1000000)⟩, ⟨26, true, (158727/1000000)⟩, ⟨168, true, (32057/250000)⟩, ⟨68, true, (42153/250000)⟩, ⟨257, true, (8467/62500)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨269, true, (172813/500000)⟩, ⟨49, true, (422369/1000000)⟩, ⟨48, true, (88653/250000)⟩, ⟨24, true, (344727/1000000)⟩, ⟨26, true, (158727/1000000)⟩, ⟨168, true, (32057/250000)⟩, ⟨257, true, (8467/62500)⟩, ⟨146, true, (120967/1000000)⟩, ⟨278, true, (205633/1000000)⟩, ⟨267, true, (79813/500000)⟩, ⟨129, true, (122811/1000000)⟩, ⟨389, true, (25643/250000)⟩, ⟨14, true, (136149/500000)⟩, ⟨29, true, (3807/31250)⟩, ⟨145, true, (160933/500000)⟩, ⟨247, false, (657607/1000000)⟩, ⟨89, true, (453523/1000000)⟩, ⟨69, true, (85689/250000)⟩, ⟨15, true, (38151/125000)⟩, ⟨34, true, (389233/1000000)⟩, ⟨18, true, (196287/1000000)⟩, ⟨457, true, (67933/500000)⟩, ⟨347, false, (525551/1000000)⟩, ⟨37, true, (357931/1000000)⟩, ⟨47, false, (104161/200000)⟩, ⟨27, false, (238799/500000)⟩, ⟨17, true, (14901/125000)⟩, ⟨67, false, (220353/500000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨26, false, (63/125)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨38, false, (460531675513/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 18, 20, 21, 22, 23, 24, 25, 26, 29, 30, 33, 34, 35, 38, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 23, [8, 64, 47], ⟨289, true, (391633/1000000)⟩⟩, ⟨.polynomial 24, [8, 56, 6], ⟨148, true, (68439/200000)⟩⟩, ⟨.polynomial 44, [25, 29], ⟨36, true, (40747/200000)⟩⟩, ⟨.polynomial 25, [21], ⟨13, true, (38151/125000)⟩⟩, ⟨.polynomial 26, [18], ⟨134, false, (339067/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [51, 71, 77, 9, 18, 42], ⟨269, false, (311901/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [52, 72, 78, 10, 7, 71], ⟨469, true, (150467/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [51, 69, 79, 4, 33, 35, 63], ⟨167, true, (3271/31250)⟩⟩]
def state36 : List Endpoint := [⟨167, true, (3271/31250)⟩, ⟨469, true, (150467/1000000)⟩, ⟨269, false, (311901/500000)⟩, ⟨134, false, (339067/500000)⟩, ⟨13, true, (38151/125000)⟩, ⟨36, true, (40747/200000)⟩, ⟨148, true, (68439/200000)⟩, ⟨289, true, (391633/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [48, 60, 77, 79, 80, 66, 1], ⟨467, true, (101097/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [24, 0, 18, 75, 34, 33], ⟨67, false, (44051/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [47, 3, 10, 76, 78, 71, 21], ⟨368, true, (18803/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [48, 4, 11, 77, 46, 42], ⟨169, false, (496431/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [48, 64, 76, 18, 86, 30, 82], ⟨17, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [7, 62, 77, 22, 42, 58], ⟨27, false, (477591/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [8, 63, 78, 23, 17, 86, 55], ⟨47, false, (65089/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [9, 64, 79, 24, 80, 8], ⟨479, true, (62949/500000)⟩⟩]
def state37 : List Endpoint := [⟨479, true, (62949/500000)⟩, ⟨47, false, (65089/125000)⟩, ⟨27, false, (477591/1000000)⟩, ⟨17, true, (119209/1000000)⟩, ⟨169, false, (496431/1000000)⟩, ⟨368, true, (18803/200000)⟩, ⟨67, false, (44051/100000)⟩, ⟨467, true, (101097/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [38, 7, 75, 78, 12, 28, 3], ⟨16, true, (91039/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [49, 71, 73, 38, 36, 90, 13], ⟨37, true, (89587/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [50, 72, 74, 39, 52, 13], ⟨347, false, (525521/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [50, 70, 3, 75, 91, 2, 36], ⟨67, true, (39199/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [51, 71, 4, 76, 22, 40, 36], ⟨78, true, (8371/31250)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [9, 70, 72, 13, 35, 79, 78], ⟨457, true, (1087/8000)⟩⟩, ⟨.polynomial 27, [18, 64], ⟨18, true, (19629/100000)⟩⟩, ⟨.polynomial 29, [20, 95, 85], ⟨34, true, (77947/200000)⟩⟩]
def state38 : List Endpoint := [⟨34, true, (77947/200000)⟩, ⟨18, true, (19629/100000)⟩, ⟨457, true, (1087/8000)⟩, ⟨78, true, (8371/31250)⟩, ⟨67, true, (39199/250000)⟩, ⟨347, false, (525521/1000000)⟩, ⟨37, true, (89587/250000)⟩, ⟨16, true, (91039/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨34, true, (77947/200000)⟩, ⟨18, true, (19629/100000)⟩, ⟨457, true, (1087/8000)⟩, ⟨78, true, (8371/31250)⟩, ⟨67, true, (39199/250000)⟩, ⟨347, false, (525521/1000000)⟩, ⟨37, true, (89587/250000)⟩, ⟨479, true, (62949/500000)⟩, ⟨47, false, (65089/125000)⟩, ⟨27, false, (477591/1000000)⟩, ⟨17, true, (119209/1000000)⟩, ⟨169, false, (496431/1000000)⟩, ⟨368, true, (18803/200000)⟩, ⟨67, false, (44051/100000)⟩, ⟨467, true, (101097/1000000)⟩, ⟨167, true, (3271/31250)⟩, ⟨13, true, (38151/125000)⟩, ⟨148, true, (68439/200000)⟩, ⟨289, true, (391633/1000000)⟩, ⟨269, true, (172813/500000)⟩, ⟨24, true, (344727/1000000)⟩, ⟨146, true, (120967/1000000)⟩, ⟨129, true, (122811/1000000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨26, false, (63/125)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 22, 23, 24, 27, 31, 34, 52, 53, 54, 55, 56, 57, 58, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 31, [63, 10, 46], ⟨15, true, (305209/1000000)⟩⟩, ⟨.polynomial 32, [5, 62, 42], ⟨69, true, (85699/250000)⟩⟩, ⟨.polynomial 33, [5, 63, 41], ⟨89, true, (28367/62500)⟩⟩, ⟨.polynomial 45, [33, 59, 10], ⟨247, false, (657597/1000000)⟩⟩, ⟨.polynomial 34, [58, 55, 18], ⟨347, true, (287097/1000000)⟩⟩, ⟨.polynomial 35, [7, 53, 51], ⟨145, true, (103/320)⟩⟩, ⟨.polynomial 2, [54, 13, 49], ⟨149, true, (155949/500000)⟩⟩, ⟨.polynomial 4, [27, 29, 73, 64, 39], ⟨29, true, (60969/500000)⟩⟩]
def state39 : List Endpoint := [⟨29, true, (60969/500000)⟩, ⟨149, true, (155949/500000)⟩, ⟨145, true, (103/320)⟩, ⟨347, true, (287097/1000000)⟩, ⟨247, false, (657597/1000000)⟩, ⟨89, true, (28367/62500)⟩, ⟨69, true, (85699/250000)⟩, ⟨15, true, (305209/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 37, [24, 2, 7, 63, 36], ⟨14, true, (272303/1000000)⟩⟩, ⟨.polynomial 9, [1, 2, 71, 66, 43], ⟨129, true, (24571/200000)⟩⟩, ⟨.polynomial 12, [51, 69, 66, 31, 29, 58, 36], ⟨267, true, (159637/1000000)⟩⟩, ⟨.polynomial 13, [50, 70, 29, 59, 67, 28, 37], ⟨278, true, (205671/1000000)⟩⟩, ⟨.polynomial 14, [64, 76, 11, 66, 28, 62, 47], ⟨146, true, (15121/125000)⟩⟩, ⟨.polynomial 15, [78, 61, 12, 8, 29, 15, 41], ⟨47, true, (40697/200000)⟩⟩, ⟨.polynomial 39, [14, 56, 0, 26, 20, 61, 19], ⟨68, true, (168789/1000000)⟩⟩, ⟨.polynomial 40, [70, 57, 63, 27, 38, 62, 20], ⟨168, true, (128237/1000000)⟩⟩]
def state40 : List Endpoint := [⟨168, true, (128237/1000000)⟩, ⟨68, true, (168789/1000000)⟩, ⟨47, true, (40697/200000)⟩, ⟨146, true, (15121/125000)⟩, ⟨278, true, (205671/1000000)⟩, ⟨267, true, (159637/1000000)⟩, ⟨129, true, (24571/200000)⟩, ⟨14, true, (272303/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 41, [36, 56, 74, 13, 80, 34, 41], ⟨26, true, (158859/1000000)⟩⟩, ⟨.polynomial 19, [0, 81, 75], ⟨24, true, (344859/1000000)⟩⟩, ⟨.polynomial 42, [82, 3, 65], ⟨48, true, (354789/1000000)⟩⟩, ⟨.polynomial 20, [5, 80, 26], ⟨49, true, (422383/1000000)⟩⟩, ⟨.polynomial 22, [9, 76, 61], ⟨269, true, (345637/1000000)⟩⟩, ⟨.polynomial 23, [9, 77, 60], ⟨289, true, (391671/1000000)⟩⟩, ⟨.polynomial 24, [9, 69, 6], ⟨148, true, (68441/200000)⟩⟩, ⟨.polynomial 44, [29, 36], ⟨36, true, (204041/1000000)⟩⟩]
def state41 : List Endpoint := [⟨36, true, (204041/1000000)⟩, ⟨148, true, (68441/200000)⟩, ⟨289, true, (391671/1000000)⟩, ⟨269, true, (345637/1000000)⟩, ⟨49, true, (422383/1000000)⟩, ⟨48, true, (354789/1000000)⟩, ⟨24, true, (344859/1000000)⟩, ⟨26, true, (158859/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 25, [23], ⟨13, true, (305209/1000000)⟩⟩, ⟨.polynomial 26, [19], ⟨134, false, (217/320)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [64, 84, 90, 9, 18, 56], ⟨269, false, (623787/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [65, 85, 91, 10, 7, 84], ⟨469, true, (150469/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [61, 72, 89, 91, 92, 78, 0], ⟨467, true, (50549/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [25, 0, 18, 87, 38, 37], ⟨67, false, (220221/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [3, 71, 86, 19, 54, 67], ⟨27, false, (477589/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [4, 72, 87, 20, 13, 95, 65], ⟨47, false, (104137/200000)⟩⟩]
def state42 : List Endpoint := [⟨47, false, (104137/200000)⟩, ⟨27, false, (477589/1000000)⟩, ⟨67, false, (220221/500000)⟩, ⟨467, true, (50549/500000)⟩, ⟨469, true, (150469/1000000)⟩, ⟨269, false, (623787/1000000)⟩, ⟨134, false, (217/320)⟩, ⟨13, true, (305209/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [5, 73, 88, 21, 89, 4], ⟨479, true, (125901/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [38, 4, 84, 87, 8, 24, 43], ⟨16, true, (182083/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [61, 80, 82, 36, 34, 99, 9], ⟨37, true, (71687/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [62, 81, 83, 37, 64, 9], ⟨347, false, (105103/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [62, 79, 3, 84, 100, 2, 34], ⟨67, true, (39201/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [63, 80, 4, 85, 18, 38, 34], ⟨78, true, (66991/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [49, 79, 81, 53, 32, 88, 87], ⟨457, true, (33969/250000)⟩⟩, ⟨.polynomial 29, [15, 103, 93], ⟨34, true, (390041/1000000)⟩⟩]
def state43 : List Endpoint := [⟨34, true, (390041/1000000)⟩, ⟨457, true, (33969/250000)⟩, ⟨78, true, (66991/250000)⟩, ⟨67, true, (39201/250000)⟩, ⟨347, false, (105103/200000)⟩, ⟨37, true, (71687/200000)⟩, ⟨16, true, (182083/1000000)⟩, ⟨479, true, (125901/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨34, true, (390041/1000000)⟩, ⟨457, true, (33969/250000)⟩, ⟨78, true, (66991/250000)⟩, ⟨67, true, (39201/250000)⟩, ⟨347, false, (105103/200000)⟩, ⟨37, true, (71687/200000)⟩, ⟨479, true, (125901/1000000)⟩, ⟨47, false, (104137/200000)⟩, ⟨27, false, (477589/1000000)⟩, ⟨67, false, (220221/500000)⟩, ⟨467, true, (50549/500000)⟩, ⟨469, true, (150469/1000000)⟩, ⟨13, true, (305209/1000000)⟩, ⟨148, true, (68441/200000)⟩, ⟨289, true, (391671/1000000)⟩, ⟨269, true, (345637/1000000)⟩, ⟨24, true, (344859/1000000)⟩, ⟨146, true, (15121/125000)⟩, ⟨129, true, (24571/200000)⟩, ⟨15, true, (305209/1000000)⟩, ⟨17, true, (119209/1000000)⟩, ⟨26, false, (63/125)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (143931611/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 15, 17, 18, 19, 22, 27, 30, 39, 50, 64, 65, 66, 67, 68, 70, 71, 72, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 32, [3, 53, 35], ⟨69, true, (85701/250000)⟩⟩, ⟨.polynomial 33, [3, 54, 34], ⟨89, true, (113491/250000)⟩⟩, ⟨.polynomial 45, [28, 50, 8], ⟨247, false, (328797/500000)⟩⟩, ⟨.polynomial 34, [49, 46, 13], ⟨347, true, (143549/500000)⟩⟩, ⟨.polynomial 35, [5, 46, 44], ⟨145, true, (80469/250000)⟩⟩, ⟨.polynomial 46, [15, 46, 41], ⟨478, true, (143549/500000)⟩⟩, ⟨.polynomial 36, [47, 17, 40], ⟨489, true, (336469/1000000)⟩⟩, ⟨.polynomial 4, [23, 25, 64, 56, 35], ⟨29, true, (60987/500000)⟩⟩]
def state44 : List Endpoint := [⟨29, true, (60987/500000)⟩, ⟨489, true, (336469/1000000)⟩, ⟨478, true, (143549/500000)⟩, ⟨145, true, (80469/250000)⟩, ⟨347, true, (143549/500000)⟩, ⟨247, false, (328797/500000)⟩, ⟨89, true, (113491/250000)⟩, ⟨69, true, (85701/250000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 37, [20, 3, 27, 55, 33], ⟨14, true, (17019/62500)⟩⟩, ⟨.polynomial 12, [44, 60, 57, 26, 24, 51, 32], ⟨267, true, (159639/1000000)⟩⟩, ⟨.polynomial 13, [43, 61, 24, 52, 58, 23, 33], ⟨278, true, (2571/12500)⟩⟩, ⟨.polynomial 15, [67, 53, 30, 7, 23, 12, 36], ⟨47, true, (101743/500000)⟩⟩, ⟨.polynomial 41, [28, 46, 62, 10, 67, 26, 34], ⟨26, true, (79447/500000)⟩⟩, ⟨.polynomial 19, [0, 68, 63], ⟨24, true, (172447/500000)⟩⟩, ⟨.polynomial 22, [4, 62, 49], ⟨269, true, (345639/1000000)⟩⟩, ⟨.polynomial 23, [4, 63, 48], ⟨289, true, (1224/3125)⟩⟩]
def state45 : List Endpoint := [⟨289, true, (1224/3125)⟩, ⟨269, true, (345639/1000000)⟩, ⟨24, true, (172447/500000)⟩, ⟨26, true, (79447/500000)⟩, ⟨47, true, (101743/500000)⟩, ⟨278, true, (2571/12500)⟩, ⟨267, true, (159639/1000000)⟩, ⟨14, true, (17019/62500)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 44, [21, 25], ⟨36, true, (102057/500000)⟩⟩, ⟨.polynomial 26, [12], ⟨134, false, (169531/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [50, 68, 73, 5, 10, 44], ⟨269, false, (311891/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [16, 29, 9, 69, 27, 26], ⟨67, false, (220211/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [1, 55, 68, 10, 41, 51], ⟨27, false, (119397/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [2, 56, 69, 11, 7, 76, 50], ⟨47, false, (520677/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [3, 57, 70, 12, 71, 33], ⟨479, true, (62951/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [27, 33, 66, 69, 35, 14, 43], ⟨16, true, (45521/250000)⟩⟩]
def state46 : List Endpoint := [⟨16, true, (45521/250000)⟩, ⟨479, true, (62951/500000)⟩, ⟨47, false, (520677/1000000)⟩, ⟨27, false, (119397/250000)⟩, ⟨67, false, (220211/500000)⟩, ⟨269, false, (311891/500000)⟩, ⟨134, false, (169531/250000)⟩, ⟨36, true, (102057/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨16, true, (45521/250000)⟩, ⟨479, true, (62951/500000)⟩, ⟨47, false, (520677/1000000)⟩, ⟨27, false, (119397/250000)⟩, ⟨67, false, (220211/500000)⟩, ⟨134, false, (169531/250000)⟩, ⟨36, true, (102057/500000)⟩, ⟨289, true, (1224/3125)⟩, ⟨269, true, (345639/1000000)⟩, ⟨47, true, (101743/500000)⟩, ⟨267, true, (159639/1000000)⟩, ⟨489, true, (336469/1000000)⟩, ⟨478, true, (143549/500000)⟩, ⟨145, true, (80469/250000)⟩, ⟨69, true, (85701/250000)⟩, ⟨34, true, (390041/1000000)⟩, ⟨457, true, (33969/250000)⟩, ⟨347, false, (105103/200000)⟩, ⟨467, true, (50549/500000)⟩, ⟨469, true, (150469/1000000)⟩, ⟨13, true, (305209/1000000)⟩, ⟨15, true, (305209/1000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 14, 17, 18, 19, 23, 24, 25, 28, 34, 35, 36, 43, 47, 48, 50, 51, 54, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [23, 32, 34, 16, 15, 45, 20], ⟨37, true, (44811/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [23, 30, 2, 35, 45, 1, 15], ⟨67, true, (78403/500000)⟩⟩, ⟨.polynomial 29, [8, 46, 39], ⟨34, true, (195057/500000)⟩⟩, ⟨.polynomial 32, [1, 45, 30], ⟨69, true, (171403/500000)⟩⟩, ⟨.polynomial 45, [28, 42, 5], ⟨247, false, (657593/1000000)⟩⟩, ⟨.polynomial 2, [39, 6, 34], ⟨149, true, (155951/500000)⟩⟩, ⟨.polynomial 38, [47, 17, 13, 42, 31], ⟨389, true, (25651/250000)⟩⟩, ⟨.polynomial 44, [6, 11], ⟨36, true, (204151/1000000)⟩⟩]
def state47 : List Endpoint := [⟨36, true, (204151/1000000)⟩, ⟨389, true, (25651/250000)⟩, ⟨149, true, (155951/500000)⟩, ⟨247, false, (657593/1000000)⟩, ⟨69, true, (171403/500000)⟩, ⟨34, true, (195057/500000)⟩, ⟨67, true, (78403/500000)⟩, ⟨37, true, (44811/125000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [3, 26, 18, 48, 11, 10], ⟨67, false, (13763/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [33, 28, 17, 49, 50, 45, 2], ⟨368, true, (94019/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [33, 42, 44, 26, 7, 55, 30], ⟨37, true, (358501/1000000)⟩⟩, ⟨.polynomial 29, [3, 55, 48], ⟨34, true, (390151/1000000)⟩⟩, ⟨.polynomial 39, [0, 40, 21, 2, 1, 45, 29], ⟨68, true, (168893/1000000)⟩⟩, ⟨.polynomial 42, [57, 0, 46], ⟨48, true, (354893/1000000)⟩⟩, ⟨.polynomial 44, [3, 5], ⟨36, true, (204161/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [41, 52, 59, 0, 36, 50, 28], ⟨156, true, (334589/1000000)⟩⟩]
def state48 : List Endpoint := [⟨156, true, (334589/1000000)⟩, ⟨36, true, (204161/1000000)⟩, ⟨48, true, (354893/1000000)⟩, ⟨68, true, (168893/1000000)⟩, ⟨34, true, (390151/1000000)⟩, ⟨37, true, (358501/1000000)⟩, ⟨368, true, (94019/1000000)⟩, ⟨67, false, (13763/31250)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-305209/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-354893/1000000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor3 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((169531/250000),[])]
def factor4 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-155951/500000),[])]
def factor5 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-334589/1000000),[])]
def factor6 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-143549/500000),[])]
def factor7 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-168893/1000000),[])]
def factor11 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-171403/500000),[])]
def factor12 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-345639/1000000),[])]
def factor13 : Polynomial := [(1,[5]),(-1,[3])]
def factor14 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation20
def factor20 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (4,5,1,6) [7] false
end CoordinateRelation21
def factor21 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), ((551/1000),[]), (-1,[7]), (-1,[5, 6]), (1,[3, 6])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (4,5,1,8) [6, 7] false
end CoordinateRelation22
def factor22 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), ((32/125),[]), (-1,[11]), (-1,[5, 10]), (1,[3, 10])]
namespace CoordinateRelation23
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation23
def factor23 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor24 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2]),(-1,[4])]
def factor32 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (305209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((305209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (354893/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((354893/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (169531/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((169531/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (155951/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((155951/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (334589/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((334589/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (143549/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((143549/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (168893/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((168893/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (171403/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((171403/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (345639/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((345639/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation20.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation20.rel.index facts true).getD [] = (CoordinateRelation20.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.rel.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,1,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation21.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation21.rel.index facts true).getD [] = (CoordinateRelation21.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.rel.terms) hs (by decide +kernel) hr
    unfold factor21
    norm_num [CoordinateRelation21.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,1,8) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation22.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation22.rel.index facts true).getD [] = (CoordinateRelation22.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.rel.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation23.terms (by simpa [CoordinateRelation23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((62073/500000),(467959/1000000)), ((123713/1000000),(282507/500000)), ((265089/500000),(218197/250000)), ((119713/250000),(855199/1000000)), ((265089/500000),(218197/250000)), ((119713/250000),(875847/1000000)), ((58669/125000),(220/251)), ((140291/500000),(709679/1000000)), ((193627/1000000),(153911/250000)), ((114297/200000),(875859/1000000)), ((353487/500000),1), ((124141/1000000),(432817/1000000)), ((123713/1000000),(504389/1000000)), ((197589/250000),1)]

def box0 : Box := [((31/251),(470329/1000000)), ((31/251),(31657/55000)), ((529671/1000000),(220/251)), ((239199/500000),(861403/1000000)), ((529671/1000000),(220/251)), ((471721/1000000),(220/251)), ((196679/500000),(220/251)), ((128099/500000),(35711/50000)), ((166641/1000000),(308509/500000)), ((565833/1000000),(220/251)), ((702049/1000000),1), ((31/251),(56479/125000)), ((31/251),(31561/62500)), ((784447/1000000),1)]
def cutGroup0 : List Cut := [⟨0,5,true,(471721/1000000)⟩, ⟨1,3,true,(239199/500000)⟩, ⟨2,12,false,(31561/62500)⟩, ⟨3,3,false,(861403/1000000)⟩, ⟨4,13,true,(784447/1000000)⟩, ⟨5,7,false,(35711/50000)⟩, ⟨6,8,false,(308509/500000)⟩, ⟨7,9,true,(565833/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmpmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(470329/1000000)), ((31/251),(31657/55000)), ((529671/1000000),(873967/1000000)), ((239199/500000),(861403/1000000)), ((529671/1000000),(873967/1000000)), ((239199/500000),(220/251)), ((58643/125000),(220/251)), ((138949/500000),(35711/50000)), ((94507/500000),(308509/500000)), ((565833/1000000),(220/251)), ((702049/1000000),1), ((31/251),(56479/125000)), ((31/251),(31561/62500)), ((784447/1000000),1)]
def cutGroup1 : List Cut := [⟨8,8,true,(10527/62500)⟩, ⟨9,8,true,(94507/500000)⟩, ⟨10,7,true,(138949/500000)⟩, ⟨11,6,true,(82573/200000)⟩, ⟨12,6,true,(58643/125000)⟩, ⟨13,5,true,(239199/500000)⟩, ⟨14,2,false,(873967/1000000)⟩, ⟨15,4,false,(873967/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(468729/1000000)), ((15447/125000),(568147/1000000)), ((529671/1000000),(873967/1000000)), ((239199/500000),(861403/1000000)), ((529739/1000000),(873967/1000000)), ((239199/500000),(876077/1000000)), ((58643/125000),(220/251)), ((138949/500000),(71199/100000)), ((94507/500000),(308509/500000)), ((565833/1000000),(220/251)), ((702049/1000000),1), ((31/251),(436113/1000000)), ((15447/125000),(31561/62500)), ((784447/1000000),1)]
def cutGroup2 : List Cut := [⟨16,5,false,(876077/1000000)⟩, ⟨17,12,true,(15447/125000)⟩, ⟨18,1,true,(15447/125000)⟩, ⟨19,1,false,(568147/1000000)⟩, ⟨20,0,false,(468729/1000000)⟩, ⟨20,4,true,(529739/1000000)⟩, ⟨21,7,false,(71199/100000)⟩, ⟨22,11,false,(436113/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((24787/200000),(468729/1000000)), ((61823/500000),(568147/1000000)), ((529739/1000000),(873891/1000000)), ((239199/500000),(861403/1000000)), ((529739/1000000),(873967/1000000)), ((239199/500000),(876077/1000000)), ((58643/125000),(220/251)), ((138949/500000),(71199/100000)), ((94507/500000),(308509/500000)), ((565833/1000000),(220/251)), ((705367/1000000),1), ((61973/500000),(436113/1000000)), ((61823/500000),(504823/1000000)), ((784447/1000000),1)]
def cutGroup3 : List Cut := [⟨23,2,true,(529739/1000000)⟩, ⟨24,0,true,(24787/200000)⟩, ⟨25,1,true,(61823/500000)⟩, ⟨26,12,true,(61823/500000)⟩, ⟨27,11,true,(61973/500000)⟩, ⟨2,12,false,(504823/1000000)⟩, ⟨28,2,false,(873891/1000000)⟩, ⟨28,10,true,(705367/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((24787/200000),(468729/1000000)), ((61823/500000),(568147/1000000)), ((529739/1000000),(873891/1000000)), ((239199/500000),(427713/500000)), ((529739/1000000),(873967/1000000)), ((239199/500000),(438027/500000)), ((58643/125000),(220/251)), ((138949/500000),(354909/500000)), ((19309/100000),(615997/1000000)), ((285699/500000),(438027/500000)), ((705367/1000000),1), ((61973/500000),(436113/1000000)), ((61823/500000),(504823/1000000)), ((7903/10000),1)]
def cutGroup4 : List Cut := [⟨3,3,false,(427713/500000)⟩, ⟨4,13,true,(7903/10000)⟩, ⟨29,5,false,(438027/500000)⟩, ⟨5,7,false,(354909/500000)⟩, ⟨6,8,false,(615997/1000000)⟩, ⟨30,9,false,(438027/500000)⟩, ⟨7,9,true,(285699/500000)⟩, ⟨9,8,true,(19309/100000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((123959/1000000),(468729/1000000)), ((61823/500000),(568147/1000000)), ((529739/1000000),(872859/1000000)), ((239199/500000),(427713/500000)), ((529739/1000000),(872859/1000000)), ((239199/500000),(87587/100000)), ((93857/200000),(220/251)), ((279739/1000000),(354909/500000)), ((19309/100000),(615997/1000000)), ((285699/500000),(438027/500000)), ((705367/1000000),1), ((123959/1000000),(436113/1000000)), ((61823/500000),(504823/1000000)), ((7903/10000),1)]
def cutGroup5 : List Cut := [⟨10,7,true,(279739/1000000)⟩, ⟨12,6,true,(93857/200000)⟩, ⟨31,4,false,(873891/1000000)⟩, ⟨32,0,true,(123959/1000000)⟩, ⟨33,11,true,(123959/1000000)⟩, ⟨14,2,false,(872859/1000000)⟩, ⟨15,4,false,(872859/1000000)⟩, ⟨16,5,false,(87587/100000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((15517/125000),(46801/100000)), ((30921/250000),(565129/1000000)), ((265029/500000),(872859/1000000)), ((239199/500000),(427713/500000)), ((265029/500000),(872859/1000000)), ((239199/500000),(87587/100000)), ((93857/200000),(220/251)), ((279739/1000000),(354909/500000)), ((19309/100000),(615997/1000000)), ((285699/500000),(438027/500000)), ((705367/1000000),1), ((123959/1000000),(216591/500000)), ((30921/250000),(504823/1000000)), ((7903/10000),1)]
def cutGroup6 : List Cut := [⟨17,12,true,(30921/250000)⟩, ⟨18,1,true,(30921/250000)⟩, ⟨19,1,false,(565129/1000000)⟩, ⟨20,0,false,(46801/100000)⟩, ⟨20,4,true,(265029/500000)⟩, ⟨22,11,false,(216591/500000)⟩, ⟨23,2,true,(265029/500000)⟩, ⟨24,0,true,(15517/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((15517/125000),(46801/100000)), ((123713/1000000),(565129/1000000)), ((265029/500000),(872827/1000000)), ((119713/250000),(855199/1000000)), ((265029/500000),(872859/1000000)), ((239199/500000),(87587/100000)), ((93857/200000),(220/251)), ((279739/1000000),(354909/500000)), ((19309/100000),(615997/1000000)), ((285699/500000),(438027/500000)), ((353487/500000),1), ((124141/1000000),(216591/500000)), ((123713/1000000),(504389/1000000)), ((7903/10000),1)]
def cutGroup7 : List Cut := [⟨25,1,true,(123713/1000000)⟩, ⟨1,3,true,(119713/250000)⟩, ⟨26,12,true,(123713/1000000)⟩, ⟨27,11,true,(124141/1000000)⟩, ⟨2,12,false,(504389/1000000)⟩, ⟨28,2,false,(872827/1000000)⟩, ⟨28,10,true,(353487/500000)⟩, ⟨3,3,false,(855199/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((15517/125000),(46801/100000)), ((123713/1000000),(565129/1000000)), ((265029/500000),(872827/1000000)), ((119713/250000),(855199/1000000)), ((265029/500000),(872859/1000000)), ((239199/500000),(875859/1000000)), ((93857/200000),(220/251)), ((140291/500000),(709679/1000000)), ((193627/1000000),(153911/250000)), ((114297/200000),(875859/1000000)), ((353487/500000),1), ((124141/1000000),(216591/500000)), ((123713/1000000),(504389/1000000)), ((197589/250000),1)]
def cutGroup8 : List Cut := [⟨4,13,true,(197589/250000)⟩, ⟨29,5,false,(875859/1000000)⟩, ⟨5,7,false,(709679/1000000)⟩, ⟨6,8,false,(153911/250000)⟩, ⟨30,9,false,(875859/1000000)⟩, ⟨7,9,true,(114297/200000)⟩, ⟨9,8,true,(193627/1000000)⟩, ⟨10,7,true,(140291/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((62073/500000),(46801/100000)), ((123713/1000000),(282507/500000)), ((265029/500000),(218197/250000)), ((119713/250000),(855199/1000000)), ((265029/500000),(218197/250000)), ((119713/250000),(875847/1000000)), ((58669/125000),(220/251)), ((140291/500000),(709679/1000000)), ((193627/1000000),(153911/250000)), ((114297/200000),(875859/1000000)), ((353487/500000),1), ((124141/1000000),(216591/500000)), ((123713/1000000),(504389/1000000)), ((197589/250000),1)]
def cutGroup9 : List Cut := [⟨12,6,true,(58669/125000)⟩, ⟨13,5,true,(119713/250000)⟩, ⟨31,4,false,(872827/1000000)⟩, ⟨32,0,true,(62073/500000)⟩, ⟨14,2,false,(218197/250000)⟩, ⟨15,4,false,(218197/250000)⟩, ⟨16,5,false,(875847/1000000)⟩, ⟨19,1,false,(282507/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨20,0,false,(467959/1000000)⟩, ⟨20,4,true,(265089/500000)⟩, ⟨22,11,false,(432817/1000000)⟩, ⟨23,2,true,(265089/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) :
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
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  exact coordinate_bounds p hbox hs hstate48


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,3,9) false, Bracket.fact (8,9,6) false, Bracket.fact (8,9,7) true, Bracket.fact (6,2,8) true, Bracket.fact (7,0,4) true, Bracket.fact (1,6,4) true, Bracket.fact (6,0,8) true, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true] ++ base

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
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-14024273873/250000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-145496704921/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-17350591583/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-39997315179/500000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-40042988463/500000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-37373741217/500000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((2381163999/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((62921373/800000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-5921448589/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((42733/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,7) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((26454266529/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb16 := (Bracket.fact (6,2,8) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,4) true) :: (Bracket.fact (6,0,8) true) :: (Bracket.fact (2,7,5) false) :: tb11
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨3, .hull 5, .central false, .hull 4, false, true⟩, ⟨4, .central false, .hull 3, .hull 4, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .hull 6, .central false, .hull 4, false, true⟩]) ht11 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 3) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 4 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 3 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 8 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,9,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (8,9,7) true
    change 0 < sarea (W 8) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (8,9,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (8,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 3) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (1,8,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (8,9,6) false
    exact h
  let tb18 := (Bracket.fact (8,9,6) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (6,3,9) false) :=
    Plucker.infer_sound (p := ⟨6,0,3,8,9⟩) ht18
      (by decide : Plucker.infer ⟨6,0,3,8,9⟩ tb18 = some (Bracket.fact (6,3,9) false))
  let tb19 := (Bracket.fact (6,3,9) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨489, false, (42690442467/62500000000)⟩, ⟨149, false, (130287/250000)⟩, ⟨148, false, (46069275053/62500000000)⟩, ⟨458, false, (192948794751/500000000000)⟩, ⟨145, false, (130287/250000)⟩, ⟨135, false, (218197/250000)⟩, ⟨349, false, (163486092307/200000000000)⟩, ⟨345, false, (234911/500000)⟩, ⟨129, false, (214393439/400000000)⟩, ⟨259, false, (29963/40000)⟩, ⟨249, false, (876287/1000000)⟩, ⟨248, false, (320308310823/500000000000)⟩, ⟨124, false, (109161571747/125000000000)⟩, ⟨59, false, (13121606701/20000000000)⟩, ⟨49, false, (415986128311/500000000000)⟩, ⟨38, false, (112331871181/250000000000)⟩, ⟨35, false, (218197/250000)⟩, ⟨34, false, (5037108907/6250000000)⟩, ⟨29, false, (445990119/800000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (8584437767/12500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨135, true, (265089/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (119713/250000)⟩, ⟨289, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (119713/250000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (265089/500000)⟩, ⟨34, true, (78050829417/250000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17417400389/100000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false (42690442467/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((42690442467/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (130287/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((130287/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (46069275053/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((46069275053/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (192948794751/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((192948794751/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (130287/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((130287/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (218197/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((218197/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (163486092307/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((163486092307/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (234911/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((234911/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (214393439/400000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((214393439/400000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (29963/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((29963/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (876287/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((876287/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (320308310823/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((320308310823/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (109161571747/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((109161571747/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (13121606701/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((13121606701/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (415986128311/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((415986128311/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (112331871181/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((112331871181/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (218197/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((218197/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (5037108907/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((5037108907/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (445990119/800000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((445990119/800000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (8584437767/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((8584437767/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (265089/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-265089/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (119713/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-119713/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (119713/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-119713/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (265089/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-265089/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (78050829417/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-78050829417/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (17417400389/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-17417400389/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(1,[24, 469]), (-1,[46, 249]), (-1,[49, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (1,[269, 479]), (-1,[279, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 3 4 1 6 8 9
def clause : Clause := [[(1,[168, 349]), (-1,[689, 134]), (-1,[189, 346]), (-1,[169, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(1,[267, 149]), (-1,[679, 124]), (-1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 4 1 2 7 8 9
def clause : Clause := [[(1,[278, 149]), (-1,[789, 124]), (-1,[289, 147]), (-1,[279, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 7 9 0 2 4 6
def clause : Clause := [[(-1,[24, 679]), (-1,[246, 79]), (-1,[46, 279]), (1,[26, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 8 9 0 3 4 6
def clause : Clause := [[(-1,[34, 689]), (-1,[346, 89]), (-1,[46, 389]), (1,[36, 489])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def terms : SignedPoly := earSupportTerms (0,1,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def terms : SignedPoly := earSupportTerms (0,7,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (4,8,9) 6
def clause : Clause := [[(1,[489]), (-1,[468]), (-1,[689]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(-1,[34, 678]), (1,[347, 68]), (-1,[47, 368]), (-1,[37, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 8 3 4 1 7
def clause : Clause := [[(-1,[134, 678]), (-1,[147, 368]), (-1,[137, 468]), (1,[347, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.supportPent (0,3,8,6,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.six 8 9 0 2 4 6
def clause : Clause := [[(-1,[24, 689]), (-1,[246, 89]), (-1,[46, 289]), (1,[26, 489])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (4,6,8,9)
def clause : Clause := [[(-1,[468]), (1,[489]), (-1,[469]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    signed_clause hs C22.terms (by simpa [C22.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C23.terms (by
      have h := p.upper_area.1
      norm_num [C23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 1 4 8 3 false (38/125) (66/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,1,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 7 4 8 3 false (38/125) (66/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,7,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,7,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (7,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (7,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,3,8,6,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [20, 66, 55], ⟨26, false, (125189/250000)⟩⟩, ⟨.polynomial 1, [11, 56, 32], ⟨269, false, (690287/1000000)⟩⟩, ⟨.polynomial 2, [3, 37, 28], ⟨479, false, (83787/250000)⟩⟩, ⟨.polynomial 3, [77, 67, 74, 71, 22], ⟨13, true, (109063/1000000)⟩⟩, ⟨.polynomial 4, [77, 57, 75, 58, 16], ⟨29, true, (51809/500000)⟩⟩, ⟨.polynomial 5, [71, 59, 70, 60, 25], ⟨469, true, (131763/1000000)⟩⟩, ⟨.polynomial 6, [55, 36, 51, 41, 10], ⟨137, true, (180063/1000000)⟩⟩, ⟨.polynomial 7, [2, 40, 68, 61, 21], ⟨129, true, (4493/40000)⟩⟩]
def state0 : List Endpoint := [⟨129, true, (4493/40000)⟩, ⟨137, true, (180063/1000000)⟩, ⟨469, true, (131763/1000000)⟩, ⟨29, true, (51809/500000)⟩, ⟨13, true, (109063/1000000)⟩, ⟨479, false, (83787/250000)⟩, ⟨269, false, (690287/1000000)⟩, ⟨26, false, (125189/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [62, 31, 59, 2, 6], ⟨479, true, (27813/250000)⟩⟩, ⟨.polynomial 9, [31, 58, 34, 57, 36, 55, 15], ⟨168, true, (117963/1000000)⟩⟩, ⟨.polynomial 10, [33, 66, 61, 46, 62, 45, 11], ⟨267, true, (37959/250000)⟩⟩, ⟨.polynomial 11, [32, 67, 61, 46, 62, 45, 12], ⟨278, true, (46257/250000)⟩⟩, ⟨.polynomial 12, [57, 78, 76, 60, 8, 51, 28], ⟨146, true, (97843/1000000)⟩⟩, ⟨.polynomial 13, [81, 48, 77, 60, 9, 51, 18], ⟨47, true, (1573/10000)⟩⟩, ⟨.polynomial 14, [87, 42, 68, 77, 9, 52, 28], ⟨257, true, (120347/1000000)⟩⟩, ⟨.polynomial 15, [88, 38, 70, 75, 81, 66, 12], ⟨26, true, (16129/125000)⟩⟩]
def state1 : List Endpoint := [⟨26, true, (16129/125000)⟩, ⟨257, true, (120347/1000000)⟩, ⟨47, true, (1573/10000)⟩, ⟨146, true, (97843/1000000)⟩, ⟨278, true, (46257/250000)⟩, ⟨267, true, (37959/250000)⟩, ⟨168, true, (117963/1000000)⟩, ⟨479, true, (27813/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [85, 38, 64, 75, 82, 57, 16], ⟨36, true, (93157/1000000)⟩⟩, ⟨.polynomial 17, [1, 83, 72], ⟨24, true, (39379/125000)⟩⟩, ⟨.polynomial 18, [4, 78, 9], ⟨49, true, (22597/62500)⟩⟩, ⟨.polynomial 19, [8, 70, 42], ⟨269, true, (84459/250000)⟩⟩, ⟨.polynomial 20, [8, 71, 41], ⟨289, true, (92757/250000)⟩⟩, ⟨.polynomial 21, [8, 53, 11], ⟨148, true, (154403/500000)⟩⟩, ⟨.polynomial 22, [86], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 23, [63], ⟨134, false, (721/1000)⟩⟩]
def state2 : List Endpoint := [⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨148, true, (154403/500000)⟩, ⟨289, true, (92757/250000)⟩, ⟨269, true, (84459/250000)⟩, ⟨49, true, (22597/62500)⟩, ⟨24, true, (39379/125000)⟩, ⟨36, true, (93157/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 0,9, false⟩, [44, 79, 90, 8, 42, 38], ⟨69, false, (682137/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [45, 80, 91, 9, 20, 35], ⟨269, false, (624923/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [46, 81, 92, 10, 7, 80], ⟨469, true, (71471/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [44, 75, 93, 10, 89, 20, 62], ⟨167, true, (51523/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [41, 56, 88, 91, 94, 67, 1], ⟨467, true, (100079/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,2, false⟩, [39, 2, 9, 84, 11, 24], ⟨26, true, (132451/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [40, 3, 10, 85, 38, 31], ⟨169, false, (473381/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [40, 59, 82, 16, 102, 95, 92], ⟨17, true, (29023/250000)⟩⟩]
def state3 : List Endpoint := [⟨17, true, (29023/250000)⟩, ⟨169, false, (473381/1000000)⟩, ⟨26, true, (132451/1000000)⟩, ⟨467, true, (100079/1000000)⟩, ⟨167, true, (51523/500000)⟩, ⟨469, true, (71471/500000)⟩, ⟨269, false, (624923/1000000)⟩, ⟨69, false, (682137/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [6, 55, 83, 21, 31, 50], ⟨27, false, (466081/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [7, 56, 84, 22, 15, 99, 47], ⟨47, false, (4189/8000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,6, true⟩, [8, 57, 85, 23, 4, 9], ⟨67, false, (459397/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [9, 58, 86, 24, 92, 74, 72], ⟨457, true, (3017/25000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [10, 59, 87, 25, 90, 9], ⟨479, true, (15569/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [41, 67, 72, 1, 19, 109, 108], ⟨27, true, (147107/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [42, 68, 73, 2, 107, 106, 15], ⟨37, true, (82437/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [43, 69, 74, 3, 46, 15], ⟨347, false, (547513/1000000)⟩⟩]
def state4 : List Endpoint := [⟨347, false, (547513/1000000)⟩, ⟨37, true, (82437/250000)⟩, ⟨27, true, (147107/1000000)⟩, ⟨479, true, (15569/125000)⟩, ⟨457, true, (3017/25000)⟩, ⟨67, false, (459397/1000000)⟩, ⟨47, false, (4189/8000)⟩, ⟨27, false, (466081/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨347, false, (547513/1000000)⟩, ⟨37, true, (82437/250000)⟩, ⟨27, true, (147107/1000000)⟩, ⟨479, true, (15569/125000)⟩, ⟨457, true, (3017/25000)⟩, ⟨67, false, (459397/1000000)⟩, ⟨47, false, (4189/8000)⟩, ⟨27, false, (466081/1000000)⟩, ⟨17, true, (29023/250000)⟩, ⟨169, false, (473381/1000000)⟩, ⟨467, true, (100079/1000000)⟩, ⟨167, true, (51523/500000)⟩, ⟨469, true, (71471/500000)⟩, ⟨269, false, (624923/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨148, true, (154403/500000)⟩, ⟨289, true, (92757/250000)⟩, ⟨269, true, (84459/250000)⟩, ⟨24, true, (39379/125000)⟩, ⟨47, true, (1573/10000)⟩, ⟨146, true, (97843/1000000)⟩, ⟨129, true, (4493/40000)⟩, ⟨137, true, (180063/1000000)⟩, ⟨26, false, (125189/250000)⟩, ⟨489, false, (42690442467/62500000000)⟩, ⟨149, false, (130287/250000)⟩, ⟨148, false, (46069275053/62500000000)⟩, ⟨458, false, (192948794751/500000000000)⟩, ⟨145, false, (130287/250000)⟩, ⟨135, false, (218197/250000)⟩, ⟨345, false, (234911/500000)⟩, ⟨129, false, (214393439/400000000)⟩, ⟨259, false, (29963/40000)⟩, ⟨249, false, (876287/1000000)⟩, ⟨248, false, (320308310823/500000000000)⟩, ⟨124, false, (109161571747/125000000000)⟩, ⟨59, false, (13121606701/20000000000)⟩, ⟨49, false, (415986128311/500000000000)⟩, ⟨38, false, (112331871181/250000000000)⟩, ⟨35, false, (218197/250000)⟩, ⟨34, false, (5037108907/6250000000)⟩, ⟨29, false, (445990119/800000000)⟩, ⟨24, false, (8584437767/12500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨135, true, (265089/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (119713/250000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (119713/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (265089/500000)⟩, ⟨34, true, (78050829417/250000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 17, 18, 19, 20, 22, 26, 27, 32, 33, 39, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 66, 68, 69, 70, 72, 75, 77, 79, 80, 82, 83, 84, 85, 86, 88, 89, 91, 94, 95, 96, 98, 100, 101, 103, 106, 107, 108, 109, 110, 111, 114] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [28, 50, 52, 4, 27, 26], ⟨478, false, (33931/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,9, true⟩, [29, 51, 53, 5, 54, 26], ⟨479, false, (39819/125000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,2, false⟩, [1, 48, 53, 12, 20, 4, 77], ⟨26, true, (140303/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [2, 49, 54, 13, 77, 4, 75], ⟨36, true, (85553/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [3, 50, 55, 14, 66, 26, 62], ⟨136, true, (43503/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [14, 50, 52, 16, 60, 59, 58], ⟨457, true, (129541/1000000)⟩⟩, ⟨.polynomial 24, [20, 44], ⟨18, true, (181857/1000000)⟩⟩, ⟨.polynomial 25, [8, 45], ⟨78, true, (42987/200000)⟩⟩]
def state5 : List Endpoint := [⟨78, true, (42987/200000)⟩, ⟨18, true, (181857/1000000)⟩, ⟨457, true, (129541/1000000)⟩, ⟨136, true, (43503/250000)⟩, ⟨36, true, (85553/500000)⟩, ⟨26, true, (140303/1000000)⟩, ⟨479, false, (39819/125000)⟩, ⟨478, false, (33931/62500)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 0, [5, 79, 73], ⟨24, true, (326303/1000000)⟩⟩, ⟨.polynomial 26, [5, 80, 70], ⟨34, true, (178553/500000)⟩⟩, ⟨.polynomial 27, [29, 78, 13], ⟨49, true, (93713/250000)⟩⟩, ⟨.polynomial 28, [81, 19, 61], ⟨15, true, (75523/250000)⟩⟩, ⟨.polynomial 29, [4, 80, 55], ⟨89, true, (80187/200000)⟩⟩, ⟨.polynomial 30, [74, 70, 23], ⟨347, true, (286079/1000000)⟩⟩, ⟨.polynomial 31, [8, 66, 64], ⟨145, true, (315541/1000000)⟩⟩, ⟨.polynomial 2, [67, 18, 62], ⟨149, true, (38819/125000)⟩⟩]
def state6 : List Endpoint := [⟨149, true, (38819/125000)⟩, ⟨145, true, (315541/1000000)⟩, ⟨347, true, (286079/1000000)⟩, ⟨89, true, (80187/200000)⟩, ⟨15, true, (75523/250000)⟩, ⟨49, true, (93713/250000)⟩, ⟨34, true, (178553/500000)⟩, ⟨24, true, (326303/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 32, [67, 28, 60], ⟨489, true, (164471/500000)⟩⟩, ⟨.polynomial 4, [8, 38, 93, 81, 52], ⟨29, true, (28969/250000)⟩⟩, ⟨.polynomial 5, [89, 82, 7, 83, 60], ⟨469, true, (144743/1000000)⟩⟩, ⟨.polynomial 33, [86, 2, 35, 79, 53], ⟨389, true, (6351/62500)⟩⟩, ⟨.polynomial 7, [2, 4, 89, 84, 57], ⟨129, true, (12083/100000)⟩⟩, ⟨.polynomial 8, [85, 66, 84, 2, 34], ⟨479, true, (6241/50000)⟩⟩, ⟨.polynomial 10, [67, 88, 85, 42, 39, 74, 47], ⟨267, true, (102/625)⟩⟩, ⟨.polynomial 11, [66, 89, 39, 75, 86, 38, 48], ⟨278, true, (20677/100000)⟩⟩]
def state7 : List Endpoint := [⟨278, true, (20677/100000)⟩, ⟨267, true, (102/625)⟩, ⟨479, true, (6241/50000)⟩, ⟨129, true, (12083/100000)⟩, ⟨389, true, (6351/62500)⟩, ⟨469, true, (144743/1000000)⟩, ⟨29, true, (28969/250000)⟩, ⟨489, true, (164471/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 12, [83, 95, 12, 85, 38, 78, 63], ⟨146, true, (118411/1000000)⟩⟩, ⟨.polynomial 13, [98, 77, 13, 11, 39, 19, 54], ⟨47, true, (196921/1000000)⟩⟩, ⟨.polynomial 14, [17, 74, 90, 96, 8, 20, 63], ⟨257, true, (66047/500000)⟩⟩, ⟨.polynomial 34, [17, 73, 1, 83, 28, 78, 27], ⟨68, true, (150117/1000000)⟩⟩, ⟨.polynomial 35, [90, 74, 80, 84, 50, 79, 28], ⟨168, true, (127719/1000000)⟩⟩, ⟨.polynomial 15, [20, 74, 94, 97, 100, 92, 27], ⟨26, true, (37391/250000)⟩⟩, ⟨.polynomial 17, [0, 101, 95], ⟨24, true, (83891/250000)⟩⟩, ⟨.polynomial 36, [102, 3, 82], ⟨48, true, (336117/1000000)⟩⟩]
def state8 : List Endpoint := [⟨48, true, (336117/1000000)⟩, ⟨24, true, (83891/250000)⟩, ⟨26, true, (37391/250000)⟩, ⟨168, true, (127719/1000000)⟩, ⟨68, true, (150117/1000000)⟩, ⟨257, true, (66047/500000)⟩, ⟨47, true, (196921/1000000)⟩, ⟨146, true, (118411/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨48, true, (336117/1000000)⟩, ⟨24, true, (83891/250000)⟩, ⟨26, true, (37391/250000)⟩, ⟨168, true, (127719/1000000)⟩, ⟨257, true, (66047/500000)⟩, ⟨47, true, (196921/1000000)⟩, ⟨146, true, (118411/1000000)⟩, ⟨278, true, (20677/100000)⟩, ⟨267, true, (102/625)⟩, ⟨479, true, (6241/50000)⟩, ⟨129, true, (12083/100000)⟩, ⟨389, true, (6351/62500)⟩, ⟨29, true, (28969/250000)⟩, ⟨145, true, (315541/1000000)⟩, ⟨89, true, (80187/200000)⟩, ⟨15, true, (75523/250000)⟩, ⟨34, true, (178553/500000)⟩, ⟨18, true, (181857/1000000)⟩, ⟨457, true, (129541/1000000)⟩, ⟨136, true, (43503/250000)⟩, ⟨478, false, (33931/62500)⟩, ⟨37, true, (82437/250000)⟩, ⟨67, false, (459397/1000000)⟩, ⟨47, false, (4189/8000)⟩, ⟨27, false, (466081/1000000)⟩, ⟨17, true, (29023/250000)⟩, ⟨137, true, (180063/1000000)⟩, ⟨26, false, (125189/250000)⟩, ⟨489, false, (42690442467/62500000000)⟩, ⟨149, false, (130287/250000)⟩, ⟨145, false, (130287/250000)⟩, ⟨135, false, (218197/250000)⟩, ⟨345, false, (234911/500000)⟩, ⟨129, false, (214393439/400000000)⟩, ⟨259, false, (29963/40000)⟩, ⟨249, false, (876287/1000000)⟩, ⟨248, false, (320308310823/500000000000)⟩, ⟨124, false, (109161571747/125000000000)⟩, ⟨59, false, (13121606701/20000000000)⟩, ⟨49, false, (415986128311/500000000000)⟩, ⟨38, false, (112331871181/250000000000)⟩, ⟨35, false, (218197/250000)⟩, ⟨34, false, (5037108907/6250000000)⟩, ⟨29, false, (445990119/800000000)⟩, ⟨24, false, (8584437767/12500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (265089/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (119713/250000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (119713/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (265089/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 19, 20, 22, 25, 26, 27, 31, 33, 37, 38, 39, 40, 54, 55, 56, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 108, 109] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 18, [5, 67, 9], ⟨49, true, (414741/1000000)⟩⟩, ⟨.polynomial 37, [36, 63, 10], ⟨247, false, (658467/1000000)⟩⟩, ⟨.polynomial 19, [10, 64, 49], ⟨269, true, (873/2500)⟩⟩, ⟨.polynomial 20, [10, 65, 48], ⟨289, true, (39277/100000)⟩⟩, ⟨.polynomial 21, [10, 57, 7], ⟨148, true, (33913/100000)⟩⟩, ⟨.polynomial 38, [26, 27], ⟨36, true, (45417/250000)⟩⟩, ⟨.polynomial 22, [21], ⟨13, true, (75523/250000)⟩⟩, ⟨.polynomial 23, [20], ⟨134, false, (684459/1000000)⟩⟩]
def state9 : List Endpoint := [⟨134, false, (684459/1000000)⟩, ⟨13, true, (75523/250000)⟩, ⟨36, true, (45417/250000)⟩, ⟨148, true, (33913/100000)⟩, ⟨289, true, (39277/100000)⟩, ⟨269, true, (873/2500)⟩, ⟨247, false, (658467/1000000)⟩, ⟨49, true, (414741/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [52, 72, 78, 10, 20, 43], ⟨269, false, (623263/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [53, 73, 79, 11, 8, 72], ⟨469, true, (30029/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [52, 70, 80, 4, 35, 36, 64], ⟨167, true, (105711/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [49, 61, 78, 80, 81, 67, 1], ⟨467, true, (1011/10000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [10, 0, 20, 76, 36, 35], ⟨67, false, (88167/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [48, 3, 10, 77, 79, 72, 24], ⟨368, true, (46957/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [49, 4, 11, 78, 47, 43], ⟨169, false, (118297/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [49, 65, 77, 19, 88, 30, 83], ⟨17, true, (118959/1000000)⟩⟩]
def state10 : List Endpoint := [⟨17, true, (118959/1000000)⟩, ⟨169, false, (118297/250000)⟩, ⟨368, true, (46957/500000)⟩, ⟨67, false, (88167/200000)⟩, ⟨467, true, (1011/10000)⟩, ⟨167, true, (105711/1000000)⟩, ⟨469, true, (30029/200000)⟩, ⟨269, false, (623263/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [7, 63, 78, 24, 43, 59], ⟨27, false, (232919/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [8, 64, 79, 25, 18, 87, 56], ⟨47, false, (25987/50000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [9, 65, 80, 26, 81, 8], ⟨479, true, (62979/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [11, 25, 38, 79, 93, 20, 92], ⟨26, true, (154667/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [50, 72, 74, 38, 36, 92, 13], ⟨37, true, (352611/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [51, 73, 75, 39, 53, 13], ⟨347, false, (262007/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [51, 71, 3, 76, 22, 39, 36], ⟨78, true, (248479/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [43, 71, 76, 11, 39, 2, 94], ⟨36, true, (91357/500000)⟩⟩]
def state11 : List Endpoint := [⟨36, true, (91357/500000)⟩, ⟨78, true, (248479/1000000)⟩, ⟨347, false, (262007/500000)⟩, ⟨37, true, (352611/1000000)⟩, ⟨26, true, (154667/1000000)⟩, ⟨479, true, (62979/500000)⟩, ⟨47, false, (25987/50000)⟩, ⟨27, false, (232919/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [9, 71, 73, 13, 37, 80, 79], ⟨457, true, (68369/500000)⟩⟩, ⟨.polynomial 24, [18, 65], ⟨18, true, (196909/1000000)⟩⟩, ⟨.polynomial 0, [6, 96, 90], ⟨24, true, (340667/1000000)⟩⟩, ⟨.polynomial 26, [3, 97, 87], ⟨34, true, (184357/500000)⟩⟩, ⟨.polynomial 27, [33, 95, 9], ⟨49, true, (415879/1000000)⟩⟩, ⟨.polynomial 28, [98, 13, 81], ⟨15, true, (304959/1000000)⟩⟩, ⟨.polynomial 29, [7, 97, 75], ⟨89, true, (434479/1000000)⟩⟩, ⟨.polynomial 30, [91, 88, 19], ⟨347, true, (2871/10000)⟩⟩]
def state12 : List Endpoint := [⟨347, true, (2871/10000)⟩, ⟨89, true, (434479/1000000)⟩, ⟨15, true, (304959/1000000)⟩, ⟨49, true, (415879/1000000)⟩, ⟨34, true, (184357/500000)⟩, ⟨24, true, (340667/1000000)⟩, ⟨18, true, (196909/1000000)⟩, ⟨457, true, (68369/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨347, true, (2871/10000)⟩, ⟨89, true, (434479/1000000)⟩, ⟨15, true, (304959/1000000)⟩, ⟨49, true, (415879/1000000)⟩, ⟨34, true, (184357/500000)⟩, ⟨24, true, (340667/1000000)⟩, ⟨18, true, (196909/1000000)⟩, ⟨457, true, (68369/500000)⟩, ⟨347, false, (262007/500000)⟩, ⟨37, true, (352611/1000000)⟩, ⟨479, true, (62979/500000)⟩, ⟨47, false, (25987/50000)⟩, ⟨27, false, (232919/500000)⟩, ⟨17, true, (118959/1000000)⟩, ⟨368, true, (46957/500000)⟩, ⟨67, false, (88167/200000)⟩, ⟨469, true, (30029/200000)⟩, ⟨269, false, (623263/1000000)⟩, ⟨13, true, (75523/250000)⟩, ⟨148, true, (33913/100000)⟩, ⟨289, true, (39277/100000)⟩, ⟨269, true, (873/2500)⟩, ⟨146, true, (118411/1000000)⟩, ⟨129, true, (12083/100000)⟩, ⟨137, true, (180063/1000000)⟩, ⟨26, false, (125189/250000)⟩, ⟨489, false, (42690442467/62500000000)⟩, ⟨149, false, (130287/250000)⟩, ⟨145, false, (130287/250000)⟩, ⟨135, false, (218197/250000)⟩, ⟨345, false, (234911/500000)⟩, ⟨129, false, (214393439/400000000)⟩, ⟨259, false, (29963/40000)⟩, ⟨249, false, (876287/1000000)⟩, ⟨248, false, (320308310823/500000000000)⟩, ⟨124, false, (109161571747/125000000000)⟩, ⟨59, false, (13121606701/20000000000)⟩, ⟨49, false, (415986128311/500000000000)⟩, ⟨38, false, (112331871181/250000000000)⟩, ⟨35, false, (218197/250000)⟩, ⟨34, false, (5037108907/6250000000)⟩, ⟨29, false, (445990119/800000000)⟩, ⟨24, false, (8584437767/12500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (265089/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (119713/250000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (119713/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265089/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 13, 14, 15, 16, 18, 19, 22, 23, 25, 27, 28, 29, 38, 42, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 31, [7, 52, 50], ⟨145, true, (161369/500000)⟩⟩, ⟨.polynomial 2, [53, 11, 48], ⟨149, true, (155979/500000)⟩⟩, ⟨.polynomial 32, [53, 18, 46], ⟨489, true, (67229/200000)⟩⟩, ⟨.polynomial 4, [8, 26, 73, 64, 38], ⟨29, true, (121041/1000000)⟩⟩, ⟨.polynomial 5, [72, 65, 7, 66, 46], ⟨469, true, (150299/1000000)⟩⟩, ⟨.polynomial 33, [69, 2, 25, 62, 39], ⟨389, true, (52909/500000)⟩⟩, ⟨.polynomial 7, [2, 4, 72, 67, 43], ⟨129, true, (61481/500000)⟩⟩, ⟨.polynomial 8, [68, 52, 67, 2, 24], ⟨479, true, (125981/1000000)⟩⟩]
def state13 : List Endpoint := [⟨479, true, (125981/1000000)⟩, ⟨129, true, (61481/500000)⟩, ⟨389, true, (52909/500000)⟩, ⟨469, true, (150299/1000000)⟩, ⟨29, true, (121041/1000000)⟩, ⟨489, true, (67229/200000)⟩, ⟨149, true, (155979/500000)⟩, ⟨145, true, (161369/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 10, [53, 71, 68, 30, 29, 60, 35], ⟨267, true, (84449/500000)⟩⟩, ⟨.polynomial 11, [52, 72, 29, 61, 69, 28, 36], ⟨278, true, (216061/1000000)⟩⟩, ⟨.polynomial 12, [66, 78, 12, 68, 28, 64, 49], ⟨146, true, (121177/1000000)⟩⟩, ⟨.polynomial 13, [80, 63, 13, 11, 29, 18, 40], ⟨47, true, (25517/125000)⟩⟩, ⟨.polynomial 14, [17, 60, 73, 79, 8, 19, 49], ⟨257, true, (135551/1000000)⟩⟩, ⟨.polynomial 34, [17, 59, 1, 27, 22, 64, 21], ⟨68, true, (164603/1000000)⟩⟩, ⟨.polynomial 35, [73, 60, 66, 28, 38, 65, 22], ⟨168, true, (133609/1000000)⟩⟩, ⟨.polynomial 39, [20, 59, 77, 16, 83, 35, 41], ⟨26, true, (159017/1000000)⟩⟩]
def state14 : List Endpoint := [⟨26, true, (159017/1000000)⟩, ⟨168, true, (133609/1000000)⟩, ⟨68, true, (164603/1000000)⟩, ⟨257, true, (135551/1000000)⟩, ⟨47, true, (25517/125000)⟩, ⟨146, true, (121177/1000000)⟩, ⟨278, true, (216061/1000000)⟩, ⟨267, true, (84449/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 17, [0, 84, 78], ⟨24, true, (345017/1000000)⟩⟩, ⟨.polynomial 36, [85, 3, 68], ⟨48, true, (350603/1000000)⟩⟩, ⟨.polynomial 18, [6, 83, 10], ⟨49, true, (423117/1000000)⟩⟩, ⟨.polynomial 37, [52, 79, 11], ⟨247, false, (328653/500000)⟩⟩, ⟨.polynomial 19, [11, 80, 65], ⟨269, true, (177449/500000)⟩⟩, ⟨.polynomial 20, [11, 81, 64], ⟨289, true, (402061/1000000)⟩⟩, ⟨.polynomial 21, [11, 73, 7], ⟨148, true, (173893/500000)⟩⟩, ⟨.polynomial 38, [32, 38], ⟨36, true, (100331/500000)⟩⟩]
def state15 : List Endpoint := [⟨36, true, (100331/500000)⟩, ⟨148, true, (173893/500000)⟩, ⟨289, true, (402061/1000000)⟩, ⟨269, true, (177449/500000)⟩, ⟨247, false, (328653/500000)⟩, ⟨49, true, (423117/1000000)⟩, ⟨48, true, (350603/1000000)⟩, ⟨24, true, (345017/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 22, [26], ⟨13, true, (304959/1000000)⟩⟩, ⟨.polynomial 23, [24], ⟨134, false, (338631/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [68, 88, 94, 10, 22, 59], ⟨269, false, (155641/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [69, 89, 95, 11, 8, 88], ⟨469, true, (151279/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [68, 86, 96, 4, 41, 52, 80], ⟨167, true, (53021/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [65, 77, 94, 96, 97, 83, 1], ⟨467, true, (101261/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [10, 0, 21, 92, 42, 41], ⟨67, false, (4379/10000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [64, 3, 10, 93, 95, 88, 25], ⟨368, true, (2359/25000)⟩⟩]
def state16 : List Endpoint := [⟨368, true, (2359/25000)⟩, ⟨67, false, (4379/10000)⟩, ⟨467, true, (101261/1000000)⟩, ⟨167, true, (53021/500000)⟩, ⟨469, true, (151279/1000000)⟩, ⟨269, false, (155641/250000)⟩, ⟨134, false, (338631/500000)⟩, ⟨13, true, (304959/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [65, 4, 11, 94, 63, 59], ⟨169, false, (118273/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [65, 81, 93, 20, 103, 35, 99], ⟨17, true, (23863/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [7, 79, 94, 25, 59, 75], ⟨27, false, (93147/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [8, 80, 95, 26, 18, 103, 72], ⟨47, false, (517977/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [9, 81, 96, 27, 97, 8], ⟨479, true, (126269/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [65, 87, 89, 44, 41, 106, 12], ⟨37, true, (356527/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [66, 88, 90, 45, 68, 12], ⟨347, false, (103877/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [66, 86, 2, 91, 21, 45, 40], ⟨78, true, (26673/100000)⟩⟩]
def state17 : List Endpoint := [⟨78, true, (26673/100000)⟩, ⟨347, false, (103877/200000)⟩, ⟨37, true, (356527/1000000)⟩, ⟨479, true, (126269/1000000)⟩, ⟨47, false, (517977/1000000)⟩, ⟨27, false, (93147/200000)⟩, ⟨17, true, (23863/200000)⟩, ⟨169, false, (118273/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨78, true, (26673/100000)⟩, ⟨347, false, (103877/200000)⟩, ⟨37, true, (356527/1000000)⟩, ⟨479, true, (126269/1000000)⟩, ⟨47, false, (517977/1000000)⟩, ⟨27, false, (93147/200000)⟩, ⟨17, true, (23863/200000)⟩, ⟨169, false, (118273/250000)⟩, ⟨368, true, (2359/25000)⟩, ⟨67, false, (4379/10000)⟩, ⟨467, true, (101261/1000000)⟩, ⟨167, true, (53021/500000)⟩, ⟨469, true, (151279/1000000)⟩, ⟨269, false, (155641/250000)⟩, ⟨13, true, (304959/1000000)⟩, ⟨36, true, (100331/500000)⟩, ⟨148, true, (173893/500000)⟩, ⟨289, true, (402061/1000000)⟩, ⟨269, true, (177449/500000)⟩, ⟨24, true, (345017/1000000)⟩, ⟨47, true, (25517/125000)⟩, ⟨146, true, (121177/1000000)⟩, ⟨129, true, (61481/500000)⟩, ⟨145, true, (161369/500000)⟩, ⟨137, true, (180063/1000000)⟩, ⟨26, false, (125189/250000)⟩, ⟨489, false, (42690442467/62500000000)⟩, ⟨149, false, (130287/250000)⟩, ⟨145, false, (130287/250000)⟩, ⟨135, false, (218197/250000)⟩, ⟨345, false, (234911/500000)⟩, ⟨129, false, (214393439/400000000)⟩, ⟨259, false, (29963/40000)⟩, ⟨249, false, (876287/1000000)⟩, ⟨248, false, (320308310823/500000000000)⟩, ⟨124, false, (109161571747/125000000000)⟩, ⟨59, false, (13121606701/20000000000)⟩, ⟨49, false, (415986128311/500000000000)⟩, ⟨38, false, (112331871181/250000000000)⟩, ⟨35, false, (218197/250000)⟩, ⟨34, false, (5037108907/6250000000)⟩, ⟨29, false, (445990119/800000000)⟩, ⟨24, false, (8584437767/12500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (265089/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (119713/250000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (119713/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265089/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 23, 28, 29, 33, 39, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [7, 45, 47, 11, 23, 54, 53], ⟨457, true, (138161/1000000)⟩⟩, ⟨.polynomial 24, [15, 39], ⟨18, true, (198777/1000000)⟩⟩, ⟨.polynomial 26, [17, 70, 60], ⟨34, true, (193331/500000)⟩⟩, ⟨.polynomial 27, [23, 68, 6], ⟨49, true, (84681/200000)⟩⟩, ⟨.polynomial 28, [71, 10, 54], ⟨15, true, (61063/200000)⟩⟩, ⟨.polynomial 29, [5, 70, 48], ⟨89, true, (45273/100000)⟩⟩, ⟨.polynomial 30, [64, 61, 16], ⟨347, true, (287261/1000000)⟩⟩, ⟨.polynomial 31, [6, 59, 57], ⟨145, true, (324161/1000000)⟩⟩]
def state18 : List Endpoint := [⟨145, true, (324161/1000000)⟩, ⟨347, true, (287261/1000000)⟩, ⟨89, true, (45273/100000)⟩, ⟨15, true, (61063/200000)⟩, ⟨49, true, (84681/200000)⟩, ⟨34, true, (193331/500000)⟩, ⟨18, true, (198777/1000000)⟩, ⟨457, true, (138161/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 2, [60, 11, 55], ⟨149, true, (312269/1000000)⟩⟩, ⟨.polynomial 32, [60, 21, 53], ⟨489, true, (337279/1000000)⟩⟩, ⟨.polynomial 4, [29, 32, 80, 71, 45], ⟨29, true, (24497/200000)⟩⟩, ⟨.polynomial 5, [79, 72, 7, 73, 53], ⟨469, true, (75659/500000)⟩⟩, ⟨.polynomial 33, [76, 2, 29, 69, 46], ⟨389, true, (107331/1000000)⟩⟩, ⟨.polynomial 7, [2, 4, 79, 74, 50], ⟨129, true, (2471/20000)⟩⟩, ⟨.polynomial 8, [75, 59, 74, 2, 27], ⟨479, true, (5051/40000)⟩⟩, ⟨.polynomial 10, [60, 78, 75, 36, 33, 67, 42], ⟨267, true, (21301/125000)⟩⟩]
def state19 : List Endpoint := [⟨267, true, (21301/125000)⟩, ⟨479, true, (5051/40000)⟩, ⟨129, true, (2471/20000)⟩, ⟨389, true, (107331/1000000)⟩, ⟨469, true, (75659/500000)⟩, ⟨29, true, (24497/200000)⟩, ⟨489, true, (337279/1000000)⟩, ⟨149, true, (312269/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 11, [59, 79, 33, 68, 76, 32, 43], ⟨278, true, (3426/15625)⟩⟩, ⟨.polynomial 12, [73, 85, 12, 75, 31, 71, 56], ⟨146, true, (1519/12500)⟩⟩, ⟨.polynomial 13, [87, 70, 13, 11, 32, 17, 47], ⟨47, true, (25657/125000)⟩⟩, ⟨.polynomial 14, [38, 67, 80, 86, 8, 18, 56], ⟨257, true, (34121/250000)⟩⟩, ⟨.polynomial 34, [17, 66, 1, 28, 22, 71, 21], ⟨68, true, (42591/250000)⟩⟩, ⟨.polynomial 35, [80, 67, 73, 29, 45, 72, 22], ⟨168, true, (134879/1000000)⟩⟩, ⟨.polynomial 39, [41, 66, 84, 16, 90, 39, 48], ⟨26, true, (163359/1000000)⟩⟩, ⟨.polynomial 17, [0, 91, 85], ⟨24, true, (349359/1000000)⟩⟩]
def state20 : List Endpoint := [⟨24, true, (349359/1000000)⟩, ⟨26, true, (163359/1000000)⟩, ⟨168, true, (134879/1000000)⟩, ⟨68, true, (42591/250000)⟩, ⟨257, true, (34121/250000)⟩, ⟨47, true, (25657/125000)⟩, ⟨146, true, (1519/12500)⟩, ⟨278, true, (3426/15625)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 36, [92, 3, 75], ⟨48, true, (89091/250000)⟩⟩, ⟨.polynomial 18, [6, 90, 10], ⟨49, true, (424531/1000000)⟩⟩, ⟨.polynomial 37, [59, 86, 11], ⟨247, false, (164253/250000)⟩⟩, ⟨.polynomial 19, [11, 87, 72], ⟨269, true, (44551/125000)⟩⟩, ⟨.polynomial 20, [11, 88, 71], ⟨289, true, (25329/62500)⟩⟩, ⟨.polynomial 21, [11, 80, 7], ⟨148, true, (349399/1000000)⟩⟩, ⟨.polynomial 38, [32, 39], ⟨36, true, (203913/1000000)⟩⟩, ⟨.polynomial 22, [26], ⟨13, true, (61063/200000)⟩⟩]
def state21 : List Endpoint := [⟨13, true, (61063/200000)⟩, ⟨36, true, (203913/1000000)⟩, ⟨148, true, (349399/1000000)⟩, ⟨289, true, (25329/62500)⟩, ⟨269, true, (44551/125000)⟩, ⟨247, false, (164253/250000)⟩, ⟨49, true, (424531/1000000)⟩, ⟨48, true, (89091/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 23, [24], ⟨134, false, (675839/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [75, 95, 101, 10, 22, 66], ⟨269, false, (19449/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [76, 96, 102, 11, 8, 95], ⟨469, true, (15147/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [75, 93, 103, 4, 41, 59, 87], ⟨167, true, (106083/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [72, 84, 101, 103, 104, 90, 1], ⟨467, true, (12661/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [10, 0, 21, 99, 42, 41], ⟨67, false, (109151/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [71, 3, 10, 100, 102, 95, 25], ⟨368, true, (2363/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [72, 4, 11, 101, 70, 66], ⟨169, false, (236533/500000)⟩⟩]
def state22 : List Endpoint := [⟨169, false, (236533/500000)⟩, ⟨368, true, (2363/25000)⟩, ⟨67, false, (109151/250000)⟩, ⟨467, true, (12661/125000)⟩, ⟨167, true, (106083/1000000)⟩, ⟨469, true, (15147/100000)⟩, ⟨269, false, (19449/31250)⟩, ⟨134, false, (675839/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨169, false, (236533/500000)⟩, ⟨368, true, (2363/25000)⟩, ⟨67, false, (109151/250000)⟩, ⟨467, true, (12661/125000)⟩, ⟨167, true, (106083/1000000)⟩, ⟨469, true, (15147/100000)⟩, ⟨269, false, (19449/31250)⟩, ⟨134, false, (675839/1000000)⟩, ⟨13, true, (61063/200000)⟩, ⟨36, true, (203913/1000000)⟩, ⟨148, true, (349399/1000000)⟩, ⟨289, true, (25329/62500)⟩, ⟨269, true, (44551/125000)⟩, ⟨48, true, (89091/250000)⟩, ⟨24, true, (349359/1000000)⟩, ⟨257, true, (34121/250000)⟩, ⟨47, true, (25657/125000)⟩, ⟨146, true, (1519/12500)⟩, ⟨267, true, (21301/125000)⟩, ⟨129, true, (2471/20000)⟩, ⟨145, true, (324161/1000000)⟩, ⟨89, true, (45273/100000)⟩, ⟨15, true, (61063/200000)⟩, ⟨34, true, (193331/500000)⟩, ⟨18, true, (198777/1000000)⟩, ⟨457, true, (138161/1000000)⟩, ⟨137, true, (180063/1000000)⟩, ⟨26, false, (125189/250000)⟩, ⟨489, false, (42690442467/62500000000)⟩, ⟨149, false, (130287/250000)⟩, ⟨145, false, (130287/250000)⟩, ⟨135, false, (218197/250000)⟩, ⟨345, false, (234911/500000)⟩, ⟨129, false, (214393439/400000000)⟩, ⟨259, false, (29963/40000)⟩, ⟨249, false, (876287/1000000)⟩, ⟨248, false, (320308310823/500000000000)⟩, ⟨124, false, (109161571747/125000000000)⟩, ⟨59, false, (13121606701/20000000000)⟩, ⟨49, false, (415986128311/500000000000)⟩, ⟨38, false, (112331871181/250000000000)⟩, ⟨35, false, (218197/250000)⟩, ⟨34, false, (5037108907/6250000000)⟩, ⟨29, false, (445990119/800000000)⟩, ⟨24, false, (8584437767/12500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (265089/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (119713/250000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (119713/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265089/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 20, 21, 22, 24, 26, 32, 34, 35, 37, 38, 39, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [34, 50, 62, 15, 72, 22, 68], ⟨17, true, (119359/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [7, 48, 63, 19, 28, 44], ⟨27, false, (232853/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [8, 49, 64, 20, 16, 72, 41], ⟨47, false, (517229/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [9, 50, 65, 21, 66, 8], ⟨479, true, (126337/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [34, 56, 58, 29, 27, 75, 12], ⟨37, true, (179979/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [35, 57, 59, 30, 37, 12], ⟨347, false, (51847/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [35, 55, 2, 60, 19, 30, 27], ⟨78, true, (272217/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [7, 54, 56, 11, 27, 63, 62], ⟨457, true, (138443/1000000)⟩⟩]
def state23 : List Endpoint := [⟨457, true, (138443/1000000)⟩, ⟨78, true, (272217/1000000)⟩, ⟨347, false, (51847/100000)⟩, ⟨37, true, (179979/500000)⟩, ⟨479, true, (126337/1000000)⟩, ⟨47, false, (517229/1000000)⟩, ⟨27, false, (232853/500000)⟩, ⟨17, true, (119359/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 24, [16, 48], ⟨18, true, (199009/1000000)⟩⟩, ⟨.polynomial 26, [18, 79, 69], ⟨34, true, (389913/1000000)⟩⟩, ⟨.polynomial 27, [26, 77, 6], ⟨49, true, (424593/1000000)⟩⟩, ⟨.polynomial 28, [80, 10, 63], ⟨15, true, (305359/1000000)⟩⟩, ⟨.polynomial 29, [5, 79, 57], ⟨89, true, (458217/1000000)⟩⟩, ⟨.polynomial 30, [73, 70, 16], ⟨347, true, (35911/125000)⟩⟩, ⟨.polynomial 31, [6, 68, 66], ⟨145, true, (324443/1000000)⟩⟩, ⟨.polynomial 2, [69, 11, 64], ⟨149, true, (312337/1000000)⟩⟩]
def state24 : List Endpoint := [⟨149, true, (312337/1000000)⟩, ⟨145, true, (324443/1000000)⟩, ⟨347, true, (35911/125000)⟩, ⟨89, true, (458217/1000000)⟩, ⟨15, true, (305359/1000000)⟩, ⟨49, true, (424593/1000000)⟩, ⟨34, true, (389913/1000000)⟩, ⟨18, true, (199009/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 32, [69, 21, 62], ⟨489, true, (33747/100000)⟩⟩, ⟨.polynomial 4, [31, 36, 89, 80, 54], ⟨29, true, (30833/250000)⟩⟩, ⟨.polynomial 5, [88, 81, 7, 82, 62], ⟨469, true, (151479/1000000)⟩⟩, ⟨.polynomial 33, [85, 2, 30, 78, 55], ⟨389, true, (6739/62500)⟩⟩, ⟨.polynomial 7, [2, 4, 88, 83, 59], ⟨129, true, (61939/500000)⟩⟩, ⟨.polynomial 8, [84, 68, 83, 2, 27], ⟨479, true, (126339/1000000)⟩⟩, ⟨.polynomial 10, [69, 87, 84, 39, 34, 76, 51], ⟨267, true, (170739/1000000)⟩⟩, ⟨.polynomial 11, [68, 88, 34, 77, 85, 33, 52], ⟨278, true, (220123/1000000)⟩⟩]
def state25 : List Endpoint := [⟨278, true, (220123/1000000)⟩, ⟨267, true, (170739/1000000)⟩, ⟨479, true, (126339/1000000)⟩, ⟨129, true, (61939/500000)⟩, ⟨389, true, (6739/62500)⟩, ⟨469, true, (151479/1000000)⟩, ⟨29, true, (30833/250000)⟩, ⟨489, true, (33747/100000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 12, [82, 94, 12, 84, 32, 80, 65], ⟨146, true, (121563/1000000)⟩⟩, ⟨.polynomial 13, [96, 79, 13, 11, 33, 17, 56], ⟨47, true, (41087/200000)⟩⟩, ⟨.polynomial 14, [40, 76, 89, 95, 8, 18, 65], ⟨257, true, (2143/15625)⟩⟩, ⟨.polynomial 34, [17, 75, 1, 28, 22, 80, 21], ⟨68, true, (171959/1000000)⟩⟩, ⟨.polynomial 35, [89, 76, 82, 29, 54, 81, 22], ⟨168, true, (67573/500000)⟩⟩, ⟨.polynomial 39, [43, 75, 93, 16, 99, 40, 57], ⟨26, true, (165133/1000000)⟩⟩, ⟨.polynomial 17, [0, 100, 94], ⟨24, true, (351133/1000000)⟩⟩, ⟨.polynomial 36, [101, 3, 84], ⟨48, true, (357959/1000000)⟩⟩]
def state26 : List Endpoint := [⟨48, true, (357959/1000000)⟩, ⟨24, true, (351133/1000000)⟩, ⟨26, true, (165133/1000000)⟩, ⟨168, true, (67573/500000)⟩, ⟨68, true, (171959/1000000)⟩, ⟨257, true, (2143/15625)⟩, ⟨47, true, (41087/200000)⟩, ⟨146, true, (121563/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨48, true, (357959/1000000)⟩, ⟨24, true, (351133/1000000)⟩, ⟨26, true, (165133/1000000)⟩, ⟨168, true, (67573/500000)⟩, ⟨257, true, (2143/15625)⟩, ⟨47, true, (41087/200000)⟩, ⟨146, true, (121563/1000000)⟩, ⟨278, true, (220123/1000000)⟩, ⟨267, true, (170739/1000000)⟩, ⟨479, true, (126339/1000000)⟩, ⟨129, true, (61939/500000)⟩, ⟨389, true, (6739/62500)⟩, ⟨29, true, (30833/250000)⟩, ⟨145, true, (324443/1000000)⟩, ⟨89, true, (458217/1000000)⟩, ⟨15, true, (305359/1000000)⟩, ⟨34, true, (389913/1000000)⟩, ⟨18, true, (199009/1000000)⟩, ⟨457, true, (138443/1000000)⟩, ⟨37, true, (179979/500000)⟩, ⟨47, false, (517229/1000000)⟩, ⟨27, false, (232853/500000)⟩, ⟨17, true, (119359/1000000)⟩, ⟨67, false, (109151/250000)⟩, ⟨137, true, (180063/1000000)⟩, ⟨26, false, (125189/250000)⟩, ⟨489, false, (42690442467/62500000000)⟩, ⟨149, false, (130287/250000)⟩, ⟨145, false, (130287/250000)⟩, ⟨135, false, (218197/250000)⟩, ⟨345, false, (234911/500000)⟩, ⟨129, false, (214393439/400000000)⟩, ⟨259, false, (29963/40000)⟩, ⟨249, false, (876287/1000000)⟩, ⟨248, false, (320308310823/500000000000)⟩, ⟨124, false, (109161571747/125000000000)⟩, ⟨59, false, (13121606701/20000000000)⟩, ⟨49, false, (415986128311/500000000000)⟩, ⟨38, false, (112331871181/250000000000)⟩, ⟨35, false, (218197/250000)⟩, ⟨34, false, (5037108907/6250000000)⟩, ⟨29, false, (445990119/800000000)⟩, ⟨24, false, (8584437767/12500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (265089/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (119713/250000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (119713/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265089/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 19, 20, 22, 23, 24, 27, 29, 30, 31, 34, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 18, [5, 65, 9], ⟨49, true, (212387/500000)⟩⟩, ⟨.polynomial 37, [34, 61, 10], ⟨247, false, (164237/250000)⟩⟩, ⟨.polynomial 19, [10, 62, 47], ⟨269, true, (356739/1000000)⟩⟩, ⟨.polynomial 20, [10, 63, 46], ⟨289, true, (406123/1000000)⟩⟩, ⟨.polynomial 21, [10, 55, 7], ⟨148, true, (349709/1000000)⟩⟩, ⟨.polynomial 38, [24, 28], ⟨36, true, (51583/250000)⟩⟩, ⟨.polynomial 22, [21], ⟨13, true, (305359/1000000)⟩⟩, ⟨.polynomial 23, [20], ⟨134, false, (675557/1000000)⟩⟩]
def state27 : List Endpoint := [⟨134, false, (675557/1000000)⟩, ⟨13, true, (305359/1000000)⟩, ⟨36, true, (51583/250000)⟩, ⟨148, true, (349709/1000000)⟩, ⟨289, true, (406123/1000000)⟩, ⟨269, true, (356739/1000000)⟩, ⟨247, false, (164237/250000)⟩, ⟨49, true, (212387/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [50, 70, 76, 10, 20, 41], ⟨269, false, (622253/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [51, 71, 77, 11, 8, 70], ⟨469, true, (151503/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [50, 68, 78, 4, 32, 34, 62], ⟨167, true, (13261/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [47, 59, 76, 78, 79, 65, 1], ⟨467, true, (25323/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [10, 0, 20, 74, 33, 32], ⟨67, false, (87213/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [46, 3, 10, 75, 77, 70, 24], ⟨368, true, (94573/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [47, 4, 11, 76, 45, 41], ⟨169, false, (473061/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [47, 63, 75, 19, 85, 30, 81], ⟨17, true, (23873/200000)⟩⟩]
def state28 : List Endpoint := [⟨17, true, (23873/200000)⟩, ⟨169, false, (473061/1000000)⟩, ⟨368, true, (94573/1000000)⟩, ⟨67, false, (87213/200000)⟩, ⟨467, true, (25323/250000)⟩, ⟨167, true, (13261/125000)⟩, ⟨469, true, (151503/1000000)⟩, ⟨269, false, (622253/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [7, 61, 76, 24, 41, 57], ⟨27, false, (465689/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [8, 62, 77, 25, 18, 85, 54], ⟨47, false, (258453/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [9, 63, 78, 26, 79, 8], ⟨479, true, (63183/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [47, 69, 71, 37, 35, 88, 12], ⟨37, true, (360567/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [48, 70, 72, 38, 50, 12], ⟨347, false, (518289/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [48, 68, 2, 73, 21, 38, 35], ⟨78, true, (27363/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [7, 67, 69, 11, 35, 76, 75], ⟨457, true, (138499/1000000)⟩⟩, ⟨.polynomial 24, [16, 61], ⟨18, true, (99519/500000)⟩⟩]
def state29 : List Endpoint := [⟨18, true, (99519/500000)⟩, ⟨457, true, (138499/1000000)⟩, ⟨78, true, (27363/100000)⟩, ⟨347, false, (518289/1000000)⟩, ⟨37, true, (360567/1000000)⟩, ⟨479, true, (63183/500000)⟩, ⟨47, false, (258453/500000)⟩, ⟨27, false, (465689/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 26, [18, 92, 82], ⟨34, true, (98083/250000)⟩⟩, ⟨.polynomial 28, [92, 9, 75], ⟨15, true, (61073/200000)⟩⟩, ⟨.polynomial 29, [4, 91, 69], ⟨89, true, (45963/100000)⟩⟩, ⟨.polynomial 40, [60, 87, 8], ⟨247, false, (656921/1000000)⟩⟩, ⟨.polynomial 30, [86, 83, 16], ⟨347, true, (71823/250000)⟩⟩, ⟨.polynomial 31, [6, 81, 79], ⟨145, true, (324499/1000000)⟩⟩, ⟨.polynomial 2, [82, 11, 77], ⟨149, true, (156183/500000)⟩⟩, ⟨.polynomial 32, [82, 21, 75], ⟨489, true, (337503/1000000)⟩⟩]
def state30 : List Endpoint := [⟨489, true, (337503/1000000)⟩, ⟨149, true, (156183/500000)⟩, ⟨145, true, (324499/1000000)⟩, ⟨347, true, (71823/250000)⟩, ⟨247, false, (656921/1000000)⟩, ⟨89, true, (45963/100000)⟩, ⟨15, true, (61073/200000)⟩, ⟨34, true, (98083/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨489, true, (337503/1000000)⟩, ⟨149, true, (156183/500000)⟩, ⟨145, true, (324499/1000000)⟩, ⟨347, true, (71823/250000)⟩, ⟨247, false, (656921/1000000)⟩, ⟨89, true, (45963/100000)⟩, ⟨15, true, (61073/200000)⟩, ⟨34, true, (98083/250000)⟩, ⟨18, true, (99519/500000)⟩, ⟨457, true, (138499/1000000)⟩, ⟨347, false, (518289/1000000)⟩, ⟨37, true, (360567/1000000)⟩, ⟨479, true, (63183/500000)⟩, ⟨47, false, (258453/500000)⟩, ⟨27, false, (465689/1000000)⟩, ⟨368, true, (94573/1000000)⟩, ⟨67, false, (87213/200000)⟩, ⟨167, true, (13261/125000)⟩, ⟨13, true, (305359/1000000)⟩, ⟨148, true, (349709/1000000)⟩, ⟨289, true, (406123/1000000)⟩, ⟨269, true, (356739/1000000)⟩, ⟨24, true, (351133/1000000)⟩, ⟨146, true, (121563/1000000)⟩, ⟨129, true, (61939/500000)⟩, ⟨137, true, (180063/1000000)⟩, ⟨26, false, (125189/250000)⟩, ⟨489, false, (42690442467/62500000000)⟩, ⟨149, false, (130287/250000)⟩, ⟨145, false, (130287/250000)⟩, ⟨135, false, (218197/250000)⟩, ⟨345, false, (234911/500000)⟩, ⟨129, false, (214393439/400000000)⟩, ⟨249, false, (876287/1000000)⟩, ⟨248, false, (320308310823/500000000000)⟩, ⟨124, false, (109161571747/125000000000)⟩, ⟨59, false, (13121606701/20000000000)⟩, ⟨49, false, (415986128311/500000000000)⟩, ⟨38, false, (112331871181/250000000000)⟩, ⟨35, false, (218197/250000)⟩, ⟨34, false, (5037108907/6250000000)⟩, ⟨29, false, (445990119/800000000)⟩, ⟨24, false, (8584437767/12500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (265089/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (119713/250000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (119713/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265089/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 18, 19, 21, 25, 27, 28, 29, 33, 38, 42, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 4, [22, 24, 70, 61, 35], ⟨29, true, (24743/200000)⟩⟩, ⟨.polynomial 33, [65, 1, 21, 58, 35], ⟨389, true, (53977/500000)⟩⟩, ⟨.polynomial 7, [1, 3, 68, 63, 39], ⟨129, true, (62013/500000)⟩⟩, ⟨.polynomial 10, [48, 66, 63, 26, 24, 55, 31], ⟨267, true, (85403/500000)⟩⟩, ⟨.polynomial 11, [47, 67, 24, 56, 64, 23, 32], ⟨278, true, (55083/250000)⟩⟩, ⟨.polynomial 12, [61, 73, 11, 63, 23, 59, 44], ⟨146, true, (3799/31250)⟩⟩, ⟨.polynomial 13, [75, 58, 12, 9, 24, 15, 36], ⟨47, true, (41093/200000)⟩⟩, ⟨.polynomial 34, [14, 53, 0, 22, 18, 58, 17], ⟨68, true, (172589/1000000)⟩⟩]
def state31 : List Endpoint := [⟨68, true, (172589/1000000)⟩, ⟨47, true, (41093/200000)⟩, ⟨146, true, (3799/31250)⟩, ⟨278, true, (55083/250000)⟩, ⟨267, true, (85403/500000)⟩, ⟨129, true, (62013/500000)⟩, ⟨389, true, (53977/500000)⟩, ⟨29, true, (24743/200000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 35, [67, 54, 60, 23, 33, 59, 18], ⟨168, true, (135203/1000000)⟩⟩, ⟨.polynomial 39, [31, 53, 71, 14, 77, 29, 36], ⟨26, true, (41421/250000)⟩⟩, ⟨.polynomial 17, [0, 78, 72], ⟨24, true, (87921/250000)⟩⟩, ⟨.polynomial 36, [79, 3, 62], ⟨48, true, (358589/1000000)⟩⟩, ⟨.polynomial 18, [5, 77, 24], ⟨49, true, (424831/1000000)⟩⟩, ⟨.polynomial 19, [9, 73, 58], ⟨269, true, (178403/500000)⟩⟩, ⟨.polynomial 20, [9, 74, 57], ⟨289, true, (101583/250000)⟩⟩, ⟨.polynomial 21, [9, 66, 6], ⟨148, true, (349771/1000000)⟩⟩]
def state32 : List Endpoint := [⟨148, true, (349771/1000000)⟩, ⟨289, true, (101583/250000)⟩, ⟨269, true, (178403/500000)⟩, ⟨49, true, (424831/1000000)⟩, ⟨48, true, (358589/1000000)⟩, ⟨24, true, (87921/250000)⟩, ⟨26, true, (41421/250000)⟩, ⟨168, true, (135203/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 38, [27, 32], ⟨36, true, (206871/1000000)⟩⟩, ⟨.polynomial 22, [23], ⟨13, true, (61073/200000)⟩⟩, ⟨.polynomial 23, [20], ⟨134, false, (675501/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [61, 81, 87, 9, 18, 52], ⟨269, false, (622201/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [62, 82, 88, 10, 7, 81], ⟨469, true, (151511/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [57, 69, 86, 88, 89, 75, 0], ⟨467, true, (101293/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [26, 0, 18, 84, 36, 35], ⟨67, false, (435831/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [56, 2, 9, 85, 87, 80, 21], ⟨368, true, (94587/1000000)⟩⟩]
def state33 : List Endpoint := [⟨368, true, (94587/1000000)⟩, ⟨67, false, (435831/1000000)⟩, ⟨467, true, (101293/1000000)⟩, ⟨469, true, (151511/1000000)⟩, ⟨269, false, (622201/1000000)⟩, ⟨134, false, (675501/1000000)⟩, ⟨13, true, (61073/200000)⟩, ⟨36, true, (206871/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [57, 3, 10, 86, 56, 52], ⟨169, false, (23653/50000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [5, 70, 85, 21, 51, 66], ⟨27, false, (465681/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [6, 71, 86, 22, 15, 94, 63], ⟨47, false, (516797/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [7, 72, 87, 23, 88, 6], ⟨479, true, (63189/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [57, 78, 80, 37, 35, 97, 10], ⟨37, true, (180501/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [58, 79, 81, 38, 60, 10], ⟨347, false, (518253/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [58, 77, 2, 82, 18, 38, 35], ⟨78, true, (274013/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [6, 76, 78, 48, 33, 85, 84], ⟨457, true, (13851/100000)⟩⟩]
def state34 : List Endpoint := [⟨457, true, (13851/100000)⟩, ⟨78, true, (274013/1000000)⟩, ⟨347, false, (518253/1000000)⟩, ⟨37, true, (180501/500000)⟩, ⟨479, true, (63189/500000)⟩, ⟨47, false, (516797/1000000)⟩, ⟨27, false, (465681/1000000)⟩, ⟨169, false, (23653/50000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨457, true, (13851/100000)⟩, ⟨78, true, (274013/1000000)⟩, ⟨347, false, (518253/1000000)⟩, ⟨37, true, (180501/500000)⟩, ⟨479, true, (63189/500000)⟩, ⟨47, false, (516797/1000000)⟩, ⟨27, false, (465681/1000000)⟩, ⟨368, true, (94587/1000000)⟩, ⟨67, false, (435831/1000000)⟩, ⟨467, true, (101293/1000000)⟩, ⟨13, true, (61073/200000)⟩, ⟨36, true, (206871/1000000)⟩, ⟨148, true, (349771/1000000)⟩, ⟨289, true, (101583/250000)⟩, ⟨269, true, (178403/500000)⟩, ⟨24, true, (87921/250000)⟩, ⟨47, true, (41093/200000)⟩, ⟨146, true, (3799/31250)⟩, ⟨129, true, (62013/500000)⟩, ⟨15, true, (61073/200000)⟩, ⟨167, true, (13261/125000)⟩, ⟨26, false, (125189/250000)⟩, ⟨489, false, (42690442467/62500000000)⟩, ⟨149, false, (130287/250000)⟩, ⟨145, false, (130287/250000)⟩, ⟨135, false, (218197/250000)⟩, ⟨345, false, (234911/500000)⟩, ⟨129, false, (214393439/400000000)⟩, ⟨249, false, (876287/1000000)⟩, ⟨248, false, (320308310823/500000000000)⟩, ⟨124, false, (109161571747/125000000000)⟩, ⟨59, false, (13121606701/20000000000)⟩, ⟨49, false, (415986128311/500000000000)⟩, ⟨38, false, (112331871181/250000000000)⟩, ⟨35, false, (218197/250000)⟩, ⟨34, false, (5037108907/6250000000)⟩, ⟨29, false, (445990119/800000000)⟩, ⟨24, false, (8584437767/12500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (265089/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (119713/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265089/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 14, 15, 16, 17, 18, 21, 25, 26, 29, 38, 49, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 24, [10, 33], ⟨18, true, (99521/500000)⟩⟩, ⟨.polynomial 26, [12, 63, 54], ⟨34, true, (392871/1000000)⟩⟩, ⟨.polynomial 27, [18, 61, 6], ⟨49, true, (424843/1000000)⟩⟩, ⟨.polynomial 29, [4, 62, 41], ⟨89, true, (460013/1000000)⟩⟩, ⟨.polynomial 40, [32, 58, 8], ⟨247, false, (656909/1000000)⟩⟩, ⟨.polynomial 30, [58, 55, 14], ⟨347, true, (287293/1000000)⟩⟩, ⟨.polynomial 31, [6, 53, 51], ⟨145, true, (32451/100000)⟩⟩, ⟨.polynomial 2, [54, 11, 49], ⟨149, true, (156189/500000)⟩⟩]
def state35 : List Endpoint := [⟨149, true, (156189/500000)⟩, ⟨145, true, (32451/100000)⟩, ⟨347, true, (287293/1000000)⟩, ⟨247, false, (656909/1000000)⟩, ⟨89, true, (460013/1000000)⟩, ⟨49, true, (424843/1000000)⟩, ⟨34, true, (392871/1000000)⟩, ⟨18, true, (99521/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 4, [23, 26, 72, 63, 38], ⟨29, true, (123853/1000000)⟩⟩, ⟨.polynomial 5, [71, 64, 6, 65, 46], ⟨469, true, (151513/1000000)⟩⟩, ⟨.polynomial 7, [1, 2, 70, 65, 42], ⟨129, true, (124079/1000000)⟩⟩, ⟨.polynomial 10, [51, 68, 65, 28, 25, 58, 34], ⟨267, true, (170819/1000000)⟩⟩, ⟨.polynomial 11, [50, 69, 25, 59, 66, 24, 35], ⟨278, true, (11019/50000)⟩⟩, ⟨.polynomial 12, [64, 75, 32, 66, 23, 62, 47], ⟨146, true, (121569/1000000)⟩⟩, ⟨.polynomial 13, [77, 61, 33, 8, 24, 14, 39], ⟨47, true, (20547/100000)⟩⟩, ⟨.polynomial 34, [13, 56, 0, 22, 18, 61, 17], ⟨68, true, (86391/500000)⟩⟩]
def state36 : List Endpoint := [⟨68, true, (86391/500000)⟩, ⟨47, true, (20547/100000)⟩, ⟨146, true, (121569/1000000)⟩, ⟨278, true, (11019/50000)⟩, ⟨267, true, (170819/1000000)⟩, ⟨129, true, (124079/1000000)⟩, ⟨469, true, (151513/1000000)⟩, ⟨29, true, (123853/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 39, [31, 55, 72, 12, 78, 29, 38], ⟨26, true, (2073/12500)⟩⟩, ⟨.polynomial 17, [0, 79, 73], ⟨24, true, (2199/6250)⟩⟩, ⟨.polynomial 36, [80, 2, 64], ⟨48, true, (179391/500000)⟩⟩, ⟨.polynomial 19, [7, 73, 59], ⟨269, true, (356819/1000000)⟩⟩, ⟨.polynomial 20, [7, 74, 58], ⟨289, true, (20319/50000)⟩⟩, ⟨.polynomial 41, [67, 11, 60], ⟨489, true, (337513/1000000)⟩⟩, ⟨.polynomial 38, [25, 30], ⟨36, true, (207203/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [60, 79, 85, 6, 14, 51], ⟨269, false, (622183/1000000)⟩⟩]
def state37 : List Endpoint := [⟨269, false, (622183/1000000)⟩, ⟨36, true, (207203/1000000)⟩, ⟨489, true, (337513/1000000)⟩, ⟨289, true, (20319/50000)⟩, ⟨269, true, (356819/1000000)⟩, ⟨48, true, (179391/500000)⟩, ⟨24, true, (2199/6250)⟩, ⟨26, true, (2073/12500)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [55, 67, 83, 85, 86, 73, 14], ⟨467, true, (50647/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [20, 0, 13, 81, 31, 30], ⟨67, false, (435751/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [54, 16, 6, 82, 53, 49], ⟨169, false, (473059/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [3, 67, 81, 15, 48, 63], ⟨27, false, (465679/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [4, 68, 82, 16, 10, 90, 60], ⟨47, false, (103353/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [5, 69, 83, 17, 84, 19], ⟨479, true, (126381/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [54, 75, 77, 30, 28, 93, 40], ⟨37, true, (361099/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [54, 73, 1, 78, 12, 30, 27], ⟨78, true, (137059/500000)⟩⟩]
def state38 : List Endpoint := [⟨78, true, (137059/500000)⟩, ⟨37, true, (361099/1000000)⟩, ⟨479, true, (126381/1000000)⟩, ⟨47, false, (103353/200000)⟩, ⟨27, false, (465679/1000000)⟩, ⟨169, false, (473059/1000000)⟩, ⟨67, false, (435751/1000000)⟩, ⟨467, true, (50647/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨78, true, (137059/500000)⟩, ⟨37, true, (361099/1000000)⟩, ⟨479, true, (126381/1000000)⟩, ⟨47, false, (103353/200000)⟩, ⟨27, false, (465679/1000000)⟩, ⟨169, false, (473059/1000000)⟩, ⟨67, false, (435751/1000000)⟩, ⟨467, true, (50647/500000)⟩, ⟨269, false, (622183/1000000)⟩, ⟨36, true, (207203/1000000)⟩, ⟨489, true, (337513/1000000)⟩, ⟨289, true, (20319/50000)⟩, ⟨269, true, (356819/1000000)⟩, ⟨24, true, (2199/6250)⟩, ⟨47, true, (20547/100000)⟩, ⟨146, true, (121569/1000000)⟩, ⟨129, true, (124079/1000000)⟩, ⟨145, true, (32451/100000)⟩, ⟨13, true, (61073/200000)⟩, ⟨15, true, (61073/200000)⟩, ⟨167, true, (13261/125000)⟩, ⟨26, false, (125189/250000)⟩, ⟨489, false, (42690442467/62500000000)⟩, ⟨149, false, (130287/250000)⟩, ⟨145, false, (130287/250000)⟩, ⟨135, false, (218197/250000)⟩, ⟨345, false, (234911/500000)⟩, ⟨249, false, (876287/1000000)⟩, ⟨248, false, (320308310823/500000000000)⟩, ⟨124, false, (109161571747/125000000000)⟩, ⟨49, false, (415986128311/500000000000)⟩, ⟨34, false, (5037108907/6250000000)⟩, ⟨29, false, (445990119/800000000)⟩, ⟨24, false, (8584437767/12500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (265089/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (119713/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265089/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 18, 21, 25, 42, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [5, 36, 38, 20, 17, 45, 44], ⟨457, true, (138513/1000000)⟩⟩, ⟨.polynomial 26, [10, 58, 50], ⟨34, true, (393203/1000000)⟩⟩, ⟨.polynomial 27, [16, 57, 4], ⟨49, true, (424851/1000000)⟩⟩, ⟨.polynomial 29, [3, 58, 37], ⟨89, true, (230059/500000)⟩⟩, ⟨.polynomial 30, [53, 50, 11], ⟨347, true, (143647/500000)⟩⟩, ⟨.polynomial 31, [4, 48, 46], ⟨145, true, (324513/1000000)⟩⟩, ⟨.polynomial 42, [13, 48, 43], ⟨478, true, (143647/500000)⟩⟩, ⟨.polynomial 4, [20, 23, 66, 58, 36], ⟨29, true, (15487/125000)⟩⟩]
def state39 : List Endpoint := [⟨29, true, (15487/125000)⟩, ⟨478, true, (143647/500000)⟩, ⟨145, true, (324513/1000000)⟩, ⟨347, true, (143647/500000)⟩, ⟨89, true, (230059/500000)⟩, ⟨49, true, (424851/1000000)⟩, ⟨34, true, (393203/1000000)⟩, ⟨457, true, (138513/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 5, [65, 59, 5, 60, 41], ⟨469, true, (75757/500000)⟩⟩, ⟨.polynomial 33, [63, 19, 20, 57, 37], ⟨389, true, (13499/125000)⟩⟩, ⟨.polynomial 8, [61, 46, 60, 1, 18], ⟨479, true, (63191/500000)⟩⟩, ⟨.polynomial 10, [47, 64, 61, 26, 23, 54, 34], ⟨267, true, (170821/1000000)⟩⟩, ⟨.polynomial 13, [70, 55, 31, 7, 30, 11, 37], ⟨47, true, (205471/1000000)⟩⟩, ⟨.polynomial 39, [26, 48, 65, 9, 70, 24, 35], ⟨26, true, (82941/500000)⟩⟩, ⟨.polynomial 17, [0, 71, 66], ⟨24, true, (175941/500000)⟩⟩, ⟨.polynomial 37, [42, 65, 4], ⟨247, false, (131381/200000)⟩⟩]
def state40 : List Endpoint := [⟨247, false, (131381/200000)⟩, ⟨24, true, (175941/500000)⟩, ⟨26, true, (82941/500000)⟩, ⟨47, true, (205471/1000000)⟩, ⟨267, true, (170821/1000000)⟩, ⟨479, true, (63191/500000)⟩, ⟨389, true, (13499/125000)⟩, ⟨469, true, (75757/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 19, [4, 66, 52], ⟨269, true, (356821/1000000)⟩⟩, ⟨.polynomial 38, [18, 23], ⟨36, true, (207287/1000000)⟩⟩, ⟨.polynomial 23, [12], ⟨134, false, (675487/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [52, 71, 76, 5, 11, 46], ⟨269, false, (622177/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [4, 27, 8, 72, 24, 23], ⟨67, false, (27233/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [48, 12, 4, 73, 75, 69, 11], ⟨368, true, (94591/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [2, 58, 72, 10, 43, 54], ⟨27, false, (232839/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [3, 59, 73, 11, 8, 80, 53], ⟨47, false, (129189/250000)⟩⟩]
def state41 : List Endpoint := [⟨47, false, (129189/250000)⟩, ⟨27, false, (232839/500000)⟩, ⟨368, true, (94591/1000000)⟩, ⟨67, false, (27233/62500)⟩, ⟨269, false, (622177/1000000)⟩, ⟨134, false, (675487/1000000)⟩, ⟨36, true, (207287/1000000)⟩, ⟨269, true, (356821/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨47, false, (129189/250000)⟩, ⟨27, false, (232839/500000)⟩, ⟨368, true, (94591/1000000)⟩, ⟨67, false, (27233/62500)⟩, ⟨269, false, (622177/1000000)⟩, ⟨134, false, (675487/1000000)⟩, ⟨36, true, (207287/1000000)⟩, ⟨269, true, (356821/1000000)⟩, ⟨47, true, (205471/1000000)⟩, ⟨267, true, (170821/1000000)⟩, ⟨469, true, (75757/500000)⟩, ⟨478, true, (143647/500000)⟩, ⟨145, true, (324513/1000000)⟩, ⟨34, true, (393203/1000000)⟩, ⟨457, true, (138513/1000000)⟩, ⟨467, true, (50647/500000)⟩, ⟨13, true, (61073/200000)⟩, ⟨15, true, (61073/200000)⟩, ⟨145, false, (130287/250000)⟩, ⟨345, false, (234911/500000)⟩, ⟨249, false, (876287/1000000)⟩, ⟨34, false, (5037108907/6250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨135, true, (265089/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265089/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 15, 17, 18, 22, 23, 31, 42, 43, 48, 50, 51, 55, 60, 61, 62, 63, 64, 65, 66, 67, 71, 72, 73, 74, 75, 76, 78, 80, 81, 82, 83, 84] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [4, 22, 33, 9, 34, 10], ⟨479, true, (126383/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [19, 28, 30, 15, 14, 40, 17], ⟨37, true, (180579/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [20, 29, 31, 16, 21, 7], ⟨347, false, (129561/250000)⟩⟩, ⟨.polynomial 26, [9, 41, 35], ⟨34, true, (393287/1000000)⟩⟩, ⟨.polynomial 40, [24, 37, 3], ⟨247, false, (82113/125000)⟩⟩, ⟨.polynomial 2, [34, 4, 29], ⟨149, true, (312383/1000000)⟩⟩, ⟨.polynomial 38, [4, 9], ⟨36, true, (207329/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [2, 22, 16, 42, 8, 7], ⟨67, false, (217861/500000)⟩⟩]
def state42 : List Endpoint := [⟨67, false, (217861/500000)⟩, ⟨36, true, (207329/1000000)⟩, ⟨149, true, (312383/1000000)⟩, ⟨247, false, (82113/125000)⟩, ⟨34, true, (393287/1000000)⟩, ⟨347, false, (129561/250000)⟩, ⟨37, true, (180579/500000)⟩, ⟨479, true, (126383/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [26, 35, 37, 22, 4, 47, 24], ⟨37, true, (361173/1000000)⟩⟩, ⟨.polynomial 26, [2, 47, 41], ⟨34, true, (393329/1000000)⟩⟩, ⟨.polynomial 34, [0, 33, 18, 12, 1, 38, 7], ⟨68, true, (1729/10000)⟩⟩, ⟨.polynomial 36, [49, 0, 39], ⟨48, true, (3589/10000)⟩⟩, ⟨.polynomial 38, [3, 4], ⟨36, true, (10367/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [34, 45, 51, 0, 30, 43, 25], ⟨156, true, (336233/1000000)⟩⟩]
def state43 : List Endpoint := [⟨156, true, (336233/1000000)⟩, ⟨36, true, (10367/50000)⟩, ⟨48, true, (3589/10000)⟩, ⟨68, true, (1729/10000)⟩, ⟨34, true, (393329/1000000)⟩, ⟨37, true, (361173/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-3589/10000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((675487/1000000),[])]
def factor5 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-312383/1000000),[])]
def factor6 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-336233/1000000),[])]
def factor7 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-143647/500000),[])]
def factor8 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-356821/1000000),[])]
def factor12 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-1729/10000),[])]
def factor13 : Polynomial := [(1,[5]),(-1,[3])]
def factor14 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation20
def factor20 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (4,5,1,6) [7] false
end CoordinateRelation21
def factor21 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), ((551/1000),[]), (-1,[7]), (-1,[5, 6]), (1,[3, 6])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (4,5,1,8) [6, 7] false
end CoordinateRelation22
def factor22 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), ((32/125),[]), (-1,[11]), (-1,[5, 10]), (1,[3, 10])]
namespace CoordinateRelation23
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation23
def factor23 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor24 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2]),(-1,[4])]
def factor29 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state43, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (3589/10000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((3589/10000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (675487/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((675487/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (312383/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((312383/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (336233/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((336233/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (143647/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((143647/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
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
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (356821/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((356821/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (1729/10000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((1729/10000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation20.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation20.rel.index facts true).getD [] = (CoordinateRelation20.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.rel.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,1,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation21.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation21.rel.index facts true).getD [] = (CoordinateRelation21.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.rel.terms) hs (by decide +kernel) hr
    unfold factor21
    norm_num [CoordinateRelation21.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,1,8) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation22.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation22.rel.index facts true).getD [] = (CoordinateRelation22.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.rel.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation23.terms (by simpa [CoordinateRelation23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((124441/1000000),(116717/250000)), ((61907/500000),(280117/500000)), ((265207/500000),(174219/200000)), ((241611/500000),(52869/62500)), ((265207/500000),(174219/200000)), ((241611/500000),(875549/1000000)), ((96127/200000),(220/251)), ((35937/125000),(351709/500000)), ((24597/125000),(613783/1000000)), ((288043/500000),(218889/250000)), ((709353/1000000),1), ((31111/250000),(426311/1000000)), ((61907/500000),(250419/500000)), ((12429/15625),1)]

def box0 : Box := [((62073/500000),(467959/1000000)), ((123713/1000000),(282507/500000)), ((265089/500000),(218197/250000)), ((483041/1000000),(849737/1000000)), ((265089/500000),(218197/250000)), ((119713/250000),(875847/1000000)), ((58669/125000),(220/251)), ((140291/500000),(706229/1000000)), ((193627/1000000),(153649/250000)), ((114297/200000),(875859/1000000)), ((70713/100000),1), ((124153/1000000),(432817/1000000)), ((123713/1000000),(501087/1000000)), ((791753/1000000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(483041/1000000)⟩, ⟨1,11,true,(124153/1000000)⟩, ⟨2,12,false,(501087/1000000)⟩, ⟨3,10,true,(70713/100000)⟩, ⟨4,3,false,(849737/1000000)⟩, ⟨5,13,true,(791753/1000000)⟩, ⟨6,7,false,(706229/1000000)⟩, ⟨7,8,false,(153649/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((62073/500000),(467959/1000000)), ((123713/1000000),(282507/500000)), ((265089/500000),(217957/250000)), ((483041/1000000),(849737/1000000)), ((265089/500000),(217957/250000)), ((483041/1000000),(875847/1000000)), ((240267/500000),(220/251)), ((286317/1000000),(706229/1000000)), ((97151/500000),(153649/250000)), ((572663/1000000),(875847/1000000)), ((70713/100000),1), ((124153/1000000),(432817/1000000)), ((123713/1000000),(501087/1000000)), ((791753/1000000),1)]
def cutGroup1 : List Cut := [⟨8,9,false,(875847/1000000)⟩, ⟨9,9,true,(572663/1000000)⟩, ⟨10,8,true,(97151/500000)⟩, ⟨11,6,true,(240267/500000)⟩, ⟨12,7,true,(286317/1000000)⟩, ⟨13,5,true,(483041/1000000)⟩, ⟨14,2,false,(217957/250000)⟩, ⟨15,4,false,(217957/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((62073/500000),(233673/500000)), ((24749/200000),(281109/500000)), ((265089/500000),(217957/250000)), ((483041/1000000),(849737/1000000)), ((106041/200000),(217957/250000)), ((483041/1000000),(109461/125000)), ((240267/500000),(220/251)), ((286317/1000000),(704641/1000000)), ((97151/500000),(153649/250000)), ((572663/1000000),(875847/1000000)), ((70713/100000),1), ((124153/1000000),(26767/62500)), ((24749/200000),(501087/1000000)), ((791753/1000000),1)]
def cutGroup2 : List Cut := [⟨16,5,false,(109461/125000)⟩, ⟨17,12,true,(24749/200000)⟩, ⟨18,1,true,(24749/200000)⟩, ⟨19,1,false,(281109/500000)⟩, ⟨20,0,false,(233673/500000)⟩, ⟨20,4,true,(106041/200000)⟩, ⟨21,7,false,(704641/1000000)⟩, ⟨22,11,false,(26767/62500)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((124317/1000000),(233673/500000)), ((123773/1000000),(281109/500000)), ((106041/200000),(435899/500000)), ((483053/1000000),(849737/1000000)), ((106041/200000),(217957/250000)), ((483041/1000000),(109461/125000)), ((240267/500000),(220/251)), ((286317/1000000),(704641/1000000)), ((97151/500000),(153649/250000)), ((572663/1000000),(875847/1000000)), ((70713/100000),1), ((62161/500000),(26767/62500)), ((123773/1000000),(250507/500000)), ((791753/1000000),1)]
def cutGroup3 : List Cut := [⟨23,2,true,(106041/200000)⟩, ⟨24,0,true,(124317/1000000)⟩, ⟨25,1,true,(123773/1000000)⟩, ⟨0,3,true,(483053/1000000)⟩, ⟨26,12,true,(123773/1000000)⟩, ⟨1,11,true,(62161/500000)⟩, ⟨2,12,false,(250507/500000)⟩, ⟨3,2,false,(435899/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((124317/1000000),(233673/500000)), ((123773/1000000),(281109/500000)), ((106041/200000),(435899/500000)), ((483053/1000000),(846007/1000000)), ((106041/200000),(217957/250000)), ((483041/1000000),(437839/500000)), ((240267/500000),(220/251)), ((286317/1000000),(351741/500000)), ((97151/500000),(61397/100000)), ((576043/1000000),(437839/500000)), ((22137/31250),1), ((62161/500000),(26767/62500)), ((123773/1000000),(250507/500000)), ((31817/40000),1)]
def cutGroup4 : List Cut := [⟨3,10,true,(22137/31250)⟩, ⟨4,3,false,(846007/1000000)⟩, ⟨5,13,true,(31817/40000)⟩, ⟨27,5,false,(437839/500000)⟩, ⟨6,7,false,(351741/500000)⟩, ⟨7,8,false,(61397/100000)⟩, ⟨8,9,false,(437839/500000)⟩, ⟨9,9,true,(576043/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((124327/1000000),(233673/500000)), ((123773/1000000),(281109/500000)), ((106041/200000),(174227/200000)), ((483053/1000000),(846007/1000000)), ((106041/200000),(174227/200000)), ((483053/1000000),(437839/500000)), ((240297/500000),(220/251)), ((286993/1000000),(351741/500000)), ((39291/200000),(61397/100000)), ((576043/1000000),(437839/500000)), ((22137/31250),1), ((62161/500000),(26767/62500)), ((123773/1000000),(250507/500000)), ((31817/40000),1)]
def cutGroup5 : List Cut := [⟨10,8,true,(39291/200000)⟩, ⟨11,6,true,(240297/500000)⟩, ⟨12,7,true,(286993/1000000)⟩, ⟨13,5,true,(483053/1000000)⟩, ⟨28,4,false,(435899/500000)⟩, ⟨29,0,true,(124327/1000000)⟩, ⟨14,2,false,(174227/200000)⟩, ⟨15,4,false,(174227/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((124327/1000000),(233449/500000)), ((24759/200000),(17509/31250)), ((26517/50000),(174227/200000)), ((483053/1000000),(846007/1000000)), ((26517/50000),(174227/200000)), ((483053/1000000),(875563/1000000)), ((240297/500000),(220/251)), ((286993/1000000),(351741/500000)), ((39291/200000),(61397/100000)), ((576043/1000000),(437839/500000)), ((22137/31250),1), ((62161/500000),(85293/200000)), ((24759/200000),(250507/500000)), ((31817/40000),1)]
def cutGroup6 : List Cut := [⟨16,5,false,(875563/1000000)⟩, ⟨17,12,true,(24759/200000)⟩, ⟨18,1,true,(24759/200000)⟩, ⟨19,1,false,(17509/31250)⟩, ⟨20,0,false,(233449/500000)⟩, ⟨20,4,true,(26517/50000)⟩, ⟨22,11,false,(85293/200000)⟩, ⟨23,2,true,(26517/50000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((124441/1000000),(233449/500000)), ((61907/500000),(17509/31250)), ((26517/50000),(435557/500000)), ((241611/500000),(846007/1000000)), ((26517/50000),(174227/200000)), ((483053/1000000),(875563/1000000)), ((240297/500000),(220/251)), ((286993/1000000),(351741/500000)), ((39291/200000),(61397/100000)), ((576043/1000000),(437839/500000)), ((709353/1000000),1), ((31111/250000),(85293/200000)), ((61907/500000),(250419/500000)), ((31817/40000),1)]
def cutGroup7 : List Cut := [⟨24,0,true,(124441/1000000)⟩, ⟨25,1,true,(61907/500000)⟩, ⟨0,3,true,(241611/500000)⟩, ⟨26,12,true,(61907/500000)⟩, ⟨1,11,true,(31111/250000)⟩, ⟨2,12,false,(250419/500000)⟩, ⟨3,2,false,(435557/500000)⟩, ⟨3,10,true,(709353/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((124441/1000000),(233449/500000)), ((61907/500000),(17509/31250)), ((26517/50000),(435557/500000)), ((241611/500000),(52869/62500)), ((26517/50000),(174227/200000)), ((483053/1000000),(875563/1000000)), ((96127/200000),(220/251)), ((286993/1000000),(351709/500000)), ((24597/125000),(613783/1000000)), ((288043/500000),(218889/250000)), ((709353/1000000),1), ((31111/250000),(85293/200000)), ((61907/500000),(250419/500000)), ((12429/15625),1)]
def cutGroup8 : List Cut := [⟨4,3,false,(52869/62500)⟩, ⟨5,13,true,(12429/15625)⟩, ⟨6,7,false,(351709/500000)⟩, ⟨7,8,false,(613783/1000000)⟩, ⟨8,9,false,(218889/250000)⟩, ⟨9,9,true,(288043/500000)⟩, ⟨10,8,true,(24597/125000)⟩, ⟨11,6,true,(96127/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((124441/1000000),(116717/250000)), ((61907/500000),(280117/500000)), ((26517/50000),(174219/200000)), ((241611/500000),(52869/62500)), ((26517/50000),(174219/200000)), ((241611/500000),(875549/1000000)), ((96127/200000),(220/251)), ((35937/125000),(351709/500000)), ((24597/125000),(613783/1000000)), ((288043/500000),(218889/250000)), ((709353/1000000),1), ((31111/250000),(85293/200000)), ((61907/500000),(250419/500000)), ((12429/15625),1)]
def cutGroup9 : List Cut := [⟨12,7,true,(35937/125000)⟩, ⟨13,5,true,(241611/500000)⟩, ⟨28,4,false,(435557/500000)⟩, ⟨14,2,false,(174219/200000)⟩, ⟨15,4,false,(174219/200000)⟩, ⟨16,5,false,(875549/1000000)⟩, ⟨19,1,false,(280117/500000)⟩, ⟨20,0,false,(116717/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨20,4,true,(265207/500000)⟩, ⟨22,11,false,(426311/1000000)⟩, ⟨23,2,true,(265207/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state43, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  exact coordinate_bounds p hbox hs hstate43


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmmpmp.bounds_hold p hc  hEHQ hAFP hAFQ hAEP hAQS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBEP hBFP hBQS
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBEP hBFP hBQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.BoundsRmmpmppmp
