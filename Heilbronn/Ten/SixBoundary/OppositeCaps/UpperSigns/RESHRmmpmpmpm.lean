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

/-! The scalar contradiction of the RE/SH route Rmmpmpmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmpmpmpm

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

def facts : List SFact := [Bracket.fact (8,9,6) false, Bracket.fact (8,9,7) true, Bracket.fact (6,9,3) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (6,2,8) true, Bracket.fact (6,2,5) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,4) true, Bracket.fact (6,0,8) true, Bracket.fact (3,7,5) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : BoundsRmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb16 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,2,8) true) :: (Bracket.fact (6,2,5) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,4) true) :: (Bracket.fact (6,0,8) true) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (2,7,5) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 3, false, false⟩, ⟨3, .hull 5, .central false, .hull 4, false, true⟩, ⟨4, .central false, .hull 3, .hull 4, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨5, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .hull 6, .central false, .hull 4, false, true⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩]) ht8 (by rfl)
  let tb18 := (Bracket.fact (6,9,3) true) :: (Bracket.fact (6,9,2) true) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 5, .central false, .hull 3, false, true⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩]) ht16 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 3) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 4 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 3 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 8 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,9,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (8,9,7) true
    change 0 < sarea (W 8) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (8,9,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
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
  exact ht20

def seeds : List Endpoint := [⟨158, false, (52600782937/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (77908353192783/251000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (75752365192783/251000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10400217063/63001000000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,4,5) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((470329/1000000))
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
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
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
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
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
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (460123/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-460123/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (10400217063/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-10400217063/63001000000))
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
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(1,[345, 136]), (-1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,1,7,8⟩
def clause : Clause := [[(-1,[124, 478]), (1,[247, 148]), (-1,[248, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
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
def rel : Relation := Relation.six 3 4 0 6 8 9
def clause : Clause := [[(1,[68, 349]), (-1,[689, 34]), (-1,[89, 346]), (-1,[69, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 1 0 6 7 9
def clause : Clause := [[(1,[67, 149]), (-1,[679, 14]), (-1,[79, 146]), (-1,[69, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 1 3 6 8 9
def clause : Clause := [[(-1,[368, 149]), (-1,[689, 134]), (-1,[389, 146]), (1,[369, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 5 1 4 7 8 9
def clause : Clause := [[(-1,[478, 159]), (-1,[789, 145]), (-1,[489, 157]), (1,[479, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (4,8,9) 6
def clause : Clause := [[(1,[489]), (-1,[468]), (-1,[689]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (-1,[356, 138]), (1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 0 7 3 5 1 6
def clause : Clause := [[(1,[135, 67]), (-1,[156, 37]), (-1,[136, 57]), (-1,[356, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 2 6 3 4 1 7
def clause : Clause := [[(1,[134, 267]), (-1,[147, 236]), (-1,[137, 246]), (-1,[347, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 4 6 2 3 5 1
def clause : Clause := [[(1,[235, 146]), (-1,[135, 246]), (-1,[125, 346]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨4,3,5,1,6⟩
def clause : Clause := [[(-1,[345, 146]), (1,[134, 456]), (-1,[346, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨1,0,2,6,9⟩
def clause : Clause := [[(-1,[12, 169]), (1,[16, 129]), (-1,[19, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 1 7 0 3 4 5
def clause : Clause := [[(-1,[34, 157]), (-1,[345, 17]), (1,[45, 137]), (-1,[35, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 6 9 0 2 5 7
def clause : Clause := [[(-1,[25, 679]), (1,[257, 69]), (-1,[57, 269]), (-1,[27, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 2 7 3 5 1 6
def clause : Clause := [[(1,[135, 267]), (-1,[156, 237]), (-1,[136, 257]), (-1,[356, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.supportPent (2,3,8,6,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(-1,[37, 157]), (-1,[57, 137]), (1,[17, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (1,[135, 247]), (-1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(-1,[34, 678]), (1,[347, 68]), (-1,[47, 368]), (-1,[37, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 6 8 2 3 4 7
def clause : Clause := [[(-1,[234, 678]), (1,[347, 268]), (-1,[247, 368]), (-1,[237, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 6 8 3 4 1 7
def clause : Clause := [[(-1,[134, 678]), (-1,[147, 368]), (-1,[137, 468]), (1,[347, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 7 9 4 5 1 6
def clause : Clause := [[(-1,[145, 679]), (1,[156, 479]), (-1,[146, 579]), (-1,[456, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    signed_clause hs C22.terms (by simpa [C22.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C23.terms (by simpa [C23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C24.terms (by
      have h := p.upper_area.1
      norm_num [C24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C25.terms (by
      have h := p.upper_area.2
      norm_num [C25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,6,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 54, 45], ⟨236, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [73, 48, 68, 58, 23], ⟨235, true, (210237/1000000)⟩⟩, ⟨.polynomial 2, [70, 44, 69, 47, 10], ⟨36, true, (16441/100000)⟩⟩, ⟨.polynomial 3, [60, 45, 1, 48, 11], ⟨236, true, (48369/500000)⟩⟩, ⟨.polynomial 4, [50, 46, 49, 47, 12], ⟨136, true, (39143/200000)⟩⟩, ⟨.polynomial 5, [60, 50, 59, 51, 19], ⟨146, true, (129673/1000000)⟩⟩, ⟨.polynomial 6, [61, 38, 59, 42, 8], ⟨247, true, (40989/200000)⟩⟩, ⟨.polynomial 7, [74, 46, 72, 54, 13], ⟨45, true, (257411/1000000)⟩⟩]
def state0 : List Endpoint := [⟨45, true, (257411/1000000)⟩, ⟨247, true, (40989/200000)⟩, ⟨146, true, (129673/1000000)⟩, ⟨136, true, (39143/200000)⟩, ⟨236, true, (48369/500000)⟩, ⟨36, true, (16441/100000)⟩, ⟨235, true, (210237/1000000)⟩, ⟨236, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [75, 45, 71, 55, 27], ⟨359, true, (184203/1000000)⟩⟩, ⟨.polynomial 9, [78, 48, 74, 64, 19], ⟨14, true, (91931/500000)⟩⟩, ⟨.polynomial 10, [65, 40, 62, 46, 14], ⟨127, true, (13273/100000)⟩⟩, ⟨.polynomial 11, [57, 41, 54, 47, 15], ⟨137, true, (170503/1000000)⟩⟩, ⟨.polynomial 12, [36, 80, 70, 57, 72, 56, 19], ⟨68, true, (96767/1000000)⟩⟩, ⟨.polynomial 13, [38, 3, 72, 7, 73, 49, 14], ⟨67, true, (10207/100000)⟩⟩, ⟨.polynomial 14, [55, 49, 38, 60, 54, 8, 16], ⟨369, true, (107303/1000000)⟩⟩, ⟨.polynomial 15, [87, 53, 82, 69, 85, 60, 28], ⟨46, true, (49177/500000)⟩⟩]
def state1 : List Endpoint := [⟨46, true, (49177/500000)⟩, ⟨369, true, (107303/1000000)⟩, ⟨67, true, (10207/100000)⟩, ⟨68, true, (96767/1000000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨127, true, (13273/100000)⟩, ⟨14, true, (91931/500000)⟩, ⟨359, true, (184203/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [48, 45, 39, 55, 47, 46, 16], ⟨479, true, (93231/1000000)⟩⟩, ⟨.polynomial 17, [14, 1, 62], ⟨34, true, (88941/250000)⟩⟩, ⟨.polynomial 18, [14, 72, 63], ⟨234, true, (141369/500000)⟩⟩, ⟨.polynomial 19, [12, 67, 2], ⟨249, true, (48897/125000)⟩⟩, ⟨.polynomial 20, [71, 9, 50], ⟨125, true, (31873/100000)⟩⟩, ⟨.polynomial 21, [66, 6, 54], ⟨349, true, (293303/1000000)⟩⟩, ⟨.polynomial 22, [3], ⟨123, true, (141369/500000)⟩⟩, ⟨.polynomial 23, [88], ⟨13, true, (279/1000)⟩⟩]
def state2 : List Endpoint := [⟨13, true, (279/1000)⟩, ⟨123, true, (141369/500000)⟩, ⟨349, true, (293303/1000000)⟩, ⟨125, true, (31873/100000)⟩, ⟨249, true, (48897/125000)⟩, ⟨234, true, (141369/500000)⟩, ⟨34, true, (88941/250000)⟩, ⟨479, true, (93231/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [63], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 25, [72], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,9, false⟩, [48, 71, 10, 23, 46, 42], ⟨69, false, (74251/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [44, 61, 14, 11, 99, 8, 83], ⟨236, true, (117383/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [43, 58, 90, 92, 10, 75, 74], ⟨347, true, (315339/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [44, 59, 91, 93, 13, 67, 23], ⟨467, true, (49461/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [3, 55, 89, 16, 22, 68, 67], ⟨457, true, (14199/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [45, 76, 85, 3, 8, 6], ⟨136, false, (95593/200000)⟩⟩]
def state3 : List Endpoint := [⟨136, false, (95593/200000)⟩, ⟨457, true, (14199/125000)⟩, ⟨467, true, (49461/500000)⟩, ⟨347, true, (315339/1000000)⟩, ⟨236, true, (117383/1000000)⟩, ⟨69, false, (74251/100000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (721/1000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [46, 77, 86, 4, 12, 10], ⟨469, true, (1929/20000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [47, 78, 87, 5, 12, 76, 72], ⟨156, true, (3999/12500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [48, 79, 88, 6, 84, 25, 71], ⟨569, true, (132061/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [49, 80, 89, 7, 24, 23, 71], ⟨167, true, (109519/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [45, 64, 84, 87, 105, 101, 97], ⟨17, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [45, 75, 79, 82, 14, 92, 16], ⟨126, true, (324929/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,9, false⟩, [13, 32, 33, 83, 58, 54, 99], ⟨69, false, (358293/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [14, 33, 34, 84, 44, 40], ⟨169, false, (70031/125000)⟩⟩]
def state4 : List Endpoint := [⟨169, false, (70031/125000)⟩, ⟨69, false, (358293/500000)⟩, ⟨126, true, (324929/1000000)⟩, ⟨17, true, (28993/250000)⟩, ⟨167, true, (109519/1000000)⟩, ⟨569, true, (132061/1000000)⟩, ⟨156, true, (3999/12500)⟩, ⟨469, true, (1929/20000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨169, false, (70031/125000)⟩, ⟨69, false, (358293/500000)⟩, ⟨126, true, (324929/1000000)⟩, ⟨17, true, (28993/250000)⟩, ⟨167, true, (109519/1000000)⟩, ⟨569, true, (132061/1000000)⟩, ⟨156, true, (3999/12500)⟩, ⟨469, true, (1929/20000)⟩, ⟨136, false, (95593/200000)⟩, ⟨457, true, (14199/125000)⟩, ⟨467, true, (49461/500000)⟩, ⟨347, true, (315339/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (141369/500000)⟩, ⟨125, true, (31873/100000)⟩, ⟨234, true, (141369/500000)⟩, ⟨34, true, (88941/250000)⟩, ⟨46, true, (49177/500000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨136, true, (39143/200000)⟩, ⟨235, true, (210237/1000000)⟩, ⟨236, false, (47399/100000)⟩, ⟨158, false, (52600782937/63001000000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10400217063/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 19, 21, 22, 24, 28, 35, 38, 39, 40, 41, 42, 43, 44, 45, 48, 49, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 74, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 94, 95, 96, 99, 101, 103, 104, 106, 107, 109, 110, 111, 112] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [28, 49, 51, 9, 76, 75, 74], ⟨27, true, (7457/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [29, 50, 52, 10, 19, 74, 15], ⟨37, true, (83851/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [30, 51, 53, 11, 19, 24, 17], ⟨237, true, (11899/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [31, 52, 54, 12, 69, 19], ⟨127, true, (67083/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [32, 53, 55, 13, 31, 30], ⟨478, false, (560913/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [0, 50, 55, 15, 23, 3, 77], ⟨36, true, (176757/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [1, 51, 56, 16, 23, 3, 73], ⟨236, true, (9281/62500)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [7, 51, 53, 11, 61, 60, 59], ⟨457, true, (991/8000)⟩⟩]
def state5 : List Endpoint := [⟨457, true, (991/8000)⟩, ⟨236, true, (9281/62500)⟩, ⟨36, true, (176757/1000000)⟩, ⟨478, false, (560913/1000000)⟩, ⟨127, true, (67083/500000)⟩, ⟨237, true, (11899/50000)⟩, ⟨37, true, (83851/250000)⟩, ⟨27, true, (7457/62500)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 26, [2, 27, 67], ⟨34, true, (368111/1000000)⟩⟩, ⟨.polynomial 27, [80, 12, 58], ⟨15, true, (75493/250000)⟩⟩, ⟨.polynomial 0, [3, 75, 69], ⟨234, true, (10453/31250)⟩⟩, ⟨.polynomial 28, [75, 7, 60], ⟨125, true, (160083/500000)⟩⟩, ⟨.polynomial 29, [4, 63, 61], ⟨145, true, (2479/8000)⟩⟩, ⟨.polynomial 30, [23, 63, 58], ⟨478, true, (142461/500000)⟩⟩, ⟨.polynomial 31, [64, 21, 57], ⟨489, true, (5649/20000)⟩⟩, ⟨.polynomial 2, [6, 71, 88, 74, 45], ⟨36, true, (177521/1000000)⟩⟩]
def state6 : List Endpoint := [⟨36, true, (177521/1000000)⟩, ⟨489, true, (5649/20000)⟩, ⟨478, true, (142461/500000)⟩, ⟨145, true, (2479/8000)⟩, ⟨125, true, (160083/500000)⟩, ⟨234, true, (10453/31250)⟩, ⟨15, true, (75493/250000)⟩, ⟨34, true, (368111/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 32, [5, 73, 31, 77, 29], ⟨235, true, (355141/1000000)⟩⟩, ⟨.polynomial 33, [32, 75, 84, 77, 52], ⟨138, true, (104677/1000000)⟩⟩, ⟨.polynomial 34, [75, 73, 74, 0, 26], ⟨358, true, (30857/250000)⟩⟩, ⟨.polynomial 7, [92, 6, 9, 80, 31], ⟨45, true, (21531/62500)⟩⟩, ⟨.polynomial 35, [34, 7, 10, 80, 32], ⟨14, true, (15631/50000)⟩⟩, ⟨.polynomial 10, [87, 70, 9, 72, 49], ⟨127, true, (134413/1000000)⟩⟩, ⟨.polynomial 36, [28, 20, 43, 93, 78, 25, 34], ⟨67, true, (47257/250000)⟩⟩, ⟨.polynomial 37, [74, 16, 43, 88, 34, 25, 36], ⟨267, true, (91629/500000)⟩⟩]
def state7 : List Endpoint := [⟨267, true, (91629/500000)⟩, ⟨67, true, (47257/250000)⟩, ⟨127, true, (134413/1000000)⟩, ⟨14, true, (15631/50000)⟩, ⟨45, true, (21531/62500)⟩, ⟨358, true, (30857/250000)⟩, ⟨138, true, (104677/1000000)⟩, ⟨235, true, (355141/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 38, [81, 89, 12, 83, 39, 77, 58], ⟨146, true, (69941/500000)⟩⟩, ⟨.polynomial 16, [11, 73, 67, 12, 10, 74, 49], ⟨479, true, (48857/500000)⟩⟩, ⟨.polynomial 17, [10, 45, 85], ⟨34, true, (2951/8000)⟩⟩, ⟨.polynomial 20, [91, 5, 76], ⟨125, true, (320413/1000000)⟩⟩, ⟨.polynomial 39, [4, 90, 72], ⟨269, true, (184629/500000)⟩⟩, ⟨.polynomial 22, [18], ⟨123, true, (10453/31250)⟩⟩, ⟨.polynomial 23, [20], ⟨13, true, (75493/250000)⟩⟩, ⟨.polynomial 24, [18], ⟨134, false, (5521/8000)⟩⟩]
def state8 : List Endpoint := [⟨134, false, (5521/8000)⟩, ⟨13, true, (75493/250000)⟩, ⟨123, true, (10453/31250)⟩, ⟨269, true, (184629/500000)⟩, ⟨125, true, (320413/1000000)⟩, ⟨34, true, (2951/8000)⟩, ⟨479, true, (48857/500000)⟩, ⟨146, true, (69941/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨134, false, (5521/8000)⟩, ⟨13, true, (75493/250000)⟩, ⟨123, true, (10453/31250)⟩, ⟨269, true, (184629/500000)⟩, ⟨125, true, (320413/1000000)⟩, ⟨34, true, (2951/8000)⟩, ⟨479, true, (48857/500000)⟩, ⟨146, true, (69941/500000)⟩, ⟨67, true, (47257/250000)⟩, ⟨127, true, (134413/1000000)⟩, ⟨14, true, (15631/50000)⟩, ⟨45, true, (21531/62500)⟩, ⟨358, true, (30857/250000)⟩, ⟨235, true, (355141/1000000)⟩, ⟨145, true, (2479/8000)⟩, ⟨234, true, (10453/31250)⟩, ⟨15, true, (75493/250000)⟩, ⟨236, true, (9281/62500)⟩, ⟨478, false, (560913/1000000)⟩, ⟨27, true, (7457/62500)⟩, ⟨69, false, (358293/500000)⟩, ⟨17, true, (28993/250000)⟩, ⟨569, true, (132061/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨46, true, (49177/500000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨136, true, (39143/200000)⟩, ⟨236, false, (47399/100000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 19, 21, 22, 25, 27, 31, 33, 35, 37, 44, 51, 52, 53, 55, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [37, 48, 21, 69, 5, 59, 58], ⟨347, true, (158593/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [38, 49, 22, 70, 25, 53, 8], ⟨467, true, (2509/25000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [22, 45, 68, 10, 13, 54, 53], ⟨457, true, (125639/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [39, 60, 66, 20, 5, 3], ⟨136, false, (224249/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [40, 61, 67, 21, 13, 29, 54], ⟨167, true, (27439/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [37, 51, 65, 67, 77, 21, 72], ⟨17, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [37, 58, 60, 63, 7, 16, 22], ⟨16, true, (304077/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [38, 59, 61, 64, 9, 71, 11], ⟨126, true, (350823/1000000)⟩⟩]
def state9 : List Endpoint := [⟨126, true, (350823/1000000)⟩, ⟨16, true, (304077/1000000)⟩, ⟨17, true, (118809/1000000)⟩, ⟨167, true, (27439/250000)⟩, ⟨136, false, (224249/500000)⟩, ⟨457, true, (125639/1000000)⟩, ⟨467, true, (2509/25000)⟩, ⟨347, true, (158593/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,1, false⟩, [8, 15, 34, 65, 50, 47], ⟨16, false, (632667/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,9, false⟩, [9, 16, 35, 66, 50, 47, 76], ⟨69, false, (71119/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,9, false⟩, [10, 17, 36, 67, 44, 43, 71], ⟨269, false, (360407/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, false⟩, [11, 18, 37, 68, 70, 25], ⟨456, true, (24577/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [12, 19, 38, 69, 42, 40], ⟨169, false, (554443/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [42, 61, 63, 10, 18, 84, 14], ⟨37, true, (4409/12500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [43, 62, 64, 11, 29, 27, 16], ⟨237, true, (84513/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [44, 63, 65, 12, 79, 19], ⟨127, true, (16807/125000)⟩⟩]
def state10 : List Endpoint := [⟨127, true, (16807/125000)⟩, ⟨237, true, (84513/250000)⟩, ⟨37, true, (4409/12500)⟩, ⟨169, false, (554443/1000000)⟩, ⟨456, true, (24577/250000)⟩, ⟨269, false, (360407/500000)⟩, ⟨69, false, (71119/100000)⟩, ⟨16, false, (632667/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,6, false⟩, [44, 61, 22, 66, 79, 8, 19], ⟨267, true, (46813/250000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [35, 61, 66, 15, 22, 3, 87], ⟨36, true, (90901/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [36, 62, 67, 16, 33, 3, 83], ⟨236, true, (17367/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [6, 62, 64, 14, 33, 7, 70], ⟨457, true, (32567/250000)⟩⟩, ⟨.polynomial 26, [2, 44, 77], ⟨34, true, (93289/250000)⟩⟩, ⟨.polynomial 27, [90, 15, 69], ⟨15, true, (304809/1000000)⟩⟩, ⟨.polynomial 0, [3, 85, 79], ⟨234, true, (35967/100000)⟩⟩, ⟨.polynomial 28, [85, 7, 71], ⟨125, true, (40057/125000)⟩⟩]
def state11 : List Endpoint := [⟨125, true, (40057/125000)⟩, ⟨234, true, (35967/100000)⟩, ⟨15, true, (304809/1000000)⟩, ⟨34, true, (93289/250000)⟩, ⟨457, true, (32567/250000)⟩, ⟨236, true, (17367/100000)⟩, ⟨36, true, (90901/500000)⟩, ⟨267, true, (46813/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 40, [7, 84, 67], ⟨269, true, (93313/250000)⟩⟩, ⟨.polynomial 41, [82, 79, 13], ⟨345, true, (71077/250000)⟩⟩, ⟨.polynomial 29, [6, 76, 74], ⟨145, true, (79067/250000)⟩⟩, ⟨.polynomial 42, [22, 72, 70], ⟨169, true, (73939/250000)⟩⟩, ⟨.polynomial 32, [5, 83, 30, 2, 28], ⟨235, true, (413847/1000000)⟩⟩, ⟨.polynomial 43, [31, 41, 94, 84, 64], ⟨138, true, (15031/125000)⟩⟩, ⟨.polynomial 34, [85, 83, 84, 0, 26], ⟨358, true, (67383/500000)⟩⟩, ⟨.polynomial 44, [5, 38, 88, 4, 31], ⟨456, true, (50123/500000)⟩⟩]
def state12 : List Endpoint := [⟨456, true, (50123/500000)⟩, ⟨358, true, (67383/500000)⟩, ⟨138, true, (15031/125000)⟩, ⟨235, true, (413847/1000000)⟩, ⟨169, true, (73939/250000)⟩, ⟨145, true, (79067/250000)⟩, ⟨345, true, (71077/250000)⟩, ⟨269, true, (93313/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨456, true, (50123/500000)⟩, ⟨358, true, (67383/500000)⟩, ⟨235, true, (413847/1000000)⟩, ⟨169, true, (73939/250000)⟩, ⟨145, true, (79067/250000)⟩, ⟨345, true, (71077/250000)⟩, ⟨269, true, (93313/250000)⟩, ⟨125, true, (40057/125000)⟩, ⟨234, true, (35967/100000)⟩, ⟨15, true, (304809/1000000)⟩, ⟨34, true, (93289/250000)⟩, ⟨457, true, (32567/250000)⟩, ⟨236, true, (17367/100000)⟩, ⟨36, true, (90901/500000)⟩, ⟨269, false, (360407/500000)⟩, ⟨69, false, (71119/100000)⟩, ⟨16, false, (632667/1000000)⟩, ⟨126, true, (350823/1000000)⟩, ⟨16, true, (304077/1000000)⟩, ⟨17, true, (118809/1000000)⟩, ⟨347, true, (158593/500000)⟩, ⟨134, false, (5521/8000)⟩, ⟨13, true, (75493/250000)⟩, ⟨123, true, (10453/31250)⟩, ⟨478, false, (560913/1000000)⟩, ⟨27, true, (7457/62500)⟩, ⟨569, true, (132061/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨137, true, (170503/1000000)⟩, ⟨136, true, (39143/200000)⟩, ⟨236, false, (47399/100000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 21, 22, 23, 24, 25, 26, 31, 32, 33, 34, 50, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 92, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 8, [69, 53, 66, 5, 42], ⟨359, true, (186349/1000000)⟩⟩, ⟨.polynomial 45, [71, 4, 66, 18, 17], ⟨129, true, (19009/200000)⟩⟩, ⟨.polynomial 35, [24, 6, 11, 61, 29], ⟨14, true, (326981/1000000)⟩⟩, ⟨.polynomial 10, [65, 53, 10, 55, 35], ⟨127, true, (134463/1000000)⟩⟩, ⟨.polynomial 37, [56, 16, 32, 65, 24, 21, 25], ⟨267, true, (10381/50000)⟩⟩, ⟨.polynomial 15, [77, 5, 74, 66, 76, 63, 42], ⟨46, true, (99249/1000000)⟩⟩, ⟨.polynomial 38, [62, 67, 13, 64, 29, 6, 43], ⟨146, true, (149529/1000000)⟩⟩, ⟨.polynomial 46, [17, 57, 12, 26, 76, 59, 49], ⟨137, true, (170639/1000000)⟩⟩]
def state13 : List Endpoint := [⟨137, true, (170639/1000000)⟩, ⟨146, true, (149529/1000000)⟩, ⟨46, true, (99249/1000000)⟩, ⟨267, true, (10381/50000)⟩, ⟨127, true, (134463/1000000)⟩, ⟨14, true, (326981/1000000)⟩, ⟨129, true, (19009/200000)⟩, ⟨359, true, (186349/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 47, [79, 53, 75, 14, 33, 34, 23], ⟨257, true, (46837/500000)⟩⟩, ⟨.polynomial 17, [22, 3, 67], ⟨34, true, (374051/1000000)⟩⟩, ⟨.polynomial 20, [1, 6, 60], ⟨125, true, (321137/1000000)⟩⟩, ⟨.polynomial 48, [2, 71, 59], ⟨259, true, (139837/500000)⟩⟩, ⟨.polynomial 39, [7, 72, 57], ⟨269, true, (19681/50000)⟩⟩, ⟨.polynomial 49, [71, 68, 13], ⟨345, true, (143123/500000)⟩⟩, ⟨.polynomial 22, [22], ⟨123, true, (35967/100000)⟩⟩, ⟨.polynomial 23, [24], ⟨13, true, (304809/1000000)⟩⟩]
def state14 : List Endpoint := [⟨13, true, (304809/1000000)⟩, ⟨123, true, (35967/100000)⟩, ⟨345, true, (143123/500000)⟩, ⟨269, true, (19681/50000)⟩, ⟨259, true, (139837/500000)⟩, ⟨125, true, (321137/1000000)⟩, ⟨34, true, (374051/1000000)⟩, ⟨257, true, (46837/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 24, [20], ⟨134, false, (170933/250000)⟩⟩, ⟨.polynomial 25, [3], ⟨135, false, (356877/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [57, 68, 37, 85, 12, 18, 11], ⟨467, true, (106513/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [57, 77, 80, 31, 4, 2], ⟨136, false, (11009/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [58, 78, 81, 32, 9, 76, 24], ⟨156, true, (21689/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [59, 79, 82, 33, 9, 20, 74], ⟨569, true, (66229/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [60, 80, 83, 34, 18, 14, 74], ⟨167, true, (54891/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [37, 68, 83, 18, 93, 41, 88], ⟨17, true, (120233/1000000)⟩⟩]
def state15 : List Endpoint := [⟨17, true, (120233/1000000)⟩, ⟨167, true, (54891/500000)⟩, ⟨569, true, (66229/500000)⟩, ⟨156, true, (21689/62500)⟩, ⟨136, false, (11009/25000)⟩, ⟨467, true, (106513/1000000)⟩, ⟨135, false, (356877/500000)⟩, ⟨134, false, (170933/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [58, 24, 79, 82, 8, 21, 33], ⟨16, true, (309193/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [59, 25, 80, 83, 10, 87, 14], ⟨126, true, (11151/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,1, false⟩, [9, 19, 55, 84, 70, 67], ⟨16, false, (63023/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,9, false⟩, [10, 20, 56, 85, 70, 67, 92], ⟨69, false, (177503/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,9, false⟩, [11, 21, 57, 86, 64, 63, 26], ⟨269, false, (717337/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, false⟩, [12, 22, 58, 87, 15, 33], ⟨456, true, (52809/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [13, 23, 59, 88, 63, 61], ⟨169, false, (69147/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [63, 81, 83, 42, 21, 100, 15], ⟨37, true, (355471/1000000)⟩⟩]
def state16 : List Endpoint := [⟨37, true, (355471/1000000)⟩, ⟨169, false, (69147/125000)⟩, ⟨456, true, (52809/500000)⟩, ⟨269, false, (717337/1000000)⟩, ⟨69, false, (177503/250000)⟩, ⟨16, false, (63023/100000)⟩, ⟨126, true, (11151/31250)⟩, ⟨16, true, (309193/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [64, 82, 84, 43, 40, 34, 17], ⟨237, true, (184501/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [65, 83, 85, 44, 95, 22], ⟨127, true, (6729/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [66, 84, 86, 45, 68, 17], ⟨347, false, (529191/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [59, 81, 86, 16, 25, 3, 103], ⟨36, true, (45779/250000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [60, 82, 87, 17, 44, 3, 99], ⟨236, true, (7319/40000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [6, 82, 84, 14, 41, 7, 90], ⟨457, true, (132657/1000000)⟩⟩, ⟨.polynomial 26, [2, 32, 96], ⟨34, true, (75073/200000)⟩⟩, ⟨.polynomial 27, [106, 15, 89], ⟨15, true, (306233/1000000)⟩⟩]
def state17 : List Endpoint := [⟨15, true, (306233/1000000)⟩, ⟨34, true, (75073/200000)⟩, ⟨457, true, (132657/1000000)⟩, ⟨236, true, (7319/40000)⟩, ⟨36, true, (45779/250000)⟩, ⟨347, false, (529191/1000000)⟩, ⟨127, true, (6729/50000)⟩, ⟨237, true, (184501/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨15, true, (306233/1000000)⟩, ⟨34, true, (75073/200000)⟩, ⟨457, true, (132657/1000000)⟩, ⟨236, true, (7319/40000)⟩, ⟨36, true, (45779/250000)⟩, ⟨347, false, (529191/1000000)⟩, ⟨127, true, (6729/50000)⟩, ⟨237, true, (184501/500000)⟩, ⟨456, true, (52809/500000)⟩, ⟨269, false, (717337/1000000)⟩, ⟨69, false, (177503/250000)⟩, ⟨16, false, (63023/100000)⟩, ⟨126, true, (11151/31250)⟩, ⟨16, true, (309193/1000000)⟩, ⟨17, true, (120233/1000000)⟩, ⟨167, true, (54891/500000)⟩, ⟨569, true, (66229/500000)⟩, ⟨156, true, (21689/62500)⟩, ⟨136, false, (11009/25000)⟩, ⟨135, false, (356877/500000)⟩, ⟨134, false, (170933/250000)⟩, ⟨13, true, (304809/1000000)⟩, ⟨123, true, (35967/100000)⟩, ⟨269, true, (19681/50000)⟩, ⟨257, true, (46837/500000)⟩, ⟨146, true, (149529/1000000)⟩, ⟨358, true, (67383/500000)⟩, ⟨478, false, (560913/1000000)⟩, ⟨27, true, (7457/62500)⟩, ⟨136, true, (39143/200000)⟩, ⟨236, false, (47399/100000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 31, 33, 41, 64, 65, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 0, [3, 61, 58], ⟨234, true, (14759/40000)⟩⟩, ⟨.polynomial 28, [25, 7, 51], ⟨125, true, (160627/500000)⟩⟩, ⟨.polynomial 41, [60, 57, 10], ⟨345, true, (145809/500000)⟩⟩, ⟨.polynomial 29, [5, 55, 53], ⟨145, true, (318657/1000000)⟩⟩, ⟨.polynomial 42, [19, 51, 49], ⟨169, true, (147891/500000)⟩⟩, ⟨.polynomial 32, [4, 61, 27, 2, 25], ⟨235, true, (219619/500000)⟩⟩, ⟨.polynomial 43, [28, 32, 69, 62, 43], ⟨138, true, (12979/100000)⟩⟩, ⟨.polynomial 34, [63, 61, 62, 0, 25], ⟨358, true, (17409/125000)⟩⟩]
def state18 : List Endpoint := [⟨358, true, (17409/125000)⟩, ⟨138, true, (12979/100000)⟩, ⟨235, true, (219619/500000)⟩, ⟨169, true, (147891/500000)⟩, ⟨145, true, (318657/1000000)⟩, ⟨345, true, (145809/500000)⟩, ⟨125, true, (160627/500000)⟩, ⟨234, true, (14759/40000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 44, [5, 33, 66, 4, 28], ⟨456, true, (53559/500000)⟩⟩, ⟨.polynomial 8, [78, 62, 75, 6, 51], ⟨359, true, (37861/200000)⟩⟩, ⟨.polynomial 45, [80, 5, 75, 22, 21], ⟨129, true, (96303/1000000)⟩⟩, ⟨.polynomial 35, [32, 7, 11, 70, 30], ⟨14, true, (41687/125000)⟩⟩, ⟨.polynomial 10, [74, 62, 10, 64, 44], ⟨127, true, (134601/1000000)⟩⟩, ⟨.polynomial 50, [30, 20, 42, 37, 68, 0, 32], ⟨267, true, (222631/1000000)⟩⟩, ⟨.polynomial 15, [86, 5, 83, 75, 85, 72, 51], ⟨46, true, (50049/500000)⟩⟩, ⟨.polynomial 38, [71, 76, 13, 73, 37, 6, 52], ⟨146, true, (156261/1000000)⟩⟩]
def state19 : List Endpoint := [⟨146, true, (156261/1000000)⟩, ⟨46, true, (50049/500000)⟩, ⟨267, true, (222631/1000000)⟩, ⟨127, true, (134601/1000000)⟩, ⟨14, true, (41687/125000)⟩, ⟨129, true, (96303/1000000)⟩, ⟨359, true, (37861/200000)⟩, ⟨456, true, (53559/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 46, [17, 66, 13, 30, 85, 68, 58], ⟨137, true, (172797/1000000)⟩⟩, ⟨.polynomial 47, [88, 62, 84, 40, 45, 33, 27], ⟨257, true, (24141/250000)⟩⟩, ⟨.polynomial 17, [22, 3, 76], ⟨34, true, (188107/500000)⟩⟩, ⟨.polynomial 20, [1, 6, 69], ⟨125, true, (64833/200000)⟩⟩, ⟨.polynomial 48, [2, 80, 68], ⟨259, true, (70641/250000)⟩⟩, ⟨.polynomial 39, [7, 81, 66], ⟨269, true, (408631/1000000)⟩⟩, ⟨.polynomial 49, [80, 77, 13], ⟨345, true, (146559/500000)⟩⟩, ⟨.polynomial 22, [22], ⟨123, true, (14759/40000)⟩⟩]
def state20 : List Endpoint := [⟨123, true, (14759/40000)⟩, ⟨345, true, (146559/500000)⟩, ⟨269, true, (408631/1000000)⟩, ⟨259, true, (70641/250000)⟩, ⟨125, true, (64833/200000)⟩, ⟨34, true, (188107/500000)⟩, ⟨257, true, (24141/250000)⟩, ⟨137, true, (172797/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 23, [24], ⟨13, true, (306233/1000000)⟩⟩, ⟨.polynomial 24, [21], ⟨134, false, (681343/1000000)⟩⟩, ⟨.polynomial 25, [3], ⟨135, false, (353441/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [66, 77, 41, 94, 31, 82, 56], ⟨367, true, (30043/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [67, 78, 42, 95, 13, 19, 12], ⟨467, true, (10929/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [67, 87, 90, 32, 9, 85, 25], ⟨156, true, (349167/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [68, 88, 91, 33, 9, 20, 83], ⟨569, true, (66641/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [69, 89, 92, 34, 18, 14, 83], ⟨167, true, (55053/500000)⟩⟩]
def state21 : List Endpoint := [⟨167, true, (55053/500000)⟩, ⟨569, true, (66641/500000)⟩, ⟨156, true, (349167/1000000)⟩, ⟨467, true, (10929/100000)⟩, ⟨367, true, (30043/250000)⟩, ⟨135, false, (353441/500000)⟩, ⟨134, false, (681343/1000000)⟩, ⟨13, true, (306233/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [41, 77, 92, 18, 102, 45, 97], ⟨17, true, (30257/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,3, true⟩, [42, 78, 93, 19, 63, 69], ⟨237, false, (123839/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,4, true⟩, [43, 79, 94, 20, 95, 69], ⟨247, false, (637169/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [69, 26, 90, 93, 10, 23, 35], ⟨16, true, (311623/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [70, 27, 91, 94, 12, 98, 16], ⟨126, true, (180627/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,1, false⟩, [11, 21, 66, 95, 81, 78], ⟨16, false, (628881/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,9, false⟩, [12, 22, 67, 96, 81, 78, 103], ⟨69, false, (354783/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,9, false⟩, [13, 23, 68, 97, 75, 74, 28], ⟨269, false, (715387/1000000)⟩⟩]
def state22 : List Endpoint := [⟨269, false, (715387/1000000)⟩, ⟨69, false, (354783/500000)⟩, ⟨16, false, (628881/1000000)⟩, ⟨126, true, (180627/500000)⟩, ⟨16, true, (311623/1000000)⟩, ⟨247, false, (637169/1000000)⟩, ⟨237, false, (123839/200000)⟩, ⟨17, true, (30257/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨269, false, (715387/1000000)⟩, ⟨69, false, (354783/500000)⟩, ⟨16, false, (628881/1000000)⟩, ⟨126, true, (180627/500000)⟩, ⟨16, true, (311623/1000000)⟩, ⟨247, false, (637169/1000000)⟩, ⟨237, false, (123839/200000)⟩, ⟨17, true, (30257/250000)⟩, ⟨167, true, (55053/500000)⟩, ⟨569, true, (66641/500000)⟩, ⟨156, true, (349167/1000000)⟩, ⟨467, true, (10929/100000)⟩, ⟨367, true, (30043/250000)⟩, ⟨135, false, (353441/500000)⟩, ⟨134, false, (681343/1000000)⟩, ⟨13, true, (306233/1000000)⟩, ⟨123, true, (14759/40000)⟩, ⟨345, true, (146559/500000)⟩, ⟨269, true, (408631/1000000)⟩, ⟨125, true, (64833/200000)⟩, ⟨34, true, (188107/500000)⟩, ⟨257, true, (24141/250000)⟩, ⟨146, true, (156261/1000000)⟩, ⟨46, true, (50049/500000)⟩, ⟨358, true, (17409/125000)⟩, ⟨235, true, (219619/500000)⟩, ⟨145, true, (318657/1000000)⟩, ⟨234, true, (14759/40000)⟩, ⟨457, true, (132657/1000000)⟩, ⟨347, false, (529191/1000000)⟩, ⟨478, false, (560913/1000000)⟩, ⟨27, true, (7457/62500)⟩, ⟨136, true, (39143/200000)⟩, ⟨236, false, (47399/100000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 32, 34, 36, 39, 42, 45, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [14, 22, 32, 61, 14], ⟨136, false, (216041/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, false⟩, [15, 23, 33, 62, 18, 27], ⟨456, true, (110719/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [16, 24, 34, 63, 38, 36], ⟨169, false, (69087/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,7, false⟩, [32, 14, 15, 64, 9, 8], ⟨267, false, (521481/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [39, 57, 59, 32, 24, 76, 19], ⟨37, true, (356777/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [40, 58, 60, 33, 32, 30, 21], ⟨237, true, (190539/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [41, 59, 61, 34, 71, 25], ⟨127, true, (67551/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [42, 60, 62, 35, 44, 21], ⟨347, false, (4221/8000)⟩⟩]
def state23 : List Endpoint := [⟨347, false, (4221/8000)⟩, ⟨127, true, (67551/500000)⟩, ⟨237, true, (190539/500000)⟩, ⟨37, true, (356777/1000000)⟩, ⟨267, false, (521481/1000000)⟩, ⟨169, false, (69087/125000)⟩, ⟨456, true, (110719/1000000)⟩, ⟨136, false, (216041/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [38, 57, 62, 19, 28, 3, 79], ⟨36, true, (183691/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [39, 58, 63, 20, 36, 3, 75], ⟨236, true, (4663/25000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [7, 58, 60, 18, 36, 8, 66], ⟨457, true, (133951/1000000)⟩⟩, ⟨.polynomial 26, [2, 34, 72], ⟨34, true, (376789/1000000)⟩⟩, ⟨.polynomial 27, [82, 19, 65], ⟨15, true, (76757/250000)⟩⟩, ⟨.polynomial 0, [3, 77, 74], ⟨234, true, (9313/25000)⟩⟩, ⟨.polynomial 28, [35, 7, 67], ⟨125, true, (162333/500000)⟩⟩, ⟨.polynomial 41, [76, 73, 13], ⟨345, true, (296719/1000000)⟩⟩]
def state24 : List Endpoint := [⟨345, true, (296719/1000000)⟩, ⟨125, true, (162333/500000)⟩, ⟨234, true, (9313/25000)⟩, ⟨15, true, (76757/250000)⟩, ⟨34, true, (376789/1000000)⟩, ⟨457, true, (133951/1000000)⟩, ⟨236, true, (4663/25000)⟩, ⟨36, true, (183691/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 29, [5, 71, 69], ⟨145, true, (319951/1000000)⟩⟩, ⟨.polynomial 42, [25, 67, 65], ⟨169, true, (148053/500000)⟩⟩, ⟨.polynomial 32, [4, 77, 34, 2, 32], ⟨235, true, (450279/1000000)⟩⟩, ⟨.polynomial 43, [35, 43, 85, 78, 59], ⟨138, true, (133663/1000000)⟩⟩, ⟨.polynomial 34, [79, 77, 78, 0, 19], ⟨358, true, (142773/1000000)⟩⟩, ⟨.polynomial 44, [5, 43, 82, 4, 35], ⟨456, true, (55861/500000)⟩⟩, ⟨.polynomial 8, [94, 78, 91, 6, 67], ⟨359, true, (23921/125000)⟩⟩, ⟨.polynomial 45, [96, 5, 91, 26, 25], ⟨129, true, (97211/1000000)⟩⟩]
def state25 : List Endpoint := [⟨129, true, (97211/1000000)⟩, ⟨359, true, (23921/125000)⟩, ⟨456, true, (55861/500000)⟩, ⟨358, true, (142773/1000000)⟩, ⟨138, true, (133663/1000000)⟩, ⟨235, true, (450279/1000000)⟩, ⟨169, true, (148053/500000)⟩, ⟨145, true, (319951/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 10, [89, 77, 9, 79, 59], ⟨127, true, (33797/250000)⟩⟩, ⟨.polynomial 50, [35, 19, 57, 46, 83, 0, 38], ⟨267, true, (58189/250000)⟩⟩, ⟨.polynomial 15, [101, 4, 98, 90, 100, 87, 66], ⟨46, true, (50333/500000)⟩⟩, ⟨.polynomial 38, [86, 91, 12, 88, 43, 5, 67], ⟨146, true, (80131/500000)⟩⟩, ⟨.polynomial 46, [16, 81, 12, 35, 100, 83, 73], ⟨137, true, (8711/50000)⟩⟩, ⟨.polynomial 47, [103, 77, 99, 47, 60, 38, 30], ⟨257, true, (9873/100000)⟩⟩, ⟨.polynomial 17, [21, 3, 91], ⟨34, true, (377357/1000000)⟩⟩, ⟨.polynomial 20, [1, 6, 84], ⟨125, true, (163459/500000)⟩⟩]
def state26 : List Endpoint := [⟨125, true, (163459/500000)⟩, ⟨34, true, (377357/1000000)⟩, ⟨257, true, (9873/100000)⟩, ⟨137, true, (8711/50000)⟩, ⟨146, true, (80131/500000)⟩, ⟨46, true, (50333/500000)⟩, ⟨267, true, (58189/250000)⟩, ⟨127, true, (33797/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨125, true, (163459/500000)⟩, ⟨34, true, (377357/1000000)⟩, ⟨257, true, (9873/100000)⟩, ⟨137, true, (8711/50000)⟩, ⟨146, true, (80131/500000)⟩, ⟨46, true, (50333/500000)⟩, ⟨267, true, (58189/250000)⟩, ⟨127, true, (33797/250000)⟩, ⟨129, true, (97211/1000000)⟩, ⟨359, true, (23921/125000)⟩, ⟨456, true, (55861/500000)⟩, ⟨358, true, (142773/1000000)⟩, ⟨235, true, (450279/1000000)⟩, ⟨145, true, (319951/1000000)⟩, ⟨234, true, (9313/25000)⟩, ⟨15, true, (76757/250000)⟩, ⟨457, true, (133951/1000000)⟩, ⟨36, true, (183691/1000000)⟩, ⟨347, false, (4221/8000)⟩, ⟨237, true, (190539/500000)⟩, ⟨267, false, (521481/1000000)⟩, ⟨269, false, (715387/1000000)⟩, ⟨16, true, (311623/1000000)⟩, ⟨17, true, (30257/250000)⟩, ⟨478, false, (560913/1000000)⟩, ⟨27, true, (7457/62500)⟩, ⟨136, true, (39143/200000)⟩, ⟨236, false, (47399/100000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 18, 19, 21, 23, 24, 26, 28, 32, 36, 39, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 48, [2, 57, 45], ⟨259, true, (28473/100000)⟩⟩, ⟨.polynomial 39, [7, 58, 43], ⟨269, true, (104689/250000)⟩⟩, ⟨.polynomial 49, [57, 54, 12], ⟨345, true, (148861/500000)⟩⟩, ⟨.polynomial 51, [22, 23], ⟨236, true, (9341/50000)⟩⟩, ⟨.polynomial 22, [18], ⟨123, true, (9313/25000)⟩⟩, ⟨.polynomial 23, [20], ⟨13, true, (76757/250000)⟩⟩, ⟨.polynomial 24, [19], ⟨134, false, (680049/1000000)⟩⟩, ⟨.polynomial 25, [4], ⟨135, false, (351139/500000)⟩⟩]
def state27 : List Endpoint := [⟨135, false, (351139/500000)⟩, ⟨134, false, (680049/1000000)⟩, ⟨13, true, (76757/250000)⟩, ⟨123, true, (9313/25000)⟩, ⟨236, true, (9341/50000)⟩, ⟨345, true, (148861/500000)⟩, ⟨269, true, (104689/250000)⟩, ⟨259, true, (28473/100000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [44, 55, 31, 72, 25, 60, 34], ⟨367, true, (120253/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [45, 56, 32, 73, 14, 19, 13], ⟨467, true, (111091/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [45, 65, 68, 6, 10, 63, 23], ⟨156, true, (87621/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [46, 66, 69, 7, 10, 20, 61], ⟨569, true, (66939/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [47, 67, 70, 8, 19, 15, 61], ⟨167, true, (110389/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [34, 55, 70, 19, 80, 35, 75], ⟨17, true, (6071/50000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,3, true⟩, [35, 56, 71, 20, 41, 47], ⟨237, false, (618831/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,4, true⟩, [36, 57, 72, 21, 73, 47], ⟨247, false, (636517/1000000)⟩⟩]
def state28 : List Endpoint := [⟨247, false, (636517/1000000)⟩, ⟨237, false, (618831/1000000)⟩, ⟨17, true, (6071/50000)⟩, ⟨167, true, (110389/1000000)⟩, ⟨569, true, (66939/500000)⟩, ⟨156, true, (87621/250000)⟩, ⟨467, true, (111091/1000000)⟩, ⟨367, true, (120253/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [47, 26, 68, 71, 11, 75, 16], ⟨126, true, (364089/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,1, false⟩, [10, 21, 43, 72, 58, 55], ⟨16, false, (314049/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,9, false⟩, [11, 22, 44, 73, 58, 55, 80], ⟨69, false, (177331/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,9, false⟩, [12, 23, 45, 74, 52, 51, 27], ⟨269, false, (71423/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [13, 24, 46, 75, 13], ⟨136, false, (426787/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, false⟩, [14, 25, 47, 76, 18, 34], ⟨456, true, (28479/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [15, 26, 48, 77, 52, 50], ⟨169, false, (110487/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,7, false⟩, [41, 13, 14, 78, 8, 7], ⟨267, false, (2603/5000)⟩⟩]
def state29 : List Endpoint := [⟨267, false, (2603/5000)⟩, ⟨169, false, (110487/200000)⟩, ⟨456, true, (28479/250000)⟩, ⟨136, false, (426787/1000000)⟩, ⟨269, false, (71423/100000)⟩, ⟨69, false, (177331/250000)⟩, ⟨16, false, (314049/500000)⟩, ⟨126, true, (364089/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [53, 71, 73, 40, 25, 90, 18], ⟨37, true, (71499/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [54, 72, 74, 41, 39, 37, 20], ⟨237, true, (192957/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [55, 73, 75, 42, 85, 26], ⟨127, true, (16947/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [56, 74, 76, 43, 58, 20], ⟨347, false, (526777/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [52, 71, 76, 18, 29, 3, 93], ⟨36, true, (23/125)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [53, 72, 77, 19, 43, 3, 89], ⟨236, true, (18791/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [7, 72, 74, 17, 43, 8, 80], ⟨457, true, (134727/1000000)⟩⟩, ⟨.polynomial 26, [2, 36, 86], ⟨34, true, (188833/500000)⟩⟩]
def state30 : List Endpoint := [⟨34, true, (188833/500000)⟩, ⟨457, true, (134727/1000000)⟩, ⟨236, true, (18791/100000)⟩, ⟨36, true, (23/125)⟩, ⟨347, false, (526777/1000000)⟩, ⟨127, true, (16947/125000)⟩, ⟨237, true, (192957/500000)⟩, ⟨37, true, (71499/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 27, [96, 18, 79], ⟨15, true, (15371/50000)⟩⟩, ⟨.polynomial 0, [3, 91, 88], ⟨234, true, (37391/100000)⟩⟩, ⟨.polynomial 28, [36, 7, 81], ⟨125, true, (163653/500000)⟩⟩, ⟨.polynomial 41, [90, 87, 13], ⟨345, true, (74979/250000)⟩⟩, ⟨.polynomial 29, [5, 85, 83], ⟨145, true, (320727/1000000)⟩⟩, ⟨.polynomial 42, [24, 81, 79], ⟨169, true, (296389/1000000)⟩⟩, ⟨.polynomial 32, [4, 91, 33, 2, 31], ⟨235, true, (455517/1000000)⟩⟩, ⟨.polynomial 43, [34, 50, 99, 92, 73], ⟨138, true, (136051/1000000)⟩⟩]
def state31 : List Endpoint := [⟨138, true, (136051/1000000)⟩, ⟨235, true, (455517/1000000)⟩, ⟨169, true, (296389/1000000)⟩, ⟨145, true, (320727/1000000)⟩, ⟨345, true, (74979/250000)⟩, ⟨125, true, (163653/500000)⟩, ⟨234, true, (37391/100000)⟩, ⟨15, true, (15371/50000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨138, true, (136051/1000000)⟩, ⟨235, true, (455517/1000000)⟩, ⟨169, true, (296389/1000000)⟩, ⟨145, true, (320727/1000000)⟩, ⟨345, true, (74979/250000)⟩, ⟨125, true, (163653/500000)⟩, ⟨234, true, (37391/100000)⟩, ⟨15, true, (15371/50000)⟩, ⟨34, true, (188833/500000)⟩, ⟨457, true, (134727/1000000)⟩, ⟨36, true, (23/125)⟩, ⟨347, false, (526777/1000000)⟩, ⟨237, true, (192957/500000)⟩, ⟨267, false, (2603/5000)⟩, ⟨136, false, (426787/1000000)⟩, ⟨269, false, (71423/100000)⟩, ⟨69, false, (177331/250000)⟩, ⟨16, false, (314049/500000)⟩, ⟨126, true, (364089/1000000)⟩, ⟨17, true, (6071/50000)⟩, ⟨569, true, (66939/500000)⟩, ⟨156, true, (87621/250000)⟩, ⟨135, false, (351139/500000)⟩, ⟨134, false, (680049/1000000)⟩, ⟨123, true, (9313/25000)⟩, ⟨269, true, (104689/250000)⟩, ⟨257, true, (9873/100000)⟩, ⟨146, true, (80131/500000)⟩, ⟨478, false, (560913/1000000)⟩, ⟨27, true, (7457/62500)⟩, ⟨136, true, (39143/200000)⟩, ⟨236, false, (47399/100000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 16, 19, 20, 21, 22, 23, 26, 28, 29, 32, 33, 35, 38, 42, 44, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 34, [57, 55, 56, 0, 14], ⟨358, true, (29013/200000)⟩⟩, ⟨.polynomial 44, [5, 28, 60, 4, 24], ⟨456, true, (114539/1000000)⟩⟩, ⟨.polynomial 8, [72, 56, 69, 6, 45], ⟨359, true, (9633/50000)⟩⟩, ⟨.polynomial 45, [74, 5, 69, 21, 20], ⟨129, true, (48897/500000)⟩⟩, ⟨.polynomial 10, [67, 55, 9, 57, 37], ⟨127, true, (135643/1000000)⟩⟩, ⟨.polynomial 50, [26, 17, 35, 31, 61, 0, 27], ⟨267, true, (119037/500000)⟩⟩, ⟨.polynomial 15, [79, 4, 76, 68, 78, 65, 44], ⟨46, true, (50507/500000)⟩⟩, ⟨.polynomial 38, [64, 69, 12, 66, 31, 5, 45], ⟨146, true, (40627/250000)⟩⟩]
def state32 : List Endpoint := [⟨146, true, (40627/250000)⟩, ⟨46, true, (50507/500000)⟩, ⟨267, true, (119037/500000)⟩, ⟨127, true, (135643/1000000)⟩, ⟨129, true, (48897/500000)⟩, ⟨359, true, (9633/50000)⟩, ⟨456, true, (114539/1000000)⟩, ⟨358, true, (29013/200000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 46, [16, 59, 12, 27, 78, 61, 51], ⟨137, true, (175069/1000000)⟩⟩, ⟨.polynomial 47, [81, 55, 77, 34, 38, 29, 25], ⟨257, true, (3131/31250)⟩⟩, ⟨.polynomial 17, [20, 3, 69], ⟨34, true, (189007/500000)⟩⟩, ⟨.polynomial 20, [1, 6, 62], ⟨125, true, (65767/200000)⟩⟩, ⟨.polynomial 48, [2, 73, 61], ⟨259, true, (17887/62500)⟩⟩, ⟨.polynomial 39, [7, 74, 59], ⟨269, true, (212037/500000)⟩⟩, ⟨.polynomial 49, [73, 70, 12], ⟨345, true, (300539/1000000)⟩⟩, ⟨.polynomial 51, [27, 28], ⟨236, true, (47381/250000)⟩⟩]
def state33 : List Endpoint := [⟨236, true, (47381/250000)⟩, ⟨345, true, (300539/1000000)⟩, ⟨269, true, (212037/500000)⟩, ⟨259, true, (17887/62500)⟩, ⟨125, true, (65767/200000)⟩, ⟨34, true, (189007/500000)⟩, ⟨257, true, (3131/31250)⟩, ⟨137, true, (175069/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 22, [22], ⟨123, true, (37391/100000)⟩⟩, ⟨.polynomial 23, [24], ⟨13, true, (15371/50000)⟩⟩, ⟨.polynomial 24, [21], ⟨134, false, (679273/1000000)⟩⟩, ⟨.polynomial 25, [4], ⟨135, false, (699461/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [60, 71, 39, 88, 30, 76, 50], ⟨367, true, (15037/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [61, 72, 40, 89, 14, 19, 13], ⟨467, true, (112167/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [61, 81, 84, 6, 10, 79, 25], ⟨156, true, (21957/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [62, 82, 85, 7, 10, 20, 77], ⟨569, true, (67133/500000)⟩⟩]
def state34 : List Endpoint := [⟨569, true, (67133/500000)⟩, ⟨156, true, (21957/62500)⟩, ⟨467, true, (112167/1000000)⟩, ⟨367, true, (15037/125000)⟩, ⟨135, false, (699461/1000000)⟩, ⟨134, false, (679273/1000000)⟩, ⟨13, true, (15371/50000)⟩, ⟨123, true, (37391/100000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [63, 83, 86, 8, 19, 15, 77], ⟨167, true, (110573/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,3, true⟩, [40, 71, 86, 19, 56, 62], ⟨237, false, (618613/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,4, true⟩, [41, 72, 87, 20, 88, 62], ⟨247, false, (19879/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [62, 25, 83, 86, 10, 90, 15], ⟨126, true, (91443/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,1, false⟩, [9, 20, 58, 87, 73, 70], ⟨16, false, (627647/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,9, false⟩, [10, 21, 59, 88, 73, 70, 95], ⟨69, false, (354589/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,9, false⟩, [11, 22, 60, 89, 67, 66, 26], ⟨269, false, (178389/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [12, 23, 61, 90, 12], ⟨136, false, (84753/200000)⟩⟩]
def state35 : List Endpoint := [⟨136, false, (84753/200000)⟩, ⟨269, false, (178389/250000)⟩, ⟨69, false, (354589/500000)⟩, ⟨16, false, (627647/1000000)⟩, ⟨126, true, (91443/250000)⟩, ⟨247, false, (19879/31250)⟩, ⟨237, false, (618613/1000000)⟩, ⟨167, true, (110573/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, false⟩, [13, 24, 62, 91, 17, 35], ⟨456, true, (115811/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [14, 25, 63, 92, 67, 65], ⟨169, false, (276139/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,7, false⟩, [45, 12, 13, 93, 8, 7], ⟨267, false, (260047/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [68, 86, 88, 44, 24, 105, 17], ⟨37, true, (71573/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [69, 87, 89, 45, 42, 37, 19], ⟨237, true, (387967/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [70, 88, 90, 46, 100, 25], ⟨127, true, (135907/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [71, 89, 91, 47, 73, 19], ⟨347, false, (131567/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [72, 90, 92, 48, 24, 19], ⟨357, false, (40671/100000)⟩⟩]
def state36 : List Endpoint := [⟨357, false, (40671/100000)⟩, ⟨347, false, (131567/250000)⟩, ⟨127, true, (135907/1000000)⟩, ⟨237, true, (387967/1000000)⟩, ⟨37, true, (71573/200000)⟩, ⟨267, false, (260047/500000)⟩, ⟨169, false, (276139/500000)⟩, ⟨456, true, (115811/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨357, false, (40671/100000)⟩, ⟨347, false, (131567/250000)⟩, ⟨127, true, (135907/1000000)⟩, ⟨237, true, (387967/1000000)⟩, ⟨37, true, (71573/200000)⟩, ⟨267, false, (260047/500000)⟩, ⟨169, false, (276139/500000)⟩, ⟨456, true, (115811/1000000)⟩, ⟨136, false, (84753/200000)⟩, ⟨269, false, (178389/250000)⟩, ⟨69, false, (354589/500000)⟩, ⟨16, false, (627647/1000000)⟩, ⟨126, true, (91443/250000)⟩, ⟨167, true, (110573/1000000)⟩, ⟨569, true, (67133/500000)⟩, ⟨156, true, (21957/62500)⟩, ⟨467, true, (112167/1000000)⟩, ⟨135, false, (699461/1000000)⟩, ⟨134, false, (679273/1000000)⟩, ⟨123, true, (37391/100000)⟩, ⟨236, true, (47381/250000)⟩, ⟨269, true, (212037/500000)⟩, ⟨34, true, (189007/500000)⟩, ⟨257, true, (3131/31250)⟩, ⟨137, true, (175069/1000000)⟩, ⟨146, true, (40627/250000)⟩, ⟨46, true, (50507/500000)⟩, ⟨358, true, (29013/200000)⟩, ⟨138, true, (136051/1000000)⟩, ⟨145, true, (320727/1000000)⟩, ⟨478, false, (560913/1000000)⟩, ⟨27, true, (7457/62500)⟩, ⟨236, false, (47399/100000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 20, 21, 23, 24, 26, 29, 30, 31, 32, 33, 39, 40, 43, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [30, 48, 53, 16, 22, 4, 70], ⟨36, true, (18417/100000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [31, 49, 54, 17, 62, 25, 29], ⟨136, true, (196251/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [8, 49, 51, 15, 31, 9, 57], ⟨457, true, (33797/250000)⟩⟩, ⟨.polynomial 26, [2, 29, 63], ⟨34, true, (47273/125000)⟩⟩, ⟨.polynomial 0, [24, 67, 64], ⟨234, true, (93881/250000)⟩⟩, ⟨.polynomial 28, [28, 7, 57], ⟨125, true, (329099/1000000)⟩⟩, ⟨.polynomial 41, [66, 63, 13], ⟨345, true, (301811/1000000)⟩⟩, ⟨.polynomial 29, [4, 61, 59], ⟨145, true, (80297/250000)⟩⟩]
def state37 : List Endpoint := [⟨145, true, (80297/250000)⟩, ⟨345, true, (301811/1000000)⟩, ⟨125, true, (329099/1000000)⟩, ⟨234, true, (93881/250000)⟩, ⟨34, true, (47273/125000)⟩, ⟨457, true, (33797/250000)⟩, ⟨136, true, (196251/1000000)⟩, ⟨36, true, (18417/100000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 42, [21, 57, 55], ⟨169, true, (296573/1000000)⟩⟩, ⟨.polynomial 32, [4, 67, 28, 2, 27], ⟨235, true, (57369/125000)⟩⟩, ⟨.polynomial 43, [29, 37, 75, 68, 49], ⟨138, true, (137453/1000000)⟩⟩, ⟨.polynomial 34, [69, 67, 68, 0, 19], ⟨358, true, (146407/1000000)⟩⟩, ⟨.polynomial 44, [5, 37, 72, 4, 30], ⟨456, true, (58089/500000)⟩⟩, ⟨.polynomial 8, [84, 68, 81, 6, 57], ⟨359, true, (193427/1000000)⟩⟩, ⟨.polynomial 45, [86, 5, 81, 26, 25], ⟨129, true, (98141/1000000)⟩⟩, ⟨.polynomial 10, [79, 67, 9, 69, 49], ⟨127, true, (8497/62500)⟩⟩]
def state38 : List Endpoint := [⟨127, true, (8497/62500)⟩, ⟨129, true, (98141/1000000)⟩, ⟨359, true, (193427/1000000)⟩, ⟨456, true, (58089/500000)⟩, ⟨358, true, (146407/1000000)⟩, ⟨138, true, (137453/1000000)⟩, ⟨235, true, (57369/125000)⟩, ⟨169, true, (296573/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 52, [20, 68, 85, 40, 16], ⟨17, true, (60931/500000)⟩⟩, ⟨.polynomial 50, [32, 20, 15, 40, 74, 1, 34], ⟨267, true, (30131/125000)⟩⟩, ⟨.polynomial 15, [92, 5, 89, 81, 91, 78, 57], ⟨46, true, (101217/1000000)⟩⟩, ⟨.polynomial 38, [77, 82, 13, 79, 38, 6, 58], ⟨146, true, (32751/200000)⟩⟩, ⟨.polynomial 46, [16, 72, 13, 3, 91, 74, 64], ⟨137, true, (87833/500000)⟩⟩, ⟨.polynomial 47, [94, 68, 90, 42, 52, 35, 31], ⟨257, true, (4039/40000)⟩⟩, ⟨.polynomial 17, [21, 3, 82], ⟨34, true, (378387/1000000)⟩⟩, ⟨.polynomial 53, [92, 6, 75], ⟨15, true, (153931/500000)⟩⟩]
def state39 : List Endpoint := [⟨15, true, (153931/500000)⟩, ⟨34, true, (378387/1000000)⟩, ⟨257, true, (4039/40000)⟩, ⟨137, true, (87833/500000)⟩, ⟨146, true, (32751/200000)⟩, ⟨46, true, (101217/1000000)⟩, ⟨267, true, (30131/125000)⟩, ⟨17, true, (60931/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 20, [2, 8, 76], ⟨125, true, (329927/1000000)⟩⟩, ⟨.polynomial 48, [3, 87, 75], ⟨259, true, (11479/40000)⟩⟩, ⟨.polynomial 39, [8, 88, 73], ⟨269, true, (53381/125000)⟩⟩, ⟨.polynomial 49, [87, 84, 14], ⟨345, true, (151089/500000)⟩⟩, ⟨.polynomial 51, [31, 33], ⟨236, true, (47681/250000)⟩⟩, ⟨.polynomial 22, [24], ⟨123, true, (93881/250000)⟩⟩, ⟨.polynomial 23, [6], ⟨13, true, (153931/500000)⟩⟩, ⟨.polynomial 24, [23], ⟨134, false, (169703/250000)⟩⟩]
def state40 : List Endpoint := [⟨134, false, (169703/250000)⟩, ⟨13, true, (153931/500000)⟩, ⟨123, true, (93881/250000)⟩, ⟨236, true, (47681/250000)⟩, ⟨345, true, (151089/500000)⟩, ⟨269, true, (53381/125000)⟩, ⟨259, true, (11479/40000)⟩, ⟨125, true, (329927/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨134, false, (169703/250000)⟩, ⟨13, true, (153931/500000)⟩, ⟨123, true, (93881/250000)⟩, ⟨236, true, (47681/250000)⟩, ⟨345, true, (151089/500000)⟩, ⟨269, true, (53381/125000)⟩, ⟨259, true, (11479/40000)⟩, ⟨125, true, (329927/1000000)⟩, ⟨34, true, (378387/1000000)⟩, ⟨257, true, (4039/40000)⟩, ⟨137, true, (87833/500000)⟩, ⟨146, true, (32751/200000)⟩, ⟨46, true, (101217/1000000)⟩, ⟨267, true, (30131/125000)⟩, ⟨17, true, (60931/500000)⟩, ⟨127, true, (8497/62500)⟩, ⟨129, true, (98141/1000000)⟩, ⟨359, true, (193427/1000000)⟩, ⟨456, true, (58089/500000)⟩, ⟨358, true, (146407/1000000)⟩, ⟨138, true, (137453/1000000)⟩, ⟨235, true, (57369/125000)⟩, ⟨145, true, (80297/250000)⟩, ⟨234, true, (93881/250000)⟩, ⟨457, true, (33797/250000)⟩, ⟨136, true, (196251/1000000)⟩, ⟨36, true, (18417/100000)⟩, ⟨347, false, (131567/250000)⟩, ⟨269, false, (178389/250000)⟩, ⟨478, false, (560913/1000000)⟩, ⟨27, true, (7457/62500)⟩, ⟨236, false, (47399/100000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 27, 29, 30, 31, 33, 41, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 25, [4], ⟨135, false, (348911/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [41, 52, 15, 69, 27, 57, 26], ⟨367, true, (30099/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [42, 53, 16, 70, 14, 20, 13], ⟨467, true, (112791/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [42, 62, 65, 6, 10, 60, 25], ⟨156, true, (351797/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [43, 63, 66, 7, 10, 21, 58], ⟨569, true, (33621/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [44, 64, 67, 8, 20, 15, 58], ⟨167, true, (1107/10000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,3, true⟩, [34, 52, 67, 19, 37, 43], ⟨237, false, (618487/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,4, true⟩, [35, 53, 68, 20, 69, 43], ⟨247, false, (635901/1000000)⟩⟩]
def state41 : List Endpoint := [⟨247, false, (635901/1000000)⟩, ⟨237, false, (618487/1000000)⟩, ⟨167, true, (1107/10000)⟩, ⟨569, true, (33621/250000)⟩, ⟨156, true, (351797/1000000)⟩, ⟨467, true, (112791/1000000)⟩, ⟨367, true, (30099/250000)⟩, ⟨135, false, (348911/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [43, 26, 64, 67, 10, 71, 15], ⟨126, true, (183467/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,1, false⟩, [9, 20, 34, 68, 54, 51], ⟨16, false, (627391/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,9, false⟩, [10, 21, 35, 69, 54, 51, 76], ⟨69, false, (709089/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,9, false⟩, [11, 22, 36, 70, 48, 47, 27], ⟨269, false, (713171/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, false⟩, [12, 23, 37, 71, 16, 34], ⟨456, true, (1169/10000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [13, 24, 38, 72, 47, 45], ⟨169, false, (276033/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,7, false⟩, [41, 11, 12, 73, 7, 6], ⟨267, false, (103959/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [48, 66, 68, 39, 23, 85, 16], ⟨37, true, (358219/1000000)⟩⟩]
def state42 : List Endpoint := [⟨37, true, (358219/1000000)⟩, ⟨267, false, (103959/200000)⟩, ⟨169, false, (276033/500000)⟩, ⟨456, true, (1169/10000)⟩, ⟨269, false, (713171/1000000)⟩, ⟨69, false, (709089/1000000)⟩, ⟨16, false, (627391/1000000)⟩, ⟨126, true, (183467/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [49, 67, 69, 40, 39, 37, 18], ⟨237, true, (77979/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [50, 68, 70, 41, 80, 24], ⟨127, true, (27219/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [51, 69, 71, 42, 53, 18], ⟨347, false, (262983/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [52, 70, 72, 43, 23, 18], ⟨357, false, (405353/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [49, 67, 72, 17, 28, 4, 89], ⟨36, true, (184291/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [50, 68, 73, 18, 81, 31, 41], ⟨136, true, (197287/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [8, 68, 70, 16, 44, 9, 76], ⟨457, true, (67733/500000)⟩⟩, ⟨.polynomial 26, [2, 35, 82], ⟨34, true, (94627/250000)⟩⟩]
def state43 : List Endpoint := [⟨34, true, (94627/250000)⟩, ⟨457, true, (67733/500000)⟩, ⟨136, true, (197287/1000000)⟩, ⟨36, true, (184291/1000000)⟩, ⟨357, false, (405353/1000000)⟩, ⟨347, false, (262983/500000)⟩, ⟨127, true, (27219/200000)⟩, ⟨237, true, (77979/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 0, [27, 86, 83], ⟨234, true, (94181/250000)⟩⟩, ⟨.polynomial 28, [34, 7, 76], ⟨125, true, (33007/100000)⟩⟩, ⟨.polynomial 41, [85, 82, 13], ⟨345, true, (3029/10000)⟩⟩, ⟨.polynomial 29, [4, 80, 78], ⟨145, true, (160733/500000)⟩⟩, ⟨.polynomial 42, [22, 76, 74], ⟨169, true, (2967/10000)⟩⟩, ⟨.polynomial 32, [4, 86, 31, 2, 29], ⟨235, true, (461521/1000000)⟩⟩, ⟨.polynomial 43, [32, 49, 94, 87, 68], ⟨138, true, (138433/1000000)⟩⟩, ⟨.polynomial 44, [4, 42, 90, 3, 31], ⟨456, true, (117113/1000000)⟩⟩]
def state44 : List Endpoint := [⟨456, true, (117113/1000000)⟩, ⟨138, true, (138433/1000000)⟩, ⟨235, true, (461521/1000000)⟩, ⟨169, true, (2967/10000)⟩, ⟨145, true, (160733/500000)⟩, ⟨345, true, (3029/10000)⟩, ⟨125, true, (33007/100000)⟩, ⟨234, true, (94181/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨456, true, (117113/1000000)⟩, ⟨138, true, (138433/1000000)⟩, ⟨235, true, (461521/1000000)⟩, ⟨169, true, (2967/10000)⟩, ⟨145, true, (160733/500000)⟩, ⟨345, true, (3029/10000)⟩, ⟨125, true, (33007/100000)⟩, ⟨234, true, (94181/250000)⟩, ⟨34, true, (94627/250000)⟩, ⟨457, true, (67733/500000)⟩, ⟨136, true, (197287/1000000)⟩, ⟨36, true, (184291/1000000)⟩, ⟨357, false, (405353/1000000)⟩, ⟨347, false, (262983/500000)⟩, ⟨237, true, (77979/200000)⟩, ⟨37, true, (358219/1000000)⟩, ⟨267, false, (103959/200000)⟩, ⟨269, false, (713171/1000000)⟩, ⟨69, false, (709089/1000000)⟩, ⟨16, false, (627391/1000000)⟩, ⟨126, true, (183467/500000)⟩, ⟨569, true, (33621/250000)⟩, ⟨156, true, (351797/1000000)⟩, ⟨135, false, (348911/500000)⟩, ⟨123, true, (93881/250000)⟩, ⟨269, true, (53381/125000)⟩, ⟨257, true, (4039/40000)⟩, ⟨137, true, (87833/500000)⟩, ⟨478, false, (560913/1000000)⟩, ⟨27, true, (7457/62500)⟩, ⟨236, false, (47399/100000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 20, 21, 22, 23, 27, 28, 31, 34, 37, 41, 42, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 8, [67, 51, 64, 5, 41], ⟨359, true, (193867/1000000)⟩⟩, ⟨.polynomial 45, [69, 4, 64, 21, 20], ⟨129, true, (24593/250000)⟩⟩, ⟨.polynomial 10, [62, 50, 8, 52, 34], ⟨127, true, (136119/1000000)⟩⟩, ⟨.polynomial 52, [18, 51, 68, 30, 15], ⟨17, true, (122489/1000000)⟩⟩, ⟨.polynomial 50, [26, 18, 14, 30, 57, 1, 27], ⟨267, true, (15203/62500)⟩⟩, ⟨.polynomial 15, [75, 5, 72, 64, 74, 61, 42], ⟨46, true, (25333/250000)⟩⟩, ⟨.polynomial 38, [60, 65, 12, 62, 30, 6, 43], ⟨146, true, (16459/100000)⟩⟩, ⟨.polynomial 46, [15, 55, 12, 3, 74, 57, 48], ⟨137, true, (176177/1000000)⟩⟩]
def state45 : List Endpoint := [⟨137, true, (176177/1000000)⟩, ⟨146, true, (16459/100000)⟩, ⟨46, true, (25333/250000)⟩, ⟨267, true, (15203/62500)⟩, ⟨17, true, (122489/1000000)⟩, ⟨127, true, (136119/1000000)⟩, ⟨129, true, (24593/250000)⟩, ⟨359, true, (193867/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 47, [77, 51, 73, 33, 37, 29, 26], ⟨257, true, (20283/200000)⟩⟩, ⟨.polynomial 17, [20, 3, 65], ⟨34, true, (378623/1000000)⟩⟩, ⟨.polynomial 53, [75, 6, 58], ⟨15, true, (308489/1000000)⟩⟩, ⟨.polynomial 20, [2, 8, 59], ⟨125, true, (165267/500000)⟩⟩, ⟨.polynomial 48, [3, 70, 58], ⟨259, true, (57483/200000)⟩⟩, ⟨.polynomial 39, [8, 71, 56], ⟨269, true, (6707/15625)⟩⟩, ⟨.polynomial 49, [70, 67, 14], ⟨345, true, (303113/1000000)⟩⟩, ⟨.polynomial 51, [29, 31], ⟨236, true, (95893/500000)⟩⟩]
def state46 : List Endpoint := [⟨236, true, (95893/500000)⟩, ⟨345, true, (303113/1000000)⟩, ⟨269, true, (6707/15625)⟩, ⟨259, true, (57483/200000)⟩, ⟨125, true, (165267/500000)⟩, ⟨15, true, (308489/1000000)⟩, ⟨34, true, (378623/1000000)⟩, ⟨257, true, (20283/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 22, [23], ⟨123, true, (94181/250000)⟩⟩, ⟨.polynomial 23, [6], ⟨13, true, (308489/1000000)⟩⟩, ⟨.polynomial 24, [22], ⟨134, false, (339267/500000)⟩⟩, ⟨.polynomial 25, [4], ⟨135, false, (696887/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [59, 68, 16, 85, 31, 73, 30], ⟨367, true, (120559/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [60, 69, 17, 86, 15, 21, 14], ⟨467, true, (56587/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [60, 78, 81, 6, 10, 76, 26], ⟨156, true, (176041/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [61, 79, 82, 7, 10, 22, 74], ⟨569, true, (8413/62500)⟩⟩]
def state47 : List Endpoint := [⟨569, true, (8413/62500)⟩, ⟨156, true, (176041/500000)⟩, ⟨467, true, (56587/500000)⟩, ⟨367, true, (120559/1000000)⟩, ⟨135, false, (696887/1000000)⟩, ⟨134, false, (339267/500000)⟩, ⟨13, true, (308489/1000000)⟩, ⟨123, true, (94181/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [62, 80, 83, 8, 21, 16, 74], ⟨167, true, (27699/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,3, true⟩, [42, 68, 83, 20, 55, 61], ⟨237, false, (309207/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,4, true⟩, [43, 69, 84, 21, 85, 61], ⟨247, false, (635771/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,9, false⟩, [8, 20, 37, 83, 69, 67, 90], ⟨69, false, (709033/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,9, false⟩, [9, 21, 38, 84, 64, 63, 26], ⟨269, false, (712921/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, false⟩, [10, 22, 39, 85, 14, 33], ⟨456, true, (23517/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [11, 23, 40, 86, 63, 61], ⟨169, false, (27589/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,7, false⟩, [44, 9, 10, 87, 5, 4], ⟨267, false, (519621/1000000)⟩⟩]
def state48 : List Endpoint := [⟨267, false, (519621/1000000)⟩, ⟨169, false, (27589/50000)⟩, ⟨456, true, (23517/200000)⟩, ⟨269, false, (712921/1000000)⟩, ⟨69, false, (709033/1000000)⟩, ⟨247, false, (635771/1000000)⟩, ⟨237, false, (309207/500000)⟩, ⟨167, true, (27699/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨267, false, (519621/1000000)⟩, ⟨169, false, (27589/50000)⟩, ⟨456, true, (23517/200000)⟩, ⟨269, false, (712921/1000000)⟩, ⟨69, false, (709033/1000000)⟩, ⟨167, true, (27699/250000)⟩, ⟨569, true, (8413/62500)⟩, ⟨156, true, (176041/500000)⟩, ⟨467, true, (56587/500000)⟩, ⟨135, false, (696887/1000000)⟩, ⟨134, false, (339267/500000)⟩, ⟨13, true, (308489/1000000)⟩, ⟨123, true, (94181/250000)⟩, ⟨236, true, (95893/500000)⟩, ⟨345, true, (303113/1000000)⟩, ⟨269, true, (6707/15625)⟩, ⟨125, true, (165267/500000)⟩, ⟨34, true, (378623/1000000)⟩, ⟨257, true, (20283/200000)⟩, ⟨137, true, (176177/1000000)⟩, ⟨146, true, (16459/100000)⟩, ⟨46, true, (25333/250000)⟩, ⟨138, true, (138433/1000000)⟩, ⟨235, true, (461521/1000000)⟩, ⟨145, true, (160733/500000)⟩, ⟨234, true, (94181/250000)⟩, ⟨457, true, (67733/500000)⟩, ⟨478, false, (560913/1000000)⟩, ⟨27, true, (7457/62500)⟩, ⟨236, false, (47399/100000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 33, 34, 36, 39, 41, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [31, 47, 49, 26, 17, 66, 11], ⟨37, true, (358671/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [32, 48, 50, 27, 26, 24, 13], ⟨237, true, (391331/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [33, 49, 51, 28, 61, 18], ⟨127, true, (136199/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [34, 50, 52, 29, 36, 13], ⟨347, false, (65723/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [35, 51, 53, 30, 18, 13], ⟨357, false, (404579/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [32, 48, 53, 13, 22, 4, 70], ⟨36, true, (36881/200000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [33, 49, 54, 14, 62, 25, 28], ⟨136, true, (198027/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [8, 49, 51, 12, 31, 9, 57], ⟨457, true, (2713/20000)⟩⟩]
def state49 : List Endpoint := [⟨457, true, (2713/20000)⟩, ⟨136, true, (198027/1000000)⟩, ⟨36, true, (36881/200000)⟩, ⟨357, false, (404579/1000000)⟩, ⟨347, false, (65723/125000)⟩, ⟨127, true, (136199/1000000)⟩, ⟨237, true, (391331/1000000)⟩, ⟨37, true, (358671/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 26, [2, 29, 63], ⟨34, true, (378737/1000000)⟩⟩, ⟨.polynomial 0, [22, 67, 64], ⟨234, true, (188893/500000)⟩⟩, ⟨.polynomial 28, [28, 7, 57], ⟨125, true, (165307/500000)⟩⟩, ⟨.polynomial 41, [66, 63, 13], ⟨345, true, (60717/200000)⟩⟩, ⟨.polynomial 29, [4, 61, 59], ⟨145, true, (6433/20000)⟩⟩, ⟨.polynomial 32, [3, 66, 25, 1, 23], ⟨235, true, (92691/200000)⟩⟩, ⟨.polynomial 44, [2, 34, 69, 1, 24], ⟨456, true, (4709/40000)⟩⟩, ⟨.polynomial 8, [81, 65, 78, 3, 55], ⟨359, true, (6067/31250)⟩⟩]
def state50 : List Endpoint := [⟨359, true, (6067/31250)⟩, ⟨456, true, (4709/40000)⟩, ⟨235, true, (92691/200000)⟩, ⟨145, true, (6433/20000)⟩, ⟨345, true, (60717/200000)⟩, ⟨125, true, (165307/500000)⟩, ⟨234, true, (188893/500000)⟩, ⟨34, true, (378737/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 10, [75, 63, 5, 65, 47], ⟨127, true, (136213/1000000)⟩⟩, ⟨.polynomial 52, [16, 64, 81, 36, 12], ⟨17, true, (1921/15625)⟩⟩, ⟨.polynomial 50, [25, 16, 11, 36, 70, 1, 27], ⟨267, true, (7647/31250)⟩⟩, ⟨.polynomial 15, [88, 4, 85, 77, 87, 74, 55], ⟨46, true, (3169/31250)⟩⟩, ⟨.polynomial 38, [73, 78, 9, 75, 32, 5, 56], ⟨146, true, (3303/20000)⟩⟩, ⟨.polynomial 46, [12, 68, 9, 3, 87, 70, 61], ⟨137, true, (17653/100000)⟩⟩, ⟨.polynomial 47, [90, 64, 86, 37, 50, 28, 26], ⟨257, true, (25433/250000)⟩⟩, ⟨.polynomial 17, [17, 3, 78], ⟨34, true, (378813/1000000)⟩⟩]
def state51 : List Endpoint := [⟨34, true, (378813/1000000)⟩, ⟨257, true, (25433/250000)⟩, ⟨137, true, (17653/100000)⟩, ⟨146, true, (3303/20000)⟩, ⟨46, true, (3169/31250)⟩, ⟨267, true, (7647/31250)⟩, ⟨17, true, (1921/15625)⟩, ⟨127, true, (136213/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 53, [88, 6, 71], ⟨15, true, (19309/62500)⟩⟩, ⟨.polynomial 20, [2, 8, 72], ⟨125, true, (66189/200000)⟩⟩, ⟨.polynomial 48, [3, 83, 71], ⟨259, true, (71933/250000)⟩⟩, ⟨.polynomial 39, [8, 84, 69], ⟨269, true, (26919/62500)⟩⟩, ⟨.polynomial 49, [83, 80, 13], ⟨345, true, (12149/40000)⟩⟩, ⟨.polynomial 51, [27, 29], ⟨236, true, (96279/500000)⟩⟩, ⟨.polynomial 22, [20], ⟨123, true, (188893/500000)⟩⟩, ⟨.polynomial 23, [6], ⟨13, true, (19309/62500)⟩⟩]
def state52 : List Endpoint := [⟨13, true, (19309/62500)⟩, ⟨123, true, (188893/500000)⟩, ⟨236, true, (96279/500000)⟩, ⟨345, true, (12149/40000)⟩, ⟨269, true, (26919/62500)⟩, ⟨259, true, (71933/250000)⟩, ⟨125, true, (66189/200000)⟩, ⟨15, true, (19309/62500)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨13, true, (19309/62500)⟩, ⟨123, true, (188893/500000)⟩, ⟨236, true, (96279/500000)⟩, ⟨345, true, (12149/40000)⟩, ⟨269, true, (26919/62500)⟩, ⟨259, true, (71933/250000)⟩, ⟨125, true, (66189/200000)⟩, ⟨15, true, (19309/62500)⟩, ⟨34, true, (378813/1000000)⟩, ⟨257, true, (25433/250000)⟩, ⟨137, true, (17653/100000)⟩, ⟨146, true, (3303/20000)⟩, ⟨46, true, (3169/31250)⟩, ⟨267, true, (7647/31250)⟩, ⟨17, true, (1921/15625)⟩, ⟨127, true, (136213/1000000)⟩, ⟨359, true, (6067/31250)⟩, ⟨456, true, (4709/40000)⟩, ⟨235, true, (92691/200000)⟩, ⟨145, true, (6433/20000)⟩, ⟨234, true, (188893/500000)⟩, ⟨457, true, (2713/20000)⟩, ⟨136, true, (198027/1000000)⟩, ⟨36, true, (36881/200000)⟩, ⟨347, false, (65723/125000)⟩, ⟨269, false, (712921/1000000)⟩, ⟨478, false, (560913/1000000)⟩, ⟨27, true, (7457/62500)⟩, ⟨236, false, (47399/100000)⟩, ⟨149, false, (539877/1000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52600782937/63001000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 24, 25, 26, 28, 35, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 24, [19], ⟨134, false, (13567/20000)⟩⟩, ⟨.polynomial 25, [4], ⟨135, false, (27851/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [39, 48, 16, 65, 25, 53, 24], ⟨367, true, (120679/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [40, 49, 17, 66, 15, 20, 14], ⟨467, true, (113429/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [40, 58, 61, 6, 9, 20, 53], ⟨569, true, (33673/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [41, 59, 62, 7, 20, 15, 53], ⟨167, true, (110859/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,3, true⟩, [31, 47, 62, 19, 34, 40], ⟨237, false, (618367/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,4, true⟩, [32, 48, 63, 20, 64, 40], ⟨247, false, (635687/1000000)⟩⟩]
def state53 : List Endpoint := [⟨247, false, (635687/1000000)⟩, ⟨237, false, (618367/1000000)⟩, ⟨167, true, (110859/1000000)⟩, ⟨569, true, (33673/250000)⟩, ⟨467, true, (113429/1000000)⟩, ⟨367, true, (120679/1000000)⟩, ⟨135, false, (27851/40000)⟩, ⟨134, false, (13567/20000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [40, 25, 59, 62, 6, 38], ⟨156, false, (527673/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,9, false⟩, [8, 20, 31, 63, 49, 47, 70], ⟨69, false, (177249/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, false⟩, [9, 21, 32, 64, 13, 29], ⟨456, true, (118041/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [10, 22, 33, 65, 42, 40], ⟨169, false, (551579/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,7, false⟩, [36, 8, 9, 66, 5, 4], ⟨267, false, (64939/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [43, 59, 61, 34, 21, 78, 13], ⟨37, true, (179501/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [44, 60, 62, 35, 34, 32, 15], ⟨237, true, (392543/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [45, 61, 63, 36, 73, 21], ⟨127, true, (13627/100000)⟩⟩]
def state54 : List Endpoint := [⟨127, true, (13627/100000)⟩, ⟨237, true, (392543/1000000)⟩, ⟨37, true, (179501/500000)⟩, ⟨267, false, (64939/125000)⟩, ⟨169, false, (551579/1000000)⟩, ⟨456, true, (118041/1000000)⟩, ⟨69, false, (177249/250000)⟩, ⟨156, false, (527673/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [46, 62, 64, 37, 48, 15], ⟨347, false, (525663/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [47, 63, 65, 38, 20, 15], ⟨357, false, (404073/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [44, 60, 65, 14, 26, 4, 82], ⟨36, true, (184491/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [7, 60, 62, 13, 38, 8, 68], ⟨457, true, (67887/500000)⟩⟩, ⟨.polynomial 26, [1, 32, 74], ⟨34, true, (378899/1000000)⟩⟩, ⟨.polynomial 0, [23, 78, 75], ⟨234, true, (189279/500000)⟩⟩, ⟨.polynomial 28, [31, 6, 68], ⟨125, true, (165501/500000)⟩⟩, ⟨.polynomial 41, [77, 74, 12], ⟨345, true, (304041/1000000)⟩⟩]
def state55 : List Endpoint := [⟨345, true, (304041/1000000)⟩, ⟨125, true, (165501/500000)⟩, ⟨234, true, (189279/500000)⟩, ⟨34, true, (378899/1000000)⟩, ⟨457, true, (67887/500000)⟩, ⟨36, true, (184491/1000000)⟩, ⟨357, false, (404073/1000000)⟩, ⟨347, false, (525663/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨345, true, (304041/1000000)⟩, ⟨125, true, (165501/500000)⟩, ⟨234, true, (189279/500000)⟩, ⟨34, true, (378899/1000000)⟩, ⟨457, true, (67887/500000)⟩, ⟨357, false, (404073/1000000)⟩, ⟨347, false, (525663/1000000)⟩, ⟨237, true, (392543/1000000)⟩, ⟨37, true, (179501/500000)⟩, ⟨267, false, (64939/125000)⟩, ⟨69, false, (177249/250000)⟩, ⟨156, false, (527673/1000000)⟩, ⟨569, true, (33673/250000)⟩, ⟨467, true, (113429/1000000)⟩, ⟨135, false, (27851/40000)⟩, ⟨134, false, (13567/20000)⟩, ⟨13, true, (19309/62500)⟩, ⟨123, true, (188893/500000)⟩, ⟨269, true, (26919/62500)⟩, ⟨15, true, (19309/62500)⟩, ⟨257, true, (25433/250000)⟩, ⟨137, true, (17653/100000)⟩, ⟨146, true, (3303/20000)⟩, ⟨27, true, (7457/62500)⟩, ⟨145, false, (539877/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (460123/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 14, 15, 19, 20, 22, 23, 24, 25, 28, 31, 33, 34, 35, 51, 54, 56, 59, 60, 63, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 29, [4, 36, 34], ⟨145, true, (160887/500000)⟩⟩, ⟨.polynomial 30, [14, 36, 31], ⟨478, true, (299429/1000000)⟩⟩, ⟨.polynomial 32, [4, 41, 19, 2, 17], ⟨235, true, (29057/62500)⟩⟩, ⟨.polynomial 44, [3, 25, 44, 2, 18], ⟨456, true, (23627/200000)⟩⟩, ⟨.polynomial 35, [20, 3, 23, 46, 18], ⟨14, true, (69387/200000)⟩⟩, ⟨.polynomial 10, [50, 39, 6, 41, 29], ⟨127, true, (3407/25000)⟩⟩, ⟨.polynomial 52, [14, 40, 56, 27, 11], ⟨17, true, (15407/125000)⟩⟩, ⟨.polynomial 54, [7, 0, 6, 15, 49, 57, 21], ⟨47, true, (281187/1000000)⟩⟩]
def state56 : List Endpoint := [⟨47, true, (281187/1000000)⟩, ⟨17, true, (15407/125000)⟩, ⟨127, true, (3407/25000)⟩, ⟨14, true, (69387/200000)⟩, ⟨456, true, (23627/200000)⟩, ⟨235, true, (29057/62500)⟩, ⟨478, true, (299429/1000000)⟩, ⟨145, true, (160887/500000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 55, [8, 2, 7, 15, 50, 28, 22], ⟨247, true, (61629/200000)⟩⟩, ⟨.polynomial 15, [63, 5, 60, 53, 62, 50, 35], ⟨46, true, (50729/500000)⟩⟩, ⟨.polynomial 38, [49, 54, 11, 51, 27, 6, 36], ⟨146, true, (16557/100000)⟩⟩, ⟨.polynomial 46, [14, 45, 11, 4, 62, 47, 39], ⟨137, true, (17677/100000)⟩⟩, ⟨.polynomial 56, [15, 42, 4, 49, 20, 47, 18], ⟨68, true, (22537/125000)⟩⟩, ⟨.polynomial 57, [15, 43, 4, 50, 20, 48, 19], ⟨268, true, (190939/1000000)⟩⟩, ⟨.polynomial 58, [56, 44, 50, 51, 2, 49, 20], ⟨168, true, (32283/250000)⟩⟩, ⟨.polynomial 47, [68, 44, 65, 33, 38, 27, 25], ⟨257, true, (50971/500000)⟩⟩]
def state57 : List Endpoint := [⟨257, true, (50971/500000)⟩, ⟨168, true, (32283/250000)⟩, ⟨268, true, (190939/1000000)⟩, ⟨68, true, (22537/125000)⟩, ⟨137, true, (17677/100000)⟩, ⟨146, true, (16557/100000)⟩, ⟨46, true, (50729/500000)⟩, ⟨247, true, (61629/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 59, [15, 45, 5, 48, 12, 47, 27], ⟨479, true, (13339/125000)⟩⟩, ⟨.polynomial 60, [7, 4, 52], ⟨48, true, (187377/500000)⟩⟩, ⟨.polynomial 53, [68, 11, 52], ⟨15, true, (38657/125000)⟩⟩, ⟨.polynomial 61, [63, 5, 54], ⟨248, true, (376939/1000000)⟩⟩, ⟨.polynomial 20, [4, 14, 54], ⟨125, true, (165611/500000)⟩⟩, ⟨.polynomial 49, [62, 59, 17], ⟨345, true, (60827/200000)⟩⟩, ⟨.polynomial 62, [11, 57, 7], ⟨148, true, (193851/500000)⟩⟩, ⟨.polynomial 63, [59, 6, 54], ⟨149, true, (36589/125000)⟩⟩]
def state58 : List Endpoint := [⟨149, true, (36589/125000)⟩, ⟨148, true, (193851/500000)⟩, ⟨345, true, (60827/200000)⟩, ⟨125, true, (165611/500000)⟩, ⟨248, true, (376939/1000000)⟩, ⟨15, true, (38657/125000)⟩, ⟨48, true, (187377/500000)⟩, ⟨479, true, (13339/125000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨149, true, (36589/125000)⟩, ⟨148, true, (193851/500000)⟩, ⟨345, true, (60827/200000)⟩, ⟨125, true, (165611/500000)⟩, ⟨248, true, (376939/1000000)⟩, ⟨15, true, (38657/125000)⟩, ⟨48, true, (187377/500000)⟩, ⟨68, true, (22537/125000)⟩, ⟨46, true, (50729/500000)⟩, ⟨17, true, (15407/125000)⟩, ⟨14, true, (69387/200000)⟩, ⟨456, true, (23627/200000)⟩, ⟨235, true, (29057/62500)⟩, ⟨478, true, (299429/1000000)⟩, ⟨145, true, (160887/500000)⟩, ⟨234, true, (189279/500000)⟩, ⟨237, true, (392543/1000000)⟩, ⟨267, false, (64939/125000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 11, 14, 17, 19, 20, 21, 22, 23, 26, 31, 33, 49, 51, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 70, 71, 72, 73, 74, 76, 78] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 51, [16, 17], ⟨236, true, (193197/1000000)⟩⟩, ⟨.polynomial 22, [16], ⟨123, true, (189279/500000)⟩⟩, ⟨.polynomial 23, [7], ⟨13, true, (38657/125000)⟩⟩, ⟨.polynomial 24, [17], ⟨134, false, (339113/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [23, 33, 35, 3, 7, 31, 18], ⟨156, true, (881/2500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [23, 16, 31, 34, 2, 15, 10], ⟨16, true, (158353/500000)⟩⟩]
def state59 : List Endpoint := [⟨16, true, (158353/500000)⟩, ⟨156, true, (881/2500)⟩, ⟨134, false, (339113/500000)⟩, ⟨13, true, (38657/125000)⟩, ⟨123, true, (189279/500000)⟩, ⟨236, true, (193197/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-38657/125000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-187377/500000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-189279/500000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-29057/62500),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-189279/500000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-376939/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [((139173/200000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor8 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((339113/500000),[])]
def factor9 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-193851/500000),[])]
def factor10 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-36589/125000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-193197/1000000),[])]
def factor13 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-158353/500000),[])]
def factor14 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-881/2500),[])]
def factor15 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-299429/1000000),[])]
def factor16 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-15407/125000),[])]
def factor18 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-50729/500000),[])]
def factor21 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-22537/125000),[])]
def factor26 : Polynomial := [(1,[5]),(-1,[3])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation31
def factor31 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation32
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation32
def factor32 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation33
def rel : Relation := Relation.quad (4,5,1,8) [6, 7] false
end CoordinateRelation33
def factor33 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), ((32/125),[]), (-1,[11]), (-1,[5, 10]), (1,[3, 10])]
namespace CoordinateRelation34
def rel : Relation := Relation.quad (4,5,9,8) [6] false
end CoordinateRelation34
def factor34 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (-1,[10, 13]), (1,[3, 10]), (1,[11, 12]), (-1,[11])]
def factor35 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-279/1000),[])]
def factor38 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor42 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor43 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor44 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor45 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state59, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (38657/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((38657/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (187377/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((187377/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (189279/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((189279/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (29057/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((29057/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (189279/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((189279/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (376939/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((376939/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (60827/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((60827/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (339113/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((339113/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (193851/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((193851/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (36589/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((36589/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨236, true, (193197/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((193197/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (158353/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((158353/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (881/2500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((881/2500):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (299429/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((299429/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (15407/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((15407/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (50729/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((50729/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (22537/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((22537/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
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
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (4,5,1,8) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation33.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation33.rel.index facts true).getD [] = (CoordinateRelation33.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.rel.terms) hs (by decide +kernel) hr
    unfold factor33
    norm_num [CoordinateRelation33.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,9,8) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation34.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation34.rel.index facts true).getD [] = (CoordinateRelation34.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.rel.terms) hs (by decide +kernel) hr
    unfold factor34
    norm_num [CoordinateRelation34.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨368, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((129069/1000000),(366181/1000000)), ((134209/1000000),(70577/200000)), ((631153/1000000),(849839/1000000)), ((28151/50000),(746091/1000000)), ((28151/50000),(746091/1000000)), ((28151/50000),(411009/500000)), ((343989/500000),(83079/100000)), ((309269/1000000),(495499/1000000)), ((112267/500000),(60551/125000)), ((326109/500000),(204783/250000)), ((410123/500000),1), ((129069/1000000),(20229/62500)), ((134209/1000000),(13843/31250)), ((851499/1000000),1)]

def box0 : Box := [((31/251),(470329/1000000)), ((31/251),(411583/1000000)), ((588417/1000000),(220/251)), ((502741/1000000),(220/251)), ((529671/1000000),(220/251)), ((502741/1000000),(220/251)), ((196679/500000),(220/251)), ((128099/500000),(733331/1000000)), ((166641/1000000),(156321/250000)), ((553123/1000000),(220/251)), ((702049/1000000),1), ((31/251),(56479/125000)), ((31/251),(558181/1000000)), ((743519/1000000),1)]
def cutGroup0 : List Cut := [⟨0,5,true,(238169/500000)⟩, ⟨1,3,true,(498259/1000000)⟩, ⟨2,1,false,(222297/500000)⟩, ⟨2,2,true,(277703/500000)⟩, ⟨2,3,true,(502741/1000000)⟩, ⟨3,1,false,(411583/1000000)⟩, ⟨3,2,true,(588417/1000000)⟩, ⟨4,5,true,(502741/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmpmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(470329/1000000)), ((31/251),(411583/1000000)), ((588417/1000000),(220/251)), ((553559/1000000),(400487/500000)), ((529671/1000000),(782521/1000000)), ((502741/1000000),(858881/1000000)), ((196679/500000),(220/251)), ((128099/500000),(733331/1000000)), ((166641/1000000),(156321/250000)), ((553123/1000000),(220/251)), ((752517/1000000),1), ((31/251),(215981/500000)), ((31/251),(558181/1000000)), ((801729/1000000),1)]
def cutGroup1 : List Cut := [⟨5,3,true,(553559/1000000)⟩, ⟨5,11,false,(446441/1000000)⟩, ⟨6,10,true,(752517/1000000)⟩, ⟨7,4,false,(782521/1000000)⟩, ⟨8,3,false,(400487/500000)⟩, ⟨9,11,false,(215981/500000)⟩, ⟨10,13,true,(801729/1000000)⟩, ⟨11,5,false,(858881/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(470329/1000000)), ((31/251),(411583/1000000)), ((588417/1000000),(220/251)), ((553559/1000000),(400487/500000)), ((529671/1000000),(782521/1000000)), ((502741/1000000),(858881/1000000)), ((26917/62500),(220/251)), ((256573/1000000),(330141/500000)), ((167609/1000000),(137607/250000)), ((302129/500000),(858881/1000000)), ((752517/1000000),1), ((31/251),(215981/500000)), ((31/251),(558181/1000000)), ((801729/1000000),1)]
def cutGroup2 : List Cut := [⟨12,7,true,(256573/1000000)⟩, ⟨13,6,true,(26917/62500)⟩, ⟨14,7,false,(330141/500000)⟩, ⟨15,8,false,(292803/500000)⟩, ⟨16,9,false,(858881/1000000)⟩, ⟨17,8,true,(167609/1000000)⟩, ⟨18,9,true,(302129/500000)⟩, ⟨19,8,false,(137607/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(470329/1000000)), ((31/251),(411583/1000000)), ((588417/1000000),(220/251)), ((553559/1000000),(400487/500000)), ((529671/1000000),(782521/1000000)), ((553559/1000000),(858881/1000000)), ((323613/500000),(220/251)), ((303801/1000000),(116401/200000)), ((43301/200000),(137607/250000)), ((302129/500000),(858881/1000000)), ((752517/1000000),1), ((31/251),(215981/500000)), ((31/251),(558181/1000000)), ((801729/1000000),1)]
def cutGroup3 : List Cut := [⟨20,7,false,(16467/25000)⟩, ⟨21,8,true,(86923/500000)⟩, ⟨22,6,true,(260189/500000)⟩, ⟨22,7,false,(116401/200000)⟩, ⟨23,8,true,(43301/200000)⟩, ⟨24,6,true,(323613/500000)⟩, ⟨25,7,true,(303801/1000000)⟩, ⟨26,5,true,(553559/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(403407/1000000)), ((63233/500000),(101137/250000)), ((588417/1000000),(34509/40000)), ((553559/1000000),(782521/1000000)), ((553559/1000000),(782521/1000000)), ((553559/1000000),(858881/1000000)), ((323613/500000),(220/251)), ((303801/1000000),(116401/200000)), ((43301/200000),(137607/250000)), ((302129/500000),(858881/1000000)), ((752517/1000000),1), ((31/251),(358219/1000000)), ((63233/500000),(558181/1000000)), ((801729/1000000),1)]
def cutGroup4 : List Cut := [⟨27,2,false,(34509/40000)⟩, ⟨28,12,true,(63233/500000)⟩, ⟨29,1,true,(63233/500000)⟩, ⟨30,3,false,(782521/1000000)⟩, ⟨30,4,true,(553559/1000000)⟩, ⟨31,0,false,(403407/1000000)⟩, ⟨32,1,false,(101137/250000)⟩, ⟨33,11,false,(358219/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((63157/500000),(403407/1000000)), ((2539/20000),(189479/500000)), ((610717/1000000),(34509/40000)), ((553559/1000000),(782521/1000000)), ((553559/1000000),(782521/1000000)), ((553559/1000000),(858881/1000000)), ((323613/500000),(220/251)), ((303801/1000000),(116401/200000)), ((43301/200000),(137607/250000)), ((302129/500000),(858881/1000000)), ((752517/1000000),1), ((126397/1000000),(358219/1000000)), ((2539/20000),(92637/200000)), ((801729/1000000),1)]
def cutGroup5 : List Cut := [⟨34,12,false,(100603/200000)⟩, ⟨35,0,true,(63157/500000)⟩, ⟨36,1,true,(2539/20000)⟩, ⟨37,12,false,(92637/200000)⟩, ⟨38,12,true,(2539/20000)⟩, ⟨39,11,true,(126397/1000000)⟩, ⟨2,1,false,(189479/500000)⟩, ⟨2,2,true,(610717/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((63157/500000),(403407/1000000)), ((2539/20000),(189479/500000)), ((610717/1000000),(858259/1000000)), ((279073/500000),(189423/250000)), ((553559/1000000),(763273/1000000)), ((553559/1000000),(417987/500000)), ((323613/500000),(220/251)), ((303801/1000000),(116401/200000)), ((43301/200000),(137607/250000)), ((302129/500000),(858881/1000000)), ((396221/500000),1), ((126397/1000000),(87693/250000)), ((2539/20000),(92637/200000)), ((846853/1000000),1)]
def cutGroup6 : List Cut := [⟨5,3,true,(279073/500000)⟩, ⟨5,11,false,(87693/250000)⟩, ⟨6,2,false,(858259/1000000)⟩, ⟨6,10,true,(396221/500000)⟩, ⟨7,4,false,(763273/1000000)⟩, ⟨8,3,false,(189423/250000)⟩, ⟨10,5,false,(417987/500000)⟩, ⟨10,13,true,(846853/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((63157/500000),(403407/1000000)), ((2539/20000),(189479/500000)), ((610717/1000000),(858259/1000000)), ((279073/500000),(189423/250000)), ((553559/1000000),(763273/1000000)), ((553559/1000000),(417987/500000)), ((323613/500000),(425009/500000)), ((303801/1000000),(104201/200000)), ((4399/20000),(510423/1000000)), ((10118/15625),(832417/1000000)), ((396221/500000),1), ((126397/1000000),(87693/250000)), ((2539/20000),(92637/200000)), ((846853/1000000),1)]
def cutGroup7 : List Cut := [⟨40,6,false,(213171/250000)⟩, ⟨41,6,false,(425009/500000)⟩, ⟨16,9,false,(106731/125000)⟩, ⟨42,9,false,(832417/1000000)⟩, ⟨18,9,true,(10118/15625)⟩, ⟨19,8,false,(510423/1000000)⟩, ⟨22,7,false,(104201/200000)⟩, ⟨23,8,true,(4399/20000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((127169/1000000),(403407/1000000)), ((65603/500000),(189479/500000)), ((610717/1000000),(106563/125000)), ((279073/500000),(189423/250000)), ((553559/1000000),(763273/1000000)), ((279073/500000),(417987/500000)), ((673937/1000000),(425009/500000)), ((61333/200000),(104201/200000)), ((4399/20000),(510423/1000000)), ((10118/15625),(832417/1000000)), ((396221/500000),1), ((127169/1000000),(87693/250000)), ((65603/500000),(92637/200000)), ((846853/1000000),1)]
def cutGroup8 : List Cut := [⟨24,6,true,(673937/1000000)⟩, ⟨25,7,true,(61333/200000)⟩, ⟨26,5,true,(279073/500000)⟩, ⟨43,0,true,(127169/1000000)⟩, ⟨44,11,true,(127169/1000000)⟩, ⟨27,2,false,(106563/125000)⟩, ⟨28,12,true,(65603/500000)⟩, ⟨29,1,true,(65603/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((64467/500000),(95887/250000)), ((65767/500000),(189479/500000)), ((610717/1000000),(106563/125000)), ((279073/500000),(189423/250000)), ((279073/500000),(763273/1000000)), ((279073/500000),(417987/500000)), ((673937/1000000),(425009/500000)), ((61333/200000),(104201/200000)), ((4399/20000),(510423/1000000)), ((10118/15625),(832417/1000000)), ((396221/500000),1), ((4031/31250),(344171/1000000)), ((65767/500000),(13843/31250)), ((846853/1000000),1)]
def cutGroup9 : List Cut := [⟨30,4,true,(279073/500000)⟩, ⟨31,0,false,(95887/250000)⟩, ⟨33,11,false,(344171/1000000)⟩, ⟨35,0,true,(64467/500000)⟩, ⟨36,1,true,(65767/500000)⟩, ⟨37,12,false,(13843/31250)⟩, ⟨38,12,true,(65767/500000)⟩, ⟨39,11,true,(4031/31250)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((64467/500000),(95887/250000)), ((65767/500000),(70577/200000)), ((631153/1000000),(213019/250000)), ((28151/50000),(748401/1000000)), ((279073/500000),(746091/1000000)), ((279073/500000),(417987/500000)), ((673937/1000000),(425009/500000)), ((61333/200000),(104201/200000)), ((4399/20000),(510423/1000000)), ((10118/15625),(832417/1000000)), ((816687/1000000),1), ((4031/31250),(20229/62500)), ((65767/500000),(13843/31250)), ((846853/1000000),1)]
def cutGroup10 : List Cut := [⟨2,1,false,(70577/200000)⟩, ⟨2,2,true,(631153/1000000)⟩, ⟨5,3,true,(28151/50000)⟩, ⟨5,11,false,(20229/62500)⟩, ⟨6,2,false,(213019/250000)⟩, ⟨6,10,true,(816687/1000000)⟩, ⟨7,4,false,(746091/1000000)⟩, ⟨8,3,false,(748401/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((64467/500000),(95887/250000)), ((65767/500000),(70577/200000)), ((631153/1000000),(213019/250000)), ((28151/50000),(748401/1000000)), ((279073/500000),(746091/1000000)), ((279073/500000),(411009/500000)), ((673937/1000000),(83079/100000)), ((61333/200000),(104201/200000)), ((4399/20000),(60551/125000)), ((326109/500000),(204783/250000)), ((410123/500000),1), ((4031/31250),(20229/62500)), ((65767/500000),(13843/31250)), ((851499/1000000),1)]
def cutGroup11 : List Cut := [⟨10,5,false,(411009/500000)⟩, ⟨10,13,true,(851499/1000000)⟩, ⟨45,10,true,(410123/500000)⟩, ⟨40,6,false,(849857/1000000)⟩, ⟨41,6,false,(83079/100000)⟩, ⟨42,9,false,(204783/250000)⟩, ⟨18,9,true,(326109/500000)⟩, ⟨19,8,false,(60551/125000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((129069/1000000),(95887/250000)), ((65767/500000),(70577/200000)), ((631153/1000000),(849839/1000000)), ((28151/50000),(748401/1000000)), ((279073/500000),(746091/1000000)), ((28151/50000),(411009/500000)), ((343989/500000),(83079/100000)), ((309269/1000000),(495499/1000000)), ((112267/500000),(60551/125000)), ((326109/500000),(204783/250000)), ((410123/500000),1), ((129069/1000000),(20229/62500)), ((65767/500000),(13843/31250)), ((851499/1000000),1)]
def cutGroup12 : List Cut := [⟨22,7,false,(495499/1000000)⟩, ⟨23,8,true,(112267/500000)⟩, ⟨24,6,true,(343989/500000)⟩, ⟨25,7,true,(309269/1000000)⟩, ⟨26,5,true,(28151/50000)⟩, ⟨43,0,true,(129069/1000000)⟩, ⟨44,11,true,(129069/1000000)⟩, ⟨27,2,false,(849839/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨28,12,true,(134209/1000000)⟩, ⟨29,1,true,(134209/1000000)⟩, ⟨30,3,false,(746091/1000000)⟩, ⟨30,4,true,(28151/50000)⟩, ⟨31,0,false,(366181/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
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
  have hbox := refineBox_sound hbox hf cutCheck11
  have hbox := refineBox_sound hbox hf cutCheck12
  have hbox := refineBox_sound hbox hf cutCheck13
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : BoundsRmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBEP hBQS hCFP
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
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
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
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  exact coordinate_bounds p hbox hs hstate59


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,9,6) false, Bracket.fact (8,9,7) true, Bracket.fact (5,7,8) true, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,6,8) false, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-101265201541/500000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-52550639063/200000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-1275069459/12500000000))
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
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((13830619687/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-69150834159/250000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-12208360859/50000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-303404152329/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,4,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((-70129910103/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,5,6) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((35260373601/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,5,7) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-11912018077/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,1,6) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-31162779153/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,1,7) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((13288215831/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,6,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-120345676999/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (2,6,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-131125998213/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (2,7,8) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-22733769861/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (3,5,7) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (3,6,9) true) := by
    apply Bracket.fact_intro (3,6,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 false
            [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((36030886853/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (3,6,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-67521/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (4,1,6) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-498460389/5000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (5,7,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 3) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 4 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 3 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 8 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,9,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (8,9,7) true
    change 0 < sarea (W 8) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (8,9,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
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
  exact ht20

def seeds : List Endpoint := [⟨489, false, (144963313197/250000000000)⟩, ⟨149, false, (21849/50000)⟩, ⟨148, false, (315335090979/500000000000)⟩, ⟨458, false, (157633715973/500000000000)⟩, ⟨145, false, (21849/50000)⟩, ⟨139, false, (31038349687/50000000000)⟩, ⟨349, false, (46225777869/62500000000)⟩, ⟨345, false, (419680418103/1000000000000)⟩, ⟨258, false, (810444793041/1000000000000)⟩, ⟨125, false, (169026852427/250000000000)⟩, ⟨249, false, (865791/1000000)⟩, ⟨248, false, (267106047201/500000000000)⟩, ⟨245, false, (31218091539/50000000000)⟩, ⟨239, false, (71563/100000)⟩, ⟨235, false, (71563/100000)⟩, ⟨234, false, (53392510233/100000000000)⟩, ⟨69, false, (69937630369/100000000000)⟩, ⟨58, false, (870931/1000000)⟩, ⟨15, false, (517003012359/1000000000000)⟩, ⟨49, false, (812690870241/1000000000000)⟩, ⟨48, false, (308511/500000)⟩, ⟨14, false, (692949/1000000)⟩, ⟨45, false, (31330395399/50000000000)⟩, ⟨39, false, (797325599453/1000000000000)⟩, ⟨36, false, (5232946741/12500000000)⟩, ⟨13, false, (588895085211/1000000000000)⟩, ⟨34, false, (68904333449/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (106643073163/250000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (24748998237/250000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (287573223803/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (151841334359/500000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (28151/50000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (131125998213/500000000000)⟩, ⟨267, true, (153384171297/1000000000000)⟩, ⟨125, true, (18781908461/50000000000)⟩, ⟨247, true, (303404152329/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (28151/50000)⟩, ⟨245, true, (176873771127/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (12208360859/50000000000)⟩, ⟨67, true, (67072244721/500000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (271912710407/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (35037156819/100000000000)⟩, ⟨38, true, (49425737779/500000000000)⟩, ⟨35, true, (606203989927/1000000000000)⟩, ⟨34, true, (402958475503/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (189555206959/1000000000000)⟩, ⟨24, true, (187309129759/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false (144963313197/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((144963313197/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (21849/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((21849/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (315335090979/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((315335090979/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (157633715973/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((157633715973/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (21849/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((21849/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (31038349687/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((31038349687/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (46225777869/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((46225777869/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (419680418103/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((419680418103/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (810444793041/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((810444793041/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (169026852427/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((169026852427/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (865791/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((865791/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (267106047201/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((267106047201/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (31218091539/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((31218091539/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (71563/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((71563/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (71563/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((71563/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (53392510233/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((53392510233/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (69937630369/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((69937630369/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (870931/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((870931/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (517003012359/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((517003012359/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (812690870241/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((812690870241/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (308511/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((308511/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (692949/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((692949/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (31330395399/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((31330395399/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (797325599453/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((797325599453/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (5232946741/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((5232946741/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (588895085211/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((588895085211/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (68904333449/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((68904333449/100000000000))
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
    floor_seed hs (5,1,8) true (106643073163/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-106643073163/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (24748998237/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-24748998237/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (287573223803/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-287573223803/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (151841334359/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-151841334359/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (28151/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-28151/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,7,8) false (131125998213/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
              [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-131125998213/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,6,7) true (153384171297/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 7 false
              [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7])] ((-153384171297/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,5,1) true (18781908461/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-18781908461/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,7) true (303404152329/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
              [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-303404152329/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (28151/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-28151/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (176873771127/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-176873771127/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,7,8) false (12208360859/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
              [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-12208360859/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,6,7) true (67072244721/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 7 false
              [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8])] ((-67072244721/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (271912710407/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-271912710407/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (35037156819/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-35037156819/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (49425737779/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-49425737779/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (606203989927/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-606203989927/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (402958475503/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-402958475503/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (189555206959/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-189555206959/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (187309129759/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-187309129759/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,4,5⟩
def clause : Clause := [[(-1,[23, 345]), (1,[34, 235]), (-1,[35, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,5,6,8⟩
def clause : Clause := [[(-1,[35, 368]), (1,[36, 358]), (-1,[38, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(1,[345, 136]), (-1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,3,5,6⟩
def clause : Clause := [[(1,[234, 456]), (-1,[245, 346]), (-1,[246, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,3,6,7⟩
def clause : Clause := [[(1,[234, 467]), (-1,[246, 347]), (-1,[247, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,4,1,7⟩
def clause : Clause := [[(-1,[45, 157]), (1,[15, 457]), (-1,[57, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(1,[15, 578]), (-1,[57, 158]), (-1,[58, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [[(-1,[12, 145]), (1,[14, 125]), (-1,[15, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨7,4,5,1,8⟩
def clause : Clause := [[(1,[457, 178]), (-1,[147, 578]), (-1,[478, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨8,2,3,6,9⟩
def clause : Clause := [[(-1,[238, 689]), (1,[268, 389]), (-1,[289, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 4 0 6 8 9
def clause : Clause := [[(1,[68, 349]), (-1,[689, 34]), (-1,[89, 346]), (-1,[69, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 4 1 6 8 9
def clause : Clause := [[(1,[168, 349]), (-1,[689, 134]), (-1,[189, 346]), (-1,[169, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 0 6 7 9
def clause : Clause := [[(1,[67, 149]), (-1,[679, 14]), (-1,[79, 146]), (-1,[69, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(1,[267, 149]), (-1,[679, 124]), (-1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 8 9 2 3 4 6
def clause : Clause := [[(-1,[234, 689]), (-1,[346, 289]), (-1,[246, 389]), (1,[236, 489])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (1,[478]), (-1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.supportPent (8,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (-1,[356, 138]), (1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨1,4,5,7,8⟩
def clause : Clause := [[(1,[145, 178]), (-1,[147, 158]), (-1,[148, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨6,3,4,5,1⟩
def clause : Clause := [[(-1,[346, 156]), (-1,[356, 146]), (1,[136, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(-1,[37, 157]), (-1,[57, 137]), (1,[17, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 0 7 3 5 1 6
def clause : Clause := [[(1,[135, 67]), (-1,[156, 37]), (-1,[136, 57]), (-1,[356, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 4 1 6 7 8
def clause : Clause := [[(-1,[167, 348]), (-1,[678, 134]), (-1,[178, 346]), (1,[168, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(-1,[34, 678]), (1,[347, 68]), (-1,[47, 368]), (-1,[37, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 6 8 2 3 4 1
def clause : Clause := [[(-1,[234, 168]), (1,[134, 268]), (-1,[124, 368]), (-1,[123, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 6 8 3 4 1 7
def clause : Clause := [[(-1,[134, 678]), (-1,[147, 368]), (-1,[137, 468]), (1,[347, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨3,2,1,6,8⟩
def clause : Clause := [[(-1,[123, 368]), (1,[236, 138]), (-1,[238, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨3,2,6,7,8⟩
def clause : Clause := [[(1,[236, 378]), (-1,[237, 368]), (-1,[238, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (-1,[124, 347]), (1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨6,3,4,7,8⟩
def clause : Clause := [[(-1,[346, 678]), (1,[367, 468]), (-1,[368, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(-1,[347, 157]), (-1,[357, 147]), (1,[137, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 2 4 3 6 7 8
def clause : Clause := [[(1,[367, 248]), (-1,[678, 234]), (-1,[378, 246]), (-1,[368, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 3 6 2 4 5 1
def clause : Clause := [[(1,[245, 136]), (-1,[145, 236]), (-1,[125, 346]), (-1,[124, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 4 6 2 3 5 1
def clause : Clause := [[(1,[235, 146]), (-1,[135, 246]), (-1,[125, 346]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (-1,[134, 57]), (1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 1 7 0 3 4 5
def clause : Clause := [[(-1,[34, 157]), (-1,[345, 17]), (1,[45, 137]), (-1,[35, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨5,2,3,4,1⟩
def clause : Clause := [[(-1,[235, 145]), (1,[245, 135]), (-1,[125, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨1,0,2,6,9⟩
def clause : Clause := [[(-1,[12, 169]), (1,[16, 129]), (-1,[19, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨1,2,3,4,5⟩
def clause : Clause := [[(-1,[123, 145]), (1,[124, 135]), (-1,[125, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨7,0,3,4,8⟩
def clause : Clause := [[(-1,[37, 478]), (-1,[47, 378]), (1,[78, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨7,0,4,1,8⟩
def clause : Clause := [[(1,[47, 178]), (-1,[17, 478]), (-1,[78, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨7,2,3,5,1⟩
def clause : Clause := [[(-1,[237, 157]), (-1,[257, 137]), (1,[127, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨7,5,1,6,9⟩
def clause : Clause := [[(-1,[157, 679]), (1,[567, 179]), (-1,[579, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (1,[135, 247]), (-1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 1 6 2 3 5 8
def clause : Clause := [[(-1,[235, 168]), (-1,[358, 126]), (1,[258, 136]), (-1,[238, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 6 8 2 3 4 7
def clause : Clause := [[(-1,[234, 678]), (1,[347, 268]), (-1,[247, 368]), (-1,[237, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (1,6,7,9)
def clause : Clause := [[(-1,[167]), (-1,[179]), (1,[169]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨2,3,4,5,1⟩
def clause : Clause := [[(-1,[234, 125]), (1,[235, 124]), (-1,[123, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨3,0,4,5,1⟩
def clause : Clause := [[(-1,[34, 135]), (1,[35, 134]), (-1,[13, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨3,1,6,7,8⟩
def clause : Clause := [[(1,[136, 378]), (-1,[137, 368]), (-1,[138, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨4,3,5,1,6⟩
def clause : Clause := [[(-1,[345, 146]), (1,[134, 456]), (-1,[346, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(-1,[25, 457]), (1,[45, 257]), (-1,[57, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨5,0,3,1,6⟩
def clause : Clause := [[(-1,[35, 156]), (-1,[15, 356]), (1,[56, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(-1,[235, 157]), (1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(-1,[345, 157]), (1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(-1,[13, 156]), (-1,[15, 136]), (1,[16, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨1,2,3,4,8⟩
def clause : Clause := [[(-1,[123, 148]), (-1,[124, 138]), (1,[128, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(-1,[123, 156]), (-1,[125, 136]), (1,[126, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(-1,[26, 456]), (1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [[(1,[36, 146]), (-1,[46, 136]), (-1,[16, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨6,0,3,1,7⟩
def clause : Clause := [[(-1,[36, 167]), (-1,[16, 367]), (1,[67, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨6,0,3,7,8⟩
def clause : Clause := [[(-1,[36, 678]), (-1,[67, 368]), (1,[68, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨6,0,1,8,9⟩
def clause : Clause := [[(-1,[16, 689]), (-1,[68, 169]), (1,[69, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨6,2,3,1,7⟩
def clause : Clause := [[(-1,[236, 167]), (-1,[126, 367]), (1,[267, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨6,2,3,1,8⟩
def clause : Clause := [[(-1,[236, 168]), (-1,[126, 368]), (1,[268, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨6,2,3,7,8⟩
def clause : Clause := [[(-1,[236, 678]), (-1,[267, 368]), (1,[268, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (1,[256, 146]), (-1,[126, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨6,2,1,8,9⟩
def clause : Clause := [[(-1,[126, 689]), (-1,[268, 169]), (1,[269, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨6,3,4,1,7⟩
def clause : Clause := [[(-1,[346, 167]), (1,[136, 467]), (-1,[367, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨6,3,4,1,8⟩
def clause : Clause := [[(-1,[346, 168]), (1,[136, 468]), (-1,[368, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨6,3,1,7,8⟩
def clause : Clause := [[(-1,[136, 678]), (1,[367, 168]), (-1,[368, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(-1,[27, 357]), (1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨7,2,3,4,5⟩
def clause : Clause := [[(-1,[237, 457]), (1,[247, 357]), (-1,[257, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨7,2,3,4,8⟩
def clause : Clause := [[(-1,[237, 478]), (-1,[247, 378]), (1,[278, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨8,2,3,1,6⟩
def clause : Clause := [[(-1,[238, 168]), (-1,[128, 368]), (1,[268, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨8,2,3,6,7⟩
def clause : Clause := [[(-1,[238, 678]), (1,[268, 378]), (-1,[278, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 0 5 2 3 4 1
def clause : Clause := [[(-1,[234, 15]), (-1,[134, 25]), (1,[124, 35]), (-1,[123, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 0 5 2 4 1 8
def clause : Clause := [[(1,[124, 58]), (-1,[148, 25]), (-1,[128, 45]), (-1,[248, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 0 5 2 4 6 8
def clause : Clause := [[(-1,[246, 58]), (-1,[468, 25]), (-1,[268, 45]), (1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(1,[136, 58]), (-1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 0 5 3 6 7 8
def clause : Clause := [[(1,[367, 58]), (-1,[678, 35]), (-1,[378, 56]), (-1,[368, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 0 1 3 4 6 7
def clause : Clause := [[(-1,[346, 17]), (-1,[467, 13]), (-1,[367, 14]), (1,[347, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 0 6 2 3 5 8
def clause : Clause := [[(-1,[235, 68]), (-1,[358, 26]), (1,[258, 36]), (-1,[238, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C40.terms (by simpa [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C41.terms (by simpa [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C42.terms (by
      have h := p.upper_area.1
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have h := p.upper_area.2
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [63, 61, 29], ⟨69, true, (20009/62500)⟩⟩, ⟨.polynomial 1, [63, 62, 28], ⟨89, true, (430167/1000000)⟩⟩, ⟨.polynomial 2, [17, 58, 50], ⟨236, false, (173963/500000)⟩⟩, ⟨.polynomial 3, [14, 59, 42], ⟨268, false, (348213/1000000)⟩⟩, ⟨.polynomial 4, [57, 55, 33], ⟨269, true, (42423/125000)⟩⟩, ⟨.polynomial 5, [57, 56, 32], ⟨289, true, (448251/1000000)⟩⟩, ⟨.polynomial 6, [48, 46, 43], ⟨145, true, (56999/200000)⟩⟩, ⟨.polynomial 6, [11, 47, 44], ⟨457, false, (12549/50000)⟩⟩]
def state0 : List Endpoint := [⟨457, false, (12549/50000)⟩, ⟨145, true, (56999/200000)⟩, ⟨289, true, (448251/1000000)⟩, ⟨269, true, (42423/125000)⟩, ⟨268, false, (348213/1000000)⟩, ⟨236, false, (173963/500000)⟩, ⟨89, true, (430167/1000000)⟩, ⟨69, true, (20009/62500)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [83, 58, 78, 68, 34], ⟨235, true, (141557/500000)⟩⟩, ⟨.polynomial 8, [80, 53, 79, 57, 16], ⟨36, true, (223627/1000000)⟩⟩, ⟨.polynomial 9, [80, 53, 79, 54, 34], ⟨358, true, (39157/250000)⟩⟩, ⟨.polynomial 10, [60, 55, 59, 56, 18], ⟨136, true, (126107/500000)⟩⟩, ⟨.polynomial 11, [70, 60, 68, 62, 27], ⟨456, true, (110213/1000000)⟩⟩, ⟨.polynomial 12, [70, 61, 69, 62, 28], ⟨146, true, (39227/200000)⟩⟩, ⟨.polynomial 13, [70, 61, 69, 62, 29], ⟨467, true, (105743/1000000)⟩⟩, ⟨.polynomial 14, [85, 52, 81, 60, 33], ⟨357, true, (26563/125000)⟩⟩]
def state1 : List Endpoint := [⟨357, true, (26563/125000)⟩, ⟨467, true, (105743/1000000)⟩, ⟨146, true, (39227/200000)⟩, ⟨456, true, (110213/1000000)⟩, ⟨136, true, (126107/500000)⟩, ⟨358, true, (39157/250000)⟩, ⟨36, true, (223627/1000000)⟩, ⟨235, true, (141557/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [84, 53, 82, 9, 34], ⟨457, true, (114291/1000000)⟩⟩, ⟨.polynomial 16, [83, 53, 82, 54, 35], ⟨578, true, (174557/1000000)⟩⟩, ⟨.polynomial 17, [90, 11, 85, 75, 27], ⟨14, true, (54307/200000)⟩⟩, ⟨.polynomial 18, [0, 56, 86, 59, 23], ⟨17, true, (117167/1000000)⟩⟩, ⟨.polynomial 19, [77, 57, 74, 60, 24], ⟨127, true, (199769/1000000)⟩⟩, ⟨.polynomial 20, [70, 58, 66, 61, 25], ⟨137, true, (242229/1000000)⟩⟩, ⟨.polynomial 21, [62, 4, 60, 59, 14], ⟨178, true, (2626/15625)⟩⟩, ⟨.polynomial 22, [82, 51, 17, 66, 19], ⟨389, true, (36139/250000)⟩⟩]
def state2 : List Endpoint := [⟨389, true, (36139/250000)⟩, ⟨178, true, (2626/15625)⟩, ⟨137, true, (242229/1000000)⟩, ⟨127, true, (199769/1000000)⟩, ⟨17, true, (117167/1000000)⟩, ⟨14, true, (54307/200000)⟩, ⟨578, true, (174557/1000000)⟩, ⟨457, true, (114291/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [52, 95, 22, 72, 23, 70, 30], ⟨68, true, (145013/1000000)⟩⟩, ⟨.polynomial 24, [53, 74, 56, 73, 58, 71, 31], ⟨168, true, (70479/500000)⟩⟩, ⟨.polynomial 25, [55, 7, 87, 12, 25, 66, 27], ⟨67, true, (83833/500000)⟩⟩, ⟨.polynomial 26, [56, 84, 78, 13, 22, 67, 28], ⟨267, true, (46759/200000)⟩⟩, ⟨.polynomial 27, [103, 15, 98, 84, 101, 76, 42], ⟨46, true, (14717/125000)⟩⟩, ⟨.polynomial 28, [103, 66, 86, 95, 101, 12, 50], ⟨257, true, (116039/1000000)⟩⟩, ⟨.polynomial 29, [90, 58, 78, 24, 86, 6, 30], ⟨236, true, (5593/40000)⟩⟩, ⟨.polynomial 30, [21, 2, 79], ⟨34, true, (434363/1000000)⟩⟩]
def state3 : List Endpoint := [⟨34, true, (434363/1000000)⟩, ⟨236, true, (5593/40000)⟩, ⟨257, true, (116039/1000000)⟩, ⟨46, true, (14717/125000)⟩, ⟨267, true, (46759/200000)⟩, ⟨67, true, (83833/500000)⟩, ⟨168, true, (70479/500000)⟩, ⟨68, true, (145013/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨34, true, (434363/1000000)⟩, ⟨236, true, (5593/40000)⟩, ⟨257, true, (116039/1000000)⟩, ⟨46, true, (14717/125000)⟩, ⟨267, true, (46759/200000)⟩, ⟨67, true, (83833/500000)⟩, ⟨168, true, (70479/500000)⟩, ⟨68, true, (145013/1000000)⟩, ⟨178, true, (2626/15625)⟩, ⟨137, true, (242229/1000000)⟩, ⟨127, true, (199769/1000000)⟩, ⟨17, true, (117167/1000000)⟩, ⟨578, true, (174557/1000000)⟩, ⟨457, true, (114291/1000000)⟩, ⟨357, true, (26563/125000)⟩, ⟨467, true, (105743/1000000)⟩, ⟨146, true, (39227/200000)⟩, ⟨456, true, (110213/1000000)⟩, ⟨136, true, (126107/500000)⟩, ⟨358, true, (39157/250000)⟩, ⟨235, true, (141557/500000)⟩, ⟨236, false, (173963/500000)⟩, ⟨149, false, (21849/50000)⟩, ⟨148, false, (315335090979/500000000000)⟩, ⟨458, false, (157633715973/500000000000)⟩, ⟨145, false, (21849/50000)⟩, ⟨139, false, (31038349687/50000000000)⟩, ⟨345, false, (419680418103/1000000000000)⟩, ⟨258, false, (810444793041/1000000000000)⟩, ⟨249, false, (865791/1000000)⟩, ⟨248, false, (267106047201/500000000000)⟩, ⟨245, false, (31218091539/50000000000)⟩, ⟨239, false, (71563/100000)⟩, ⟨235, false, (71563/100000)⟩, ⟨234, false, (53392510233/100000000000)⟩, ⟨69, false, (69937630369/100000000000)⟩, ⟨58, false, (870931/1000000)⟩, ⟨15, false, (517003012359/1000000000000)⟩, ⟨49, false, (812690870241/1000000000000)⟩, ⟨48, false, (308511/500000)⟩, ⟨14, false, (692949/1000000)⟩, ⟨45, false, (31330395399/50000000000)⟩, ⟨39, false, (797325599453/1000000000000)⟩, ⟨13, false, (588895085211/1000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (287573223803/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (28151/50000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (28151/50000)⟩, ⟨245, true, (176873771127/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (35037156819/100000000000)⟩, ⟨38, true, (49425737779/500000000000)⟩, ⟨35, true, (606203989927/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (189555206959/1000000000000)⟩, ⟨24, true, (187309129759/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 29, 33, 34, 35, 36, 37, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 60, 61, 62, 64, 66, 67, 69, 71, 72, 73, 75, 76, 77, 78, 80, 81, 83, 88, 89, 90, 91, 93, 96, 98, 100, 101, 102, 104, 105, 106, 107] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [67, 11, 50], ⟨15, true, (303167/1000000)⟩⟩, ⟨.polynomial 32, [2, 62, 59], ⟨234, true, (13033/40000)⟩⟩, ⟨.polynomial 33, [4, 12, 52], ⟨125, true, (51101/125000)⟩⟩, ⟨.polynomial 34, [61, 58, 20], ⟨345, true, (296213/1000000)⟩⟩, ⟨.polynomial 35, [17, 56, 54], ⟨145, true, (300291/1000000)⟩⟩, ⟨.polynomial 36, [21, 56, 11], ⟨148, true, (430093/1000000)⟩⟩, ⟨.polynomial 37, [21, 57, 52], ⟨478, true, (291743/1000000)⟩⟩, ⟨.polynomial 38, [57, 19, 15], ⟨158, true, (435621/1000000)⟩⟩]
def state4 : List Endpoint := [⟨158, true, (435621/1000000)⟩, ⟨478, true, (291743/1000000)⟩, ⟨148, true, (430093/1000000)⟩, ⟨145, true, (300291/1000000)⟩, ⟨345, true, (296213/1000000)⟩, ⟨125, true, (51101/125000)⟩, ⟨234, true, (13033/40000)⟩, ⟨15, true, (303167/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [1, 32], ⟨578, true, (201833/1000000)⟩⟩, ⟨.polynomial 40, [7], ⟨123, true, (13033/40000)⟩⟩, ⟨.polynomial 41, [9], ⟨13, true, (303167/1000000)⟩⟩, ⟨.polynomial 42, [6], ⟨134, false, (699709/1000000)⟩⟩, ⟨.polynomial 43, [8], ⟨135, false, (703787/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [52, 64, 20, 16, 87, 11, 77], ⟨236, true, (73859/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [51, 64, 25, 81, 17, 31, 30], ⟨467, true, (63511/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [50, 60, 80, 20, 83, 32, 68], ⟨457, true, (129513/1000000)⟩⟩]
def state5 : List Endpoint := [⟨457, true, (129513/1000000)⟩, ⟨467, true, (63511/500000)⟩, ⟨236, true, (73859/500000)⟩, ⟨135, false, (703787/1000000)⟩, ⟨134, false, (699709/1000000)⟩, ⟨13, true, (303167/1000000)⟩, ⟨123, true, (13033/40000)⟩, ⟨578, true, (201833/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 2,8, true⟩, [50, 74, 77, 2, 80, 46], ⟨268, false, (165957/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,9, false⟩, [51, 75, 78, 3, 49, 46], ⟨269, false, (688831/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [52, 76, 79, 4, 8, 6], ⟨136, false, (99801/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [53, 77, 80, 5, 82, 15], ⟨456, true, (113211/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [54, 78, 81, 6, 22, 34, 4], ⟨567, true, (136569/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [55, 79, 82, 7, 31, 30, 73], ⟨167, true, (13759/100000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [4, 67, 82, 26, 85, 2, 75], ⟨457, true, (32733/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,9, false⟩, [11, 39, 41, 81, 65, 61, 89], ⟨69, false, (688007/1000000)⟩⟩]
def state6 : List Endpoint := [⟨69, false, (688007/1000000)⟩, ⟨457, true, (32733/250000)⟩, ⟨167, true, (13759/100000)⟩, ⟨567, true, (136569/1000000)⟩, ⟨456, true, (113211/1000000)⟩, ⟨136, false, (99801/250000)⟩, ⟨269, false, (688831/1000000)⟩, ⟨268, false, (165957/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, false⟩, [12, 40, 42, 82, 20, 19], ⟨456, true, (122943/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [13, 41, 43, 83, 51, 47], ⟨169, false, (472013/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [13, 76, 35, 40, 15, 25], ⟨17, true, (28881/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [52, 77, 79, 4, 27, 97, 16], ⟨37, true, (197791/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [53, 78, 80, 5, 26, 48, 18], ⟨237, true, (305001/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [54, 79, 81, 6, 91, 26], ⟨127, true, (51707/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [55, 80, 82, 7, 57, 18], ⟨347, false, (491197/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [56, 81, 83, 8, 27, 18], ⟨357, false, (17059/50000)⟩⟩]
def state7 : List Endpoint := [⟨357, false, (17059/50000)⟩, ⟨347, false, (491197/1000000)⟩, ⟨127, true, (51707/250000)⟩, ⟨237, true, (305001/1000000)⟩, ⟨37, true, (197791/500000)⟩, ⟨17, true, (28881/200000)⟩, ⟨169, false, (472013/1000000)⟩, ⟨456, true, (122943/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [57, 82, 84, 9, 56, 55], ⟨478, false, (429323/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [58, 83, 85, 10, 27, 25], ⟨178, true, (36849/200000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [1, 80, 85, 19, 34, 6, 103], ⟨36, true, (235807/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [2, 81, 86, 20, 33, 6, 99], ⟨236, true, (94679/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [10, 81, 83, 14, 31, 11, 89], ⟨457, true, (139741/1000000)⟩⟩, ⟨.polynomial 44, [2, 40, 95], ⟨34, true, (446543/1000000)⟩⟩, ⟨.polynomial 45, [105, 11, 88], ⟨15, true, (66081/200000)⟩⟩, ⟨.polynomial 2, [3, 100, 97], ⟨234, true, (187679/500000)⟩⟩]
def state8 : List Endpoint := [⟨234, true, (187679/500000)⟩, ⟨15, true, (66081/200000)⟩, ⟨34, true, (446543/1000000)⟩, ⟨457, true, (139741/1000000)⟩, ⟨236, true, (94679/500000)⟩, ⟨36, true, (235807/1000000)⟩, ⟨178, true, (36849/200000)⟩, ⟨478, false, (429323/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨234, true, (187679/500000)⟩, ⟨15, true, (66081/200000)⟩, ⟨34, true, (446543/1000000)⟩, ⟨457, true, (139741/1000000)⟩, ⟨36, true, (235807/1000000)⟩, ⟨178, true, (36849/200000)⟩, ⟨478, false, (429323/1000000)⟩, ⟨357, false, (17059/50000)⟩, ⟨347, false, (491197/1000000)⟩, ⟨127, true, (51707/250000)⟩, ⟨37, true, (197791/500000)⟩, ⟨456, true, (122943/1000000)⟩, ⟨69, false, (688007/1000000)⟩, ⟨167, true, (13759/100000)⟩, ⟨567, true, (136569/1000000)⟩, ⟨136, false, (99801/250000)⟩, ⟨268, false, (165957/500000)⟩, ⟨467, true, (63511/500000)⟩, ⟨135, false, (703787/1000000)⟩, ⟨134, false, (699709/1000000)⟩, ⟨13, true, (303167/1000000)⟩, ⟨123, true, (13033/40000)⟩, ⟨578, true, (201833/1000000)⟩, ⟨148, true, (430093/1000000)⟩, ⟨257, true, (116039/1000000)⟩, ⟨137, true, (242229/1000000)⟩, ⟨357, true, (26563/125000)⟩, ⟨146, true, (39227/200000)⟩, ⟨136, true, (126107/500000)⟩, ⟨358, true, (39157/250000)⟩, ⟨236, false, (173963/500000)⟩, ⟨149, false, (21849/50000)⟩, ⟨148, false, (315335090979/500000000000)⟩, ⟨458, false, (157633715973/500000000000)⟩, ⟨145, false, (21849/50000)⟩, ⟨139, false, (31038349687/50000000000)⟩, ⟨345, false, (419680418103/1000000000000)⟩, ⟨258, false, (810444793041/1000000000000)⟩, ⟨249, false, (865791/1000000)⟩, ⟨248, false, (267106047201/500000000000)⟩, ⟨245, false, (31218091539/50000000000)⟩, ⟨239, false, (71563/100000)⟩, ⟨235, false, (71563/100000)⟩, ⟨234, false, (53392510233/100000000000)⟩, ⟨58, false, (870931/1000000)⟩, ⟨15, false, (517003012359/1000000000000)⟩, ⟨49, false, (812690870241/1000000000000)⟩, ⟨48, false, (308511/500000)⟩, ⟨14, false, (692949/1000000)⟩, ⟨45, false, (31330395399/50000000000)⟩, ⟨39, false, (797325599453/1000000000000)⟩, ⟨13, false, (588895085211/1000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (287573223803/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (28151/50000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (28151/50000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (606203989927/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (189555206959/1000000000000)⟩, ⟨24, true, (187309129759/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 15, 16, 18, 19, 21, 23, 25, 27, 28, 29, 30, 31, 34, 42, 49, 54, 56, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 104, 105, 106, 107, 110, 111, 112, 113, 114] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [24, 9, 58], ⟨125, true, (415867/1000000)⟩⟩, ⟨.polynomial 47, [67, 64, 12], ⟨345, true, (308943/1000000)⟩⟩, ⟨.polynomial 6, [5, 62, 60], ⟨145, true, (325741/1000000)⟩⟩, ⟨.polynomial 48, [20, 62, 57], ⟨478, true, (156511/500000)⟩⟩, ⟨.polynomial 49, [62, 18, 17], ⟨156, true, (367159/1000000)⟩⟩, ⟨.polynomial 50, [63, 27, 10], ⟨158, true, (239539/500000)⟩⟩, ⟨.polynomial 51, [84, 35, 80, 76, 48], ⟨38, true, (49567/500000)⟩⟩, ⟨.polynomial 52, [7, 71, 28, 5, 26], ⟨235, true, (226199/500000)⟩⟩]
def state9 : List Endpoint := [⟨235, true, (226199/500000)⟩, ⟨38, true, (49567/500000)⟩, ⟨158, true, (239539/500000)⟩, ⟨156, true, (367159/1000000)⟩, ⟨478, true, (156511/500000)⟩, ⟨145, true, (325741/1000000)⟩, ⟨345, true, (308943/1000000)⟩, ⟨125, true, (415867/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [29, 73, 78, 75, 51], ⟨138, true, (7741/50000)⟩⟩, ⟨.polynomial 54, [73, 71, 72, 0, 24], ⟨358, true, (34011/200000)⟩⟩, ⟨.polynomial 55, [84, 7, 11, 8, 28], ⟨45, true, (212807/500000)⟩⟩, ⟨.polynomial 56, [31, 8, 12, 78, 29], ⟨14, true, (404637/1000000)⟩⟩, ⟨.polynomial 19, [81, 70, 11, 72, 46], ⟨127, true, (208331/1000000)⟩⟩, ⟨.polynomial 57, [73, 7, 36, 71, 47], ⟨178, true, (193493/1000000)⟩⟩, ⟨.polynomial 58, [80, 9, 77, 41, 29], ⟨456, true, (65613/500000)⟩⟩, ⟨.polynomial 59, [25, 73, 88, 40, 22], ⟨17, true, (5433/31250)⟩⟩]
def state10 : List Endpoint := [⟨17, true, (5433/31250)⟩, ⟨456, true, (65613/500000)⟩, ⟨178, true, (193493/1000000)⟩, ⟨127, true, (208331/1000000)⟩, ⟨14, true, (404637/1000000)⟩, ⟨45, true, (212807/500000)⟩, ⟨358, true, (34011/200000)⟩, ⟨138, true, (7741/50000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 60, [14, 0, 13, 26, 83, 89, 34], ⟨47, true, (333807/1000000)⟩⟩, ⟨.polynomial 61, [12, 27, 45, 90, 80, 1, 35], ⟨67, true, (262673/1000000)⟩⟩, ⟨.polynomial 62, [31, 83, 72, 85, 4, 84, 26], ⟨168, true, (169283/1000000)⟩⟩, ⟨.polynomial 27, [97, 4, 93, 87, 95, 85, 61], ⟨46, true, (60233/500000)⟩⟩, ⟨.polynomial 28, [97, 78, 89, 93, 95, 23, 68], ⟨257, true, (23891/200000)⟩⟩, ⟨.polynomial 63, [23, 75, 4, 83, 31, 80, 29], ⟨68, true, (222643/1000000)⟩⟩, ⟨.polynomial 64, [22, 3, 91, 84, 43, 81, 41], ⟨268, true, (4179/20000)⟩⟩, ⟨.polynomial 65, [90, 77, 83, 85, 48, 82, 31], ⟨168, true, (42517/250000)⟩⟩]
def state11 : List Endpoint := [⟨168, true, (42517/250000)⟩, ⟨268, true, (4179/20000)⟩, ⟨68, true, (222643/1000000)⟩, ⟨257, true, (23891/200000)⟩, ⟨46, true, (60233/500000)⟩, ⟨168, true, (169283/1000000)⟩, ⟨67, true, (262673/1000000)⟩, ⟨47, true, (333807/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 30, [28, 4, 90], ⟨34, true, (449273/1000000)⟩⟩, ⟨.polynomial 31, [98, 9, 83], ⟨15, true, (22491/62500)⟩⟩, ⟨.polynomial 33, [5, 13, 84], ⟨125, true, (210393/500000)⟩⟩, ⟨.polynomial 34, [93, 90, 12], ⟨345, true, (158613/500000)⟩⟩, ⟨.polynomial 36, [55, 87, 4], ⟨148, true, (459203/1000000)⟩⟩, ⟨.polynomial 38, [87, 51, 15], ⟨158, true, (244163/500000)⟩⟩, ⟨.polynomial 39, [26, 63], ⟨578, true, (43311/200000)⟩⟩, ⟨.polynomial 40, [31], ⟨123, true, (187679/500000)⟩⟩]
def state12 : List Endpoint := [⟨123, true, (187679/500000)⟩, ⟨578, true, (43311/200000)⟩, ⟨158, true, (244163/500000)⟩, ⟨148, true, (459203/1000000)⟩, ⟨345, true, (158613/500000)⟩, ⟨125, true, (210393/500000)⟩, ⟨15, true, (22491/62500)⟩, ⟨34, true, (449273/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 41, [6], ⟨13, true, (22491/62500)⟩⟩, ⟨.polynomial 42, [30], ⟨134, false, (674259/1000000)⟩⟩, ⟨.polynomial 43, [6], ⟨135, false, (341387/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [82, 94, 13, 15, 113, 35, 105], ⟨236, true, (48721/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [81, 94, 20, 109, 11, 8, 103], ⟨347, true, (385193/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [82, 95, 21, 110, 4, 2], ⟨137, false, (93101/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [83, 96, 22, 111, 42, 101, 66], ⟨367, true, (2302/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [84, 97, 23, 112, 19, 24, 66], ⟨467, true, (27539/200000)⟩⟩]
def state13 : List Endpoint := [⟨467, true, (27539/200000)⟩, ⟨367, true, (2302/15625)⟩, ⟨137, false, (93101/250000)⟩, ⟨347, true, (385193/1000000)⟩, ⟨236, true, (48721/250000)⟩, ⟨135, false, (341387/500000)⟩, ⟨134, false, (674259/1000000)⟩, ⟨13, true, (22491/62500)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨467, true, (27539/200000)⟩, ⟨367, true, (2302/15625)⟩, ⟨137, false, (93101/250000)⟩, ⟨347, true, (385193/1000000)⟩, ⟨236, true, (48721/250000)⟩, ⟨135, false, (341387/500000)⟩, ⟨134, false, (674259/1000000)⟩, ⟨13, true, (22491/62500)⟩, ⟨123, true, (187679/500000)⟩, ⟨578, true, (43311/200000)⟩, ⟨158, true, (244163/500000)⟩, ⟨148, true, (459203/1000000)⟩, ⟨345, true, (158613/500000)⟩, ⟨125, true, (210393/500000)⟩, ⟨15, true, (22491/62500)⟩, ⟨34, true, (449273/1000000)⟩, ⟨268, true, (4179/20000)⟩, ⟨257, true, (23891/200000)⟩, ⟨46, true, (60233/500000)⟩, ⟨67, true, (262673/1000000)⟩, ⟨456, true, (65613/500000)⟩, ⟨127, true, (208331/1000000)⟩, ⟨14, true, (404637/1000000)⟩, ⟨45, true, (212807/500000)⟩, ⟨358, true, (34011/200000)⟩, ⟨138, true, (7741/50000)⟩, ⟨235, true, (226199/500000)⟩, ⟨38, true, (49567/500000)⟩, ⟨145, true, (325741/1000000)⟩, ⟨234, true, (187679/500000)⟩, ⟨478, false, (429323/1000000)⟩, ⟨69, false, (688007/1000000)⟩, ⟨268, false, (165957/500000)⟩, ⟨137, true, (242229/1000000)⟩, ⟨357, true, (26563/125000)⟩, ⟨146, true, (39227/200000)⟩, ⟨136, true, (126107/500000)⟩, ⟨236, false, (173963/500000)⟩, ⟨149, false, (21849/50000)⟩, ⟨148, false, (315335090979/500000000000)⟩, ⟨458, false, (157633715973/500000000000)⟩, ⟨145, false, (21849/50000)⟩, ⟨139, false, (31038349687/50000000000)⟩, ⟨345, false, (419680418103/1000000000000)⟩, ⟨258, false, (810444793041/1000000000000)⟩, ⟨249, false, (865791/1000000)⟩, ⟨248, false, (267106047201/500000000000)⟩, ⟨245, false, (31218091539/50000000000)⟩, ⟨239, false, (71563/100000)⟩, ⟨235, false, (71563/100000)⟩, ⟨234, false, (53392510233/100000000000)⟩, ⟨58, false, (870931/1000000)⟩, ⟨15, false, (517003012359/1000000000000)⟩, ⟨49, false, (812690870241/1000000000000)⟩, ⟨48, false, (308511/500000)⟩, ⟨14, false, (692949/1000000)⟩, ⟨45, false, (31330395399/50000000000)⟩, ⟨39, false, (797325599453/1000000000000)⟩, ⟨13, false, (588895085211/1000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (287573223803/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (28151/50000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (28151/50000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (606203989927/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (189555206959/1000000000000)⟩, ⟨24, true, (187309129759/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 22, 25, 27, 28, 29, 30, 31, 32, 33, 37, 40, 46, 52, 56, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [31, 60, 78, 19, 23, 20, 68], ⟨457, true, (143127/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [51, 74, 76, 5, 9, 7], ⟨136, false, (46749/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [52, 75, 77, 6, 15, 73, 30], ⟨156, true, (385737/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [53, 76, 78, 7, 24, 36, 70], ⟨167, true, (139081/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [50, 70, 20, 79, 21, 3, 13], ⟨567, true, (145617/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [48, 25, 75, 78, 12, 27, 19], ⟨16, true, (369779/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [49, 26, 76, 79, 11, 47], ⟨156, false, (238503/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,9, false⟩, [13, 42, 43, 80, 64, 60, 86], ⟨69, false, (683301/1000000)⟩⟩]
def state14 : List Endpoint := [⟨69, false, (683301/1000000)⟩, ⟨156, false, (238503/500000)⟩, ⟨16, true, (369779/1000000)⟩, ⟨567, true, (145617/1000000)⟩, ⟨167, true, (139081/1000000)⟩, ⟨156, true, (385737/1000000)⟩, ⟨136, false, (46749/125000)⟩, ⟨457, true, (143127/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,5, false⟩, [14, 43, 44, 81, 51, 79], ⟨356, false, (32077/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, false⟩, [15, 44, 45, 82, 21, 37], ⟨456, true, (68603/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [16, 45, 46, 83, 52, 48], ⟨169, false, (233199/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [16, 76, 44, 45, 23, 39], ⟨457, true, (144591/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [53, 77, 79, 0, 27, 93, 19], ⟨37, true, (215657/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [54, 78, 80, 1, 42, 39, 21], ⟨237, true, (391753/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [55, 79, 81, 2, 90, 27], ⟨127, true, (209377/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [56, 80, 82, 3, 58, 21], ⟨347, false, (23829/50000)⟩⟩]
def state15 : List Endpoint := [⟨347, false, (23829/50000)⟩, ⟨127, true, (209377/1000000)⟩, ⟨237, true, (391753/1000000)⟩, ⟨37, true, (215657/500000)⟩, ⟨457, true, (144591/1000000)⟩, ⟨169, false, (233199/500000)⟩, ⟨456, true, (68603/500000)⟩, ⟨356, false, (32077/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [57, 81, 83, 4, 28, 21], ⟨357, false, (324639/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [58, 82, 84, 5, 90, 8, 15], ⟨367, false, (28643/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [59, 83, 85, 6, 29, 28], ⟨178, true, (201657/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [49, 80, 85, 19, 34, 6, 46], ⟨36, true, (123469/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [50, 81, 86, 20, 49, 6, 97], ⟨236, true, (684/3125)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [51, 82, 87, 21, 95, 54, 46], ⟨136, true, (131089/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,1, true⟩, [15, 18, 17, 87, 36, 16], ⟨17, true, (177017/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [12, 83, 85, 19, 51, 13, 91], ⟨457, true, (148223/1000000)⟩⟩]
def state16 : List Endpoint := [⟨457, true, (148223/1000000)⟩, ⟨17, true, (177017/1000000)⟩, ⟨136, true, (131089/500000)⟩, ⟨236, true, (684/3125)⟩, ⟨36, true, (123469/500000)⟩, ⟨178, true, (201657/1000000)⟩, ⟨367, false, (28643/125000)⟩, ⟨357, false, (324639/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 44, [4, 42, 97], ⟨34, true, (115101/250000)⟩⟩, ⟨.polynomial 45, [105, 2, 90], ⟨15, true, (363017/1000000)⟩⟩, ⟨.polynomial 2, [5, 101, 99], ⟨234, true, (5061/12500)⟩⟩, ⟨.polynomial 46, [44, 12, 92], ⟨125, true, (52729/125000)⟩⟩, ⟨.polynomial 47, [101, 98, 18], ⟨345, true, (161603/500000)⟩⟩, ⟨.polynomial 6, [5, 96, 94], ⟨145, true, (334223/1000000)⟩⟩, ⟨.polynomial 50, [95, 39, 11], ⟨158, true, (127803/250000)⟩⟩, ⟨.polynomial 51, [116, 55, 112, 108, 80], ⟨38, true, (100879/1000000)⟩⟩]
def state17 : List Endpoint := [⟨38, true, (100879/1000000)⟩, ⟨158, true, (127803/250000)⟩, ⟨145, true, (334223/1000000)⟩, ⟨345, true, (161603/500000)⟩, ⟨125, true, (52729/125000)⟩, ⟨234, true, (5061/12500)⟩, ⟨15, true, (363017/1000000)⟩, ⟨34, true, (115101/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨38, true, (100879/1000000)⟩, ⟨158, true, (127803/250000)⟩, ⟨145, true, (334223/1000000)⟩, ⟨345, true, (161603/500000)⟩, ⟨125, true, (52729/125000)⟩, ⟨234, true, (5061/12500)⟩, ⟨15, true, (363017/1000000)⟩, ⟨34, true, (115101/250000)⟩, ⟨136, true, (131089/500000)⟩, ⟨236, true, (684/3125)⟩, ⟨36, true, (123469/500000)⟩, ⟨367, false, (28643/125000)⟩, ⟨357, false, (324639/1000000)⟩, ⟨347, false, (23829/50000)⟩, ⟨237, true, (391753/1000000)⟩, ⟨37, true, (215657/500000)⟩, ⟨69, false, (683301/1000000)⟩, ⟨167, true, (139081/1000000)⟩, ⟨156, true, (385737/1000000)⟩, ⟨136, false, (46749/125000)⟩, ⟨467, true, (27539/200000)⟩, ⟨367, true, (2302/15625)⟩, ⟨137, false, (93101/250000)⟩, ⟨347, true, (385193/1000000)⟩, ⟨135, false, (341387/500000)⟩, ⟨134, false, (674259/1000000)⟩, ⟨13, true, (22491/62500)⟩, ⟨123, true, (187679/500000)⟩, ⟨148, true, (459203/1000000)⟩, ⟨478, false, (429323/1000000)⟩, ⟨268, false, (165957/500000)⟩, ⟨137, true, (242229/1000000)⟩, ⟨357, true, (26563/125000)⟩, ⟨146, true, (39227/200000)⟩, ⟨236, false, (173963/500000)⟩, ⟨148, false, (315335090979/500000000000)⟩, ⟨458, false, (157633715973/500000000000)⟩, ⟨145, false, (21849/50000)⟩, ⟨345, false, (419680418103/1000000000000)⟩, ⟨258, false, (810444793041/1000000000000)⟩, ⟨249, false, (865791/1000000)⟩, ⟨248, false, (267106047201/500000000000)⟩, ⟨245, false, (31218091539/50000000000)⟩, ⟨239, false, (71563/100000)⟩, ⟨235, false, (71563/100000)⟩, ⟨234, false, (53392510233/100000000000)⟩, ⟨58, false, (870931/1000000)⟩, ⟨15, false, (517003012359/1000000000000)⟩, ⟨49, false, (812690870241/1000000000000)⟩, ⟨48, false, (308511/500000)⟩, ⟨14, false, (692949/1000000)⟩, ⟨45, false, (31330395399/50000000000)⟩, ⟨39, false, (797325599453/1000000000000)⟩, ⟨13, false, (588895085211/1000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (287573223803/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (28151/50000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (28151/50000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (606203989927/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (189555206959/1000000000000)⟩, ⟨24, true, (187309129759/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 14, 15, 16, 18, 19, 24, 28, 29, 30, 32, 33, 34, 35, 37, 38, 39, 40, 43, 62, 64, 65, 66, 67, 69, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 52, [5, 65, 27, 3, 25], ⟨235, true, (131323/250000)⟩⟩, ⟨.polynomial 66, [28, 64, 72, 9, 35], ⟨138, true, (42603/250000)⟩⟩, ⟨.polynomial 67, [16, 65, 73, 23, 36], ⟨378, true, (28819/200000)⟩⟩, ⟨.polynomial 54, [68, 66, 67, 1, 22], ⟨358, true, (46349/250000)⟩⟩, ⟨.polynomial 68, [9, 65, 74, 27, 29], ⟨247, true, (23593/62500)⟩⟩, ⟨.polynomial 55, [80, 7, 11, 8, 29], ⟨45, true, (468583/1000000)⟩⟩, ⟨.polynomial 19, [76, 66, 10, 67, 43], ⟨127, true, (131/625)⟩⟩, ⟨.polynomial 57, [68, 8, 35, 67, 44], ⟨178, true, (206527/1000000)⟩⟩]
def state18 : List Endpoint := [⟨178, true, (206527/1000000)⟩, ⟨127, true, (131/625)⟩, ⟨45, true, (468583/1000000)⟩, ⟨247, true, (23593/62500)⟩, ⟨358, true, (46349/250000)⟩, ⟨378, true, (28819/200000)⟩, ⟨138, true, (42603/250000)⟩, ⟨235, true, (131323/250000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 58, [75, 26, 72, 41, 27], ⟨456, true, (144693/1000000)⟩⟩, ⟨.polynomial 69, [76, 65, 72, 29, 20], ⟨468, true, (93629/1000000)⟩⟩, ⟨.polynomial 59, [25, 70, 84, 41, 22], ⟨17, true, (192951/1000000)⟩⟩, ⟨.polynomial 70, [34, 71, 43, 72, 33], ⟨457, true, (74631/500000)⟩⟩, ⟨.polynomial 60, [15, 1, 14, 27, 80, 86, 36], ⟨47, true, (379157/1000000)⟩⟩, ⟨.polynomial 61, [31, 28, 21, 87, 77, 2, 37], ⟨67, true, (61133/200000)⟩⟩, ⟨.polynomial 71, [70, 19, 11, 83, 77, 9, 55], ⟨367, true, (80643/500000)⟩⟩, ⟨.polynomial 62, [32, 81, 71, 83, 7, 82, 28], ⟨168, true, (17731/100000)⟩⟩]
def state19 : List Endpoint := [⟨168, true, (17731/100000)⟩, ⟨367, true, (80643/500000)⟩, ⟨67, true, (61133/200000)⟩, ⟨47, true, (379157/1000000)⟩, ⟨457, true, (74631/500000)⟩, ⟨17, true, (192951/1000000)⟩, ⟨468, true, (93629/1000000)⟩, ⟨456, true, (144693/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 72, [18, 25, 20, 83, 86, 80, 58], ⟨136, true, (131931/500000)⟩⟩, ⟨.polynomial 27, [96, 8, 92, 86, 94, 84, 61], ⟨46, true, (15277/125000)⟩⟩, ⟨.polynomial 73, [83, 87, 22, 85, 45, 9, 62], ⟨146, true, (12841/62500)⟩⟩, ⟨.polynomial 28, [97, 79, 89, 93, 95, 7, 69], ⟨257, true, (120733/1000000)⟩⟩, ⟨.polynomial 74, [27, 80, 88, 94, 46, 8, 70], ⟨357, true, (107433/500000)⟩⟩, ⟨.polynomial 75, [28, 81, 24, 10, 96, 82, 72], ⟨137, true, (64457/250000)⟩⟩, ⟨.polynomial 64, [27, 6, 92, 85, 49, 12, 47], ⟨268, true, (236251/1000000)⟩⟩, ⟨.polynomial 65, [91, 79, 84, 86, 1, 13, 36], ⟨168, true, (44667/250000)⟩⟩]
def state20 : List Endpoint := [⟨168, true, (44667/250000)⟩, ⟨268, true, (236251/1000000)⟩, ⟨137, true, (64457/250000)⟩, ⟨357, true, (107433/500000)⟩, ⟨257, true, (120733/1000000)⟩, ⟨146, true, (12841/62500)⟩, ⟨46, true, (15277/125000)⟩, ⟨136, true, (131931/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 30, [34, 6, 91], ⟨34, true, (231077/500000)⟩⟩, ⟨.polynomial 31, [99, 14, 85], ⟨15, true, (378951/1000000)⟩⟩, ⟨.polynomial 33, [6, 19, 86], ⟨125, true, (423333/1000000)⟩⟩, ⟨.polynomial 34, [94, 91, 18], ⟨345, true, (330693/1000000)⟩⟩, ⟨.polynomial 35, [16, 89, 88], ⟨145, true, (167631/500000)⟩⟩, ⟨.polynomial 36, [10, 19, 5], ⟨148, true, (477753/1000000)⟩⟩, ⟨.polynomial 37, [50, 20, 86], ⟨478, true, (81081/250000)⟩⟩, ⟨.polynomial 39, [0, 67], ⟨578, true, (112187/500000)⟩⟩]
def state21 : List Endpoint := [⟨578, true, (112187/500000)⟩, ⟨478, true, (81081/250000)⟩, ⟨148, true, (477753/1000000)⟩, ⟨145, true, (167631/500000)⟩, ⟨345, true, (330693/1000000)⟩, ⟨125, true, (423333/1000000)⟩, ⟨15, true, (378951/1000000)⟩, ⟨34, true, (231077/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨578, true, (112187/500000)⟩, ⟨148, true, (477753/1000000)⟩, ⟨145, true, (167631/500000)⟩, ⟨345, true, (330693/1000000)⟩, ⟨125, true, (423333/1000000)⟩, ⟨15, true, (378951/1000000)⟩, ⟨34, true, (231077/500000)⟩, ⟨268, true, (236251/1000000)⟩, ⟨137, true, (64457/250000)⟩, ⟨357, true, (107433/500000)⟩, ⟨257, true, (120733/1000000)⟩, ⟨146, true, (12841/62500)⟩, ⟨46, true, (15277/125000)⟩, ⟨136, true, (131931/500000)⟩, ⟨367, true, (80643/500000)⟩, ⟨67, true, (61133/200000)⟩, ⟨47, true, (379157/1000000)⟩, ⟨17, true, (192951/1000000)⟩, ⟨468, true, (93629/1000000)⟩, ⟨456, true, (144693/1000000)⟩, ⟨127, true, (131/625)⟩, ⟨45, true, (468583/1000000)⟩, ⟨358, true, (46349/250000)⟩, ⟨138, true, (42603/250000)⟩, ⟨235, true, (131323/250000)⟩, ⟨38, true, (100879/1000000)⟩, ⟨234, true, (5061/12500)⟩, ⟨236, true, (684/3125)⟩, ⟨69, false, (683301/1000000)⟩, ⟨478, false, (429323/1000000)⟩, ⟨268, false, (165957/500000)⟩, ⟨236, false, (173963/500000)⟩, ⟨148, false, (315335090979/500000000000)⟩, ⟨458, false, (157633715973/500000000000)⟩, ⟨145, false, (21849/50000)⟩, ⟨345, false, (419680418103/1000000000000)⟩, ⟨258, false, (810444793041/1000000000000)⟩, ⟨249, false, (865791/1000000)⟩, ⟨248, false, (267106047201/500000000000)⟩, ⟨245, false, (31218091539/50000000000)⟩, ⟨239, false, (71563/100000)⟩, ⟨235, false, (71563/100000)⟩, ⟨234, false, (53392510233/100000000000)⟩, ⟨58, false, (870931/1000000)⟩, ⟨15, false, (517003012359/1000000000000)⟩, ⟨49, false, (812690870241/1000000000000)⟩, ⟨48, false, (308511/500000)⟩, ⟨14, false, (692949/1000000)⟩, ⟨45, false, (31330395399/50000000000)⟩, ⟨39, false, (797325599453/1000000000000)⟩, ⟨13, false, (588895085211/1000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (287573223803/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (28151/50000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (28151/50000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (606203989927/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (189555206959/1000000000000)⟩, ⟨24, true, (187309129759/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 25, 26, 28, 30, 31, 32, 37, 41, 48, 61, 62, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 40, [26], ⟨123, true, (5061/12500)⟩⟩, ⟨.polynomial 41, [6], ⟨13, true, (378951/1000000)⟩⟩, ⟨.polynomial 42, [4], ⟨134, false, (332369/500000)⟩⟩, ⟨.polynomial 43, [6], ⟨135, false, (669307/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [48, 61, 21, 75, 2, 0], ⟨137, false, (360347/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [49, 62, 22, 76, 17, 24, 16], ⟨467, true, (72789/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [34, 58, 75, 21, 27, 25, 65], ⟨457, true, (151153/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [49, 71, 73, 34, 6, 4], ⟨136, false, (72529/200000)⟩⟩]
def state22 : List Endpoint := [⟨136, false, (72529/200000)⟩, ⟨457, true, (151153/1000000)⟩, ⟨467, true, (72789/500000)⟩, ⟨137, false, (360347/1000000)⟩, ⟨135, false, (669307/1000000)⟩, ⟨134, false, (332369/500000)⟩, ⟨13, true, (378951/1000000)⟩, ⟨123, true, (5061/12500)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [50, 72, 74, 35, 12, 70, 10], ⟨156, true, (78477/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [51, 73, 75, 36, 29, 17, 67], ⟨167, true, (142019/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [48, 28, 17, 76, 20, 3, 10], ⟨567, true, (38057/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [46, 30, 72, 75, 10, 78, 15], ⟨126, true, (111003/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [47, 31, 73, 76, 8, 46], ⟨156, false, (117377/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,1, false⟩, [10, 24, 26, 77, 63, 60], ⟨16, false, (281921/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, false⟩, [11, 25, 27, 78, 49, 76], ⟨356, false, (75393/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, false⟩, [12, 26, 28, 79, 18, 17], ⟨456, true, (74557/500000)⟩⟩]
def state23 : List Endpoint := [⟨456, true, (74557/500000)⟩, ⟨356, false, (75393/500000)⟩, ⟨16, false, (281921/500000)⟩, ⟨156, false, (117377/250000)⟩, ⟨126, true, (111003/250000)⟩, ⟨567, true, (38057/250000)⟩, ⟨167, true, (142019/1000000)⟩, ⟨156, true, (78477/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,8, true⟩, [13, 27, 29, 80, 79, 17], ⟨468, true, (2987/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,4, true⟩, [13, 74, 25, 26, 23, 65, 64], ⟨47, false, (506893/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,1, true⟩, [14, 75, 26, 27, 17, 22], ⟨127, true, (54833/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [15, 76, 27, 28, 22, 21], ⟨457, true, (76789/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [54, 77, 78, 0, 26, 92, 18], ⟨37, true, (445023/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [55, 78, 79, 1, 47, 45, 20], ⟨237, true, (215253/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [56, 79, 80, 2, 57, 19], ⟨347, false, (58889/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [57, 80, 81, 3, 26, 19], ⟨357, false, (157019/500000)⟩⟩]
def state24 : List Endpoint := [⟨357, false, (157019/500000)⟩, ⟨347, false, (58889/125000)⟩, ⟨237, true, (215253/500000)⟩, ⟨37, true, (445023/1000000)⟩, ⟨457, true, (76789/500000)⟩, ⟨127, true, (54833/250000)⟩, ⟨47, false, (506893/1000000)⟩, ⟨468, true, (2987/31250)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [58, 81, 82, 4, 88, 9, 16], ⟨367, false, (27573/125000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [54, 78, 8, 19, 31, 4, 50], ⟨36, true, (127879/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [55, 79, 9, 20, 52, 4, 94], ⟨236, true, (235701/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [56, 80, 10, 21, 92, 35, 50], ⟨136, true, (6873/25000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 5,6, false⟩, [15, 18, 17, 85, 15], ⟨567, false, (234489/1000000)⟩⟩, ⟨.polynomial 44, [3, 41, 93], ⟨34, true, (235487/500000)⟩⟩, ⟨.polynomial 2, [3, 96, 94], ⟨234, true, (421701/1000000)⟩⟩, ⟨.polynomial 46, [41, 12, 88], ⟨125, true, (86613/200000)⟩⟩]
def state25 : List Endpoint := [⟨125, true, (86613/200000)⟩, ⟨234, true, (421701/1000000)⟩, ⟨34, true, (235487/500000)⟩, ⟨567, false, (234489/1000000)⟩, ⟨136, true, (6873/25000)⟩, ⟨236, true, (235701/1000000)⟩, ⟨36, true, (127879/500000)⟩, ⟨367, false, (27573/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨125, true, (86613/200000)⟩, ⟨234, true, (421701/1000000)⟩, ⟨34, true, (235487/500000)⟩, ⟨567, false, (234489/1000000)⟩, ⟨136, true, (6873/25000)⟩, ⟨36, true, (127879/500000)⟩, ⟨367, false, (27573/125000)⟩, ⟨357, false, (157019/500000)⟩, ⟨347, false, (58889/125000)⟩, ⟨237, true, (215253/500000)⟩, ⟨37, true, (445023/1000000)⟩, ⟨457, true, (76789/500000)⟩, ⟨47, false, (506893/1000000)⟩, ⟨468, true, (2987/31250)⟩, ⟨456, true, (74557/500000)⟩, ⟨16, false, (281921/500000)⟩, ⟨126, true, (111003/250000)⟩, ⟨167, true, (142019/1000000)⟩, ⟨156, true, (78477/200000)⟩, ⟨136, false, (72529/200000)⟩, ⟨467, true, (72789/500000)⟩, ⟨137, false, (360347/1000000)⟩, ⟨135, false, (669307/1000000)⟩, ⟨134, false, (332369/500000)⟩, ⟨13, true, (378951/1000000)⟩, ⟨123, true, (5061/12500)⟩, ⟨137, true, (64457/250000)⟩, ⟨357, true, (107433/500000)⟩, ⟨257, true, (120733/1000000)⟩, ⟨146, true, (12841/62500)⟩, ⟨367, true, (80643/500000)⟩, ⟨47, true, (379157/1000000)⟩, ⟨358, true, (46349/250000)⟩, ⟨268, false, (165957/500000)⟩, ⟨236, false, (173963/500000)⟩, ⟨148, false, (315335090979/500000000000)⟩, ⟨458, false, (157633715973/500000000000)⟩, ⟨258, false, (810444793041/1000000000000)⟩, ⟨249, false, (865791/1000000)⟩, ⟨248, false, (267106047201/500000000000)⟩, ⟨245, false, (31218091539/50000000000)⟩, ⟨239, false, (71563/100000)⟩, ⟨235, false, (71563/100000)⟩, ⟨234, false, (53392510233/100000000000)⟩, ⟨58, false, (870931/1000000)⟩, ⟨15, false, (517003012359/1000000000000)⟩, ⟨49, false, (812690870241/1000000000000)⟩, ⟨48, false, (308511/500000)⟩, ⟨14, false, (692949/1000000)⟩, ⟨45, false, (31330395399/50000000000)⟩, ⟨39, false, (797325599453/1000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (287573223803/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (28151/50000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (606203989927/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (189555206959/1000000000000)⟩, ⟨24, true, (187309129759/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 22, 23, 24, 26, 27, 28, 29, 30, 31, 40, 41, 42, 43, 46, 48, 54, 62, 63, 64, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 47, [63, 60, 14], ⟨345, true, (167557/500000)⟩⟩, ⟨.polynomial 76, [64, 5, 30], ⟨134, true, (8959/15625)⟩⟩, ⟨.polynomial 77, [65, 32, 22], ⟨347, true, (49983/125000)⟩⟩, ⟨.polynomial 6, [14, 61, 60], ⟨145, true, (169789/500000)⟩⟩, ⟨.polynomial 48, [24, 17, 57], ⟨478, true, (167081/500000)⟩⟩, ⟨.polynomial 78, [22, 59, 57], ⟨169, true, (328019/1000000)⟩⟩, ⟨.polynomial 51, [79, 38, 75, 72, 48], ⟨38, true, (12859/125000)⟩⟩, ⟨.polynomial 52, [8, 68, 32, 6, 30], ⟨235, true, (568977/1000000)⟩⟩]
def state26 : List Endpoint := [⟨235, true, (568977/1000000)⟩, ⟨38, true, (12859/125000)⟩, ⟨169, true, (328019/1000000)⟩, ⟨478, true, (167081/500000)⟩, ⟨145, true, (169789/500000)⟩, ⟨347, true, (49983/125000)⟩, ⟨134, true, (8959/15625)⟩, ⟨345, true, (167557/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 66, [33, 67, 74, 12, 42], ⟨138, true, (181709/1000000)⟩⟩, ⟨.polynomial 67, [18, 68, 75, 39, 43], ⟨378, true, (19773/125000)⟩⟩, ⟨.polynomial 54, [71, 69, 70, 1, 29], ⟨358, true, (97047/500000)⟩⟩, ⟨.polynomial 68, [12, 69, 76, 8, 34], ⟨247, true, (198837/500000)⟩⟩, ⟨.polynomial 79, [4, 8, 12, 11, 34], ⟨245, true, (101101/200000)⟩⟩, ⟨.polynomial 80, [83, 7, 80, 29, 28], ⟨129, true, (63669/500000)⟩⟩, ⟨.polynomial 81, [39, 10, 14, 12, 36], ⟨124, true, (576413/1000000)⟩⟩, ⟨.polynomial 58, [78, 33, 75, 44, 34], ⟨456, true, (30663/200000)⟩⟩]
def state27 : List Endpoint := [⟨456, true, (30663/200000)⟩, ⟨124, true, (576413/1000000)⟩, ⟨129, true, (63669/500000)⟩, ⟨245, true, (101101/200000)⟩, ⟨247, true, (198837/500000)⟩, ⟨358, true, (97047/500000)⟩, ⟨378, true, (19773/125000)⟩, ⟨138, true, (181709/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 69, [79, 69, 75, 36, 22], ⟨468, true, (50293/500000)⟩⟩, ⟨.polynomial 82, [27, 12, 48, 7, 25], ⟨78, true, (88593/200000)⟩⟩, ⟨.polynomial 59, [28, 75, 86, 44, 25], ⟨17, true, (13009/62500)⟩⟩, ⟨.polynomial 83, [0, 14, 1, 77, 31], ⟨178, true, (218487/1000000)⟩⟩, ⟨.polynomial 84, [29, 77, 48, 46, 27], ⟨127, true, (226613/1000000)⟩⟩, ⟨.polynomial 70, [18, 78, 48, 79, 42], ⟨457, true, (39663/250000)⟩⟩, ⟨.polynomial 85, [79, 74, 77, 39, 25], ⟨179, true, (9321/100000)⟩⟩, ⟨.polynomial 60, [22, 4, 19, 33, 21, 91, 45], ⟨47, true, (409671/1000000)⟩⟩]
def state28 : List Endpoint := [⟨47, true, (409671/1000000)⟩, ⟨179, true, (9321/100000)⟩, ⟨457, true, (39663/250000)⟩, ⟨127, true, (226613/1000000)⟩, ⟨178, true, (218487/1000000)⟩, ⟨17, true, (13009/62500)⟩, ⟨78, true, (88593/200000)⟩, ⟨468, true, (50293/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 71, [77, 25, 14, 88, 83, 12, 63], ⟨367, true, (170181/1000000)⟩⟩, ⟨.polynomial 86, [24, 4, 21, 34, 23, 53, 47], ⟨247, true, (435311/1000000)⟩⟩, ⟨.polynomial 62, [43, 88, 79, 24, 6, 89, 34], ⟨168, true, (184353/1000000)⟩⟩, ⟨.polynomial 27, [100, 11, 96, 91, 98, 90, 69], ⟨46, true, (123337/1000000)⟩⟩, ⟨.polynomial 73, [89, 92, 28, 91, 53, 12, 70], ⟨146, true, (217763/1000000)⟩⟩, ⟨.polynomial 28, [101, 86, 14, 97, 99, 7, 77], ⟨257, true, (12379/100000)⟩⟩, ⟨.polynomial 74, [32, 87, 28, 98, 54, 8, 78], ⟨357, true, (113461/500000)⟩⟩, ⟨.polynomial 87, [23, 4, 20, 47, 97, 49, 68], ⟨136, true, (280789/1000000)⟩⟩]
def state29 : List Endpoint := [⟨136, true, (280789/1000000)⟩, ⟨357, true, (113461/500000)⟩, ⟨257, true, (12379/100000)⟩, ⟨146, true, (217763/1000000)⟩, ⟨46, true, (123337/1000000)⟩, ⟨168, true, (184353/1000000)⟩, ⟨247, true, (435311/1000000)⟩, ⟨367, true, (170181/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨136, true, (280789/1000000)⟩, ⟨357, true, (113461/500000)⟩, ⟨257, true, (12379/100000)⟩, ⟨146, true, (217763/1000000)⟩, ⟨46, true, (123337/1000000)⟩, ⟨247, true, (435311/1000000)⟩, ⟨367, true, (170181/1000000)⟩, ⟨47, true, (409671/1000000)⟩, ⟨179, true, (9321/100000)⟩, ⟨457, true, (39663/250000)⟩, ⟨127, true, (226613/1000000)⟩, ⟨17, true, (13009/62500)⟩, ⟨468, true, (50293/500000)⟩, ⟨456, true, (30663/200000)⟩, ⟨129, true, (63669/500000)⟩, ⟨245, true, (101101/200000)⟩, ⟨138, true, (181709/1000000)⟩, ⟨235, true, (568977/1000000)⟩, ⟨38, true, (12859/125000)⟩, ⟨134, true, (8959/15625)⟩, ⟨345, true, (167557/500000)⟩, ⟨234, true, (421701/1000000)⟩, ⟨34, true, (235487/500000)⟩, ⟨36, true, (127879/500000)⟩, ⟨347, false, (58889/125000)⟩, ⟨237, true, (215253/500000)⟩, ⟨37, true, (445023/1000000)⟩, ⟨167, true, (142019/1000000)⟩, ⟨467, true, (72789/500000)⟩, ⟨268, false, (165957/500000)⟩, ⟨236, false, (173963/500000)⟩, ⟨148, false, (315335090979/500000000000)⟩, ⟨458, false, (157633715973/500000000000)⟩, ⟨258, false, (810444793041/1000000000000)⟩, ⟨249, false, (865791/1000000)⟩, ⟨248, false, (267106047201/500000000000)⟩, ⟨245, false, (31218091539/50000000000)⟩, ⟨239, false, (71563/100000)⟩, ⟨235, false, (71563/100000)⟩, ⟨234, false, (53392510233/100000000000)⟩, ⟨58, false, (870931/1000000)⟩, ⟨15, false, (517003012359/1000000000000)⟩, ⟨49, false, (812690870241/1000000000000)⟩, ⟨48, false, (308511/500000)⟩, ⟨45, false, (31330395399/50000000000)⟩, ⟨39, false, (797325599453/1000000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (606203989927/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (189555206959/1000000000000)⟩, ⟨24, true, (187309129759/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 15, 16, 18, 19, 23, 24, 25, 30, 31, 33, 34, 37, 40, 41, 42, 49, 52, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 88, 89, 90, 91, 92, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 75, [22, 50, 20, 11, 60, 51, 44], ⟨137, true, (271189/1000000)⟩⟩, ⟨.polynomial 63, [23, 49, 8, 53, 27, 13, 25], ⟨68, true, (268859/1000000)⟩⟩, ⟨.polynomial 88, [23, 50, 7, 54, 27, 14, 26], ⟨268, true, (52219/200000)⟩⟩, ⟨.polynomial 65, [22, 51, 54, 55, 2, 15, 27], ⟨168, true, (189447/1000000)⟩⟩, ⟨.polynomial 30, [27, 8, 59], ⟨34, true, (94419/200000)⟩⟩, ⟨.polynomial 31, [64, 16, 55], ⟨15, true, (12317/31250)⟩⟩, ⟨.polynomial 33, [8, 16, 56], ⟨125, true, (443403/1000000)⟩⟩, ⟨.polynomial 34, [62, 60, 20], ⟨345, true, (67863/200000)⟩⟩]
def state30 : List Endpoint := [⟨345, true, (67863/200000)⟩, ⟨125, true, (443403/1000000)⟩, ⟨15, true, (12317/31250)⟩, ⟨34, true, (94419/200000)⟩, ⟨168, true, (189447/1000000)⟩, ⟨268, true, (52219/200000)⟩, ⟨68, true, (268859/1000000)⟩, ⟨137, true, (271189/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 89, [63, 8, 11], ⟨134, true, (9243/15625)⟩⟩, ⟨.polynomial 90, [10, 8, 59], ⟨135, true, (591111/1000000)⟩⟩, ⟨.polynomial 35, [19, 61, 60], ⟨145, true, (86163/250000)⟩⟩, ⟨.polynomial 36, [14, 23, 7], ⟨148, true, (126949/250000)⟩⟩, ⟨.polynomial 37, [40, 24, 60], ⟨478, true, (84791/250000)⟩⟩, ⟨.polynomial 91, [40, 21, 60], ⟨169, true, (328229/1000000)⟩⟩, ⟨.polynomial 39, [1, 46], ⟨578, true, (2933/12500)⟩⟩, ⟨.polynomial 40, [36], ⟨123, true, (421701/1000000)⟩⟩]
def state31 : List Endpoint := [⟨123, true, (421701/1000000)⟩, ⟨578, true, (2933/12500)⟩, ⟨169, true, (328229/1000000)⟩, ⟨478, true, (84791/250000)⟩, ⟨148, true, (126949/250000)⟩, ⟨145, true, (86163/250000)⟩, ⟨135, true, (591111/1000000)⟩, ⟨134, true, (9243/15625)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 41, [10], ⟨13, true, (12317/31250)⟩⟩, ⟨.polynomial 42, [6], ⟨134, false, (163837/250000)⟩⟩, ⟨.polynomial 42, [9], ⟨145, false, (6382/15625)⟩⟩, ⟨.polynomial 43, [11], ⟨135, false, (132137/200000)⟩⟩, ⟨.polynomial 43, [10], ⟨345, false, (408889/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [64, 33, 19, 25, 85, 42, 78], ⟨236, true, (236227/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [63, 72, 33, 81, 26, 35, 25], ⟨467, true, (152391/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [62, 78, 79, 1, 16, 13, 12], ⟨156, true, (404781/1000000)⟩⟩]
def state32 : List Endpoint := [⟨156, true, (404781/1000000)⟩, ⟨467, true, (152391/1000000)⟩, ⟨236, true, (236227/1000000)⟩, ⟨345, false, (408889/1000000)⟩, ⟨135, false, (132137/200000)⟩, ⟨145, false, (6382/15625)⟩, ⟨134, false, (163837/250000)⟩, ⟨13, true, (12317/31250)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [63, 79, 80, 2, 34, 23, 75], ⟨167, true, (14731/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [60, 37, 22, 81, 27, 34, 10], ⟨567, true, (80063/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [5, 39, 79, 81, 90, 89, 88], ⟨26, true, (136411/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [6, 40, 80, 82, 7, 8], ⟨156, false, (90609/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,9, false⟩, [10, 31, 28, 83, 73, 70, 86], ⟨69, false, (33953/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, false⟩, [11, 32, 29, 84, 67, 65, 22], ⟨256, false, (32003/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,9, false⟩, [12, 33, 30, 85, 67, 64, 44], ⟨269, false, (674961/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, false⟩, [13, 34, 31, 86, 10, 21], ⟨356, false, (16389/125000)⟩⟩]
def state33 : List Endpoint := [⟨356, false, (16389/125000)⟩, ⟨269, false, (674961/1000000)⟩, ⟨256, false, (32003/62500)⟩, ⟨69, false, (33953/50000)⟩, ⟨156, false, (90609/200000)⟩, ⟨26, true, (136411/1000000)⟩, ⟨567, true, (80063/500000)⟩, ⟨167, true, (14731/100000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [14, 35, 32, 87, 14], ⟨136, false, (68917/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, false⟩, [15, 36, 33, 88, 25, 22], ⟨456, true, (80829/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,8, true⟩, [16, 37, 34, 89, 88, 22], ⟨468, true, (102963/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [15, 85, 34, 36, 18, 29], ⟨17, true, (217263/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,1, true⟩, [16, 86, 35, 37, 20, 29], ⟨127, true, (241361/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [17, 87, 36, 38, 29, 26], ⟨457, true, (83069/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [19, 88, 89, 0, 101, 100, 99], ⟨27, true, (68229/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [20, 89, 90, 1, 34, 99, 22], ⟨37, true, (28761/62500)⟩⟩]
def state34 : List Endpoint := [⟨37, true, (28761/62500)⟩, ⟨27, true, (68229/500000)⟩, ⟨457, true, (83069/500000)⟩, ⟨127, true, (241361/1000000)⟩, ⟨17, true, (217263/1000000)⟩, ⟨468, true, (102963/1000000)⟩, ⟨456, true, (80829/500000)⟩, ⟨136, false, (68917/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨37, true, (28761/62500)⟩, ⟨27, true, (68229/500000)⟩, ⟨457, true, (83069/500000)⟩, ⟨127, true, (241361/1000000)⟩, ⟨17, true, (217263/1000000)⟩, ⟨468, true, (102963/1000000)⟩, ⟨456, true, (80829/500000)⟩, ⟨136, false, (68917/200000)⟩, ⟨356, false, (16389/125000)⟩, ⟨269, false, (674961/1000000)⟩, ⟨256, false, (32003/62500)⟩, ⟨69, false, (33953/50000)⟩, ⟨156, false, (90609/200000)⟩, ⟨26, true, (136411/1000000)⟩, ⟨567, true, (80063/500000)⟩, ⟨167, true, (14731/100000)⟩, ⟨156, true, (404781/1000000)⟩, ⟨467, true, (152391/1000000)⟩, ⟨345, false, (408889/1000000)⟩, ⟨135, false, (132137/200000)⟩, ⟨145, false, (6382/15625)⟩, ⟨134, false, (163837/250000)⟩, ⟨13, true, (12317/31250)⟩, ⟨123, true, (421701/1000000)⟩, ⟨169, true, (328229/1000000)⟩, ⟨135, true, (591111/1000000)⟩, ⟨134, true, (9243/15625)⟩, ⟨345, true, (67863/200000)⟩, ⟨34, true, (94419/200000)⟩, ⟨168, true, (189447/1000000)⟩, ⟨268, true, (52219/200000)⟩, ⟨137, true, (271189/1000000)⟩, ⟨257, true, (12379/100000)⟩, ⟨146, true, (217763/1000000)⟩, ⟨46, true, (123337/1000000)⟩, ⟨367, true, (170181/1000000)⟩, ⟨245, true, (101101/200000)⟩, ⟨138, true, (181709/1000000)⟩, ⟨235, true, (568977/1000000)⟩, ⟨38, true, (12859/125000)⟩, ⟨234, true, (421701/1000000)⟩, ⟨268, false, (165957/500000)⟩, ⟨236, false, (173963/500000)⟩, ⟨148, false, (315335090979/500000000000)⟩, ⟨458, false, (157633715973/500000000000)⟩, ⟨258, false, (810444793041/1000000000000)⟩, ⟨248, false, (267106047201/500000000000)⟩, ⟨245, false, (31218091539/50000000000)⟩, ⟨235, false, (71563/100000)⟩, ⟨58, false, (870931/1000000)⟩, ⟨45, false, (31330395399/50000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (189555206959/1000000000000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 30, 31, 32, 35, 36, 37, 39, 42, 43, 44, 46, 55, 56, 57, 58, 61, 69, 70, 71, 72, 73, 75, 76, 78, 80, 84, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 99, 101, 102] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [20, 55, 56, 2, 40, 38, 23], ⟨237, true, (227617/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [21, 56, 57, 3, 19, 22], ⟨347, false, (90003/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [22, 57, 58, 4, 29, 21], ⟨357, false, (141281/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [23, 58, 59, 5, 62, 11, 10], ⟨367, false, (39269/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [24, 59, 60, 6, 48, 47], ⟨478, false, (207629/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [0, 58, 10, 22, 33, 5, 44], ⟨36, true, (54831/200000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [1, 59, 11, 23, 46, 5, 67], ⟨236, true, (25643/100000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [2, 60, 12, 24, 33, 38, 44], ⟨136, true, (147841/500000)⟩⟩]
def state35 : List Endpoint := [⟨136, true, (147841/500000)⟩, ⟨236, true, (25643/100000)⟩, ⟨36, true, (54831/200000)⟩, ⟨478, false, (207629/500000)⟩, ⟨367, false, (39269/200000)⟩, ⟨357, false, (141281/500000)⟩, ⟨347, false, (90003/200000)⟩, ⟨237, true, (227617/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 1,9, true⟩, [20, 23, 22, 63, 62, 32], ⟨179, true, (97617/1000000)⟩⟩, ⟨.polynomial 44, [3, 43, 68], ⟨34, true, (122623/250000)⟩⟩, ⟨.polynomial 45, [72, 14, 65], ⟨15, true, (403263/1000000)⟩⟩, ⟨.polynomial 2, [4, 71, 70], ⟨234, true, (44243/100000)⟩⟩, ⟨.polynomial 3, [72, 42, 17], ⟨248, true, (228529/500000)⟩⟩, ⟨.polynomial 46, [45, 16, 68], ⟨125, true, (458151/1000000)⟩⟩, ⟨.polynomial 47, [73, 72, 20], ⟨345, true, (173829/500000)⟩⟩, ⟨.polynomial 76, [74, 7, 48], ⟨134, true, (121289/200000)⟩⟩]
def state36 : List Endpoint := [⟨134, true, (121289/200000)⟩, ⟨345, true, (173829/500000)⟩, ⟨125, true, (458151/1000000)⟩, ⟨248, true, (228529/500000)⟩, ⟨234, true, (44243/100000)⟩, ⟨15, true, (403263/1000000)⟩, ⟨34, true, (122623/250000)⟩, ⟨179, true, (97617/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 76, [37, 75, 8], ⟨146, false, (133333/500000)⟩⟩, ⟨.polynomial 77, [76, 52, 34], ⟨347, true, (103893/250000)⟩⟩, ⟨.polynomial 6, [20, 74, 73], ⟨145, true, (176069/500000)⟩⟩, ⟨.polynomial 92, [52, 24, 48], ⟨148, true, (510173/1000000)⟩⟩, ⟨.polynomial 48, [37, 25, 73], ⟨478, true, (174177/500000)⟩⟩, ⟨.polynomial 78, [36, 12, 73], ⟨169, true, (337927/1000000)⟩⟩, ⟨.polynomial 93, [10, 8, 45, 58, 70], ⟨124, true, (290563/500000)⟩⟩, ⟨.polynomial 94, [13, 48, 45, 8, 44], ⟨35, true, (130301/200000)⟩⟩]
def state37 : List Endpoint := [⟨35, true, (130301/200000)⟩, ⟨124, true, (290563/500000)⟩, ⟨169, true, (337927/1000000)⟩, ⟨478, true, (174177/500000)⟩, ⟨148, true, (510173/1000000)⟩, ⟨145, true, (176069/500000)⟩, ⟨347, true, (103893/250000)⟩, ⟨146, false, (133333/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨35, true, (130301/200000)⟩, ⟨124, true, (290563/500000)⟩, ⟨169, true, (337927/1000000)⟩, ⟨478, true, (174177/500000)⟩, ⟨148, true, (510173/1000000)⟩, ⟨145, true, (176069/500000)⟩, ⟨347, true, (103893/250000)⟩, ⟨146, false, (133333/500000)⟩, ⟨134, true, (121289/200000)⟩, ⟨345, true, (173829/500000)⟩, ⟨125, true, (458151/1000000)⟩, ⟨248, true, (228529/500000)⟩, ⟨234, true, (44243/100000)⟩, ⟨15, true, (403263/1000000)⟩, ⟨136, true, (147841/500000)⟩, ⟨367, false, (39269/200000)⟩, ⟨357, false, (141281/500000)⟩, ⟨347, false, (90003/200000)⟩, ⟨237, true, (227617/500000)⟩, ⟨27, true, (68229/500000)⟩, ⟨457, true, (83069/500000)⟩, ⟨136, false, (68917/200000)⟩, ⟨269, false, (674961/1000000)⟩, ⟨256, false, (32003/62500)⟩, ⟨69, false, (33953/50000)⟩, ⟨26, true, (136411/1000000)⟩, ⟨167, true, (14731/100000)⟩, ⟨156, true, (404781/1000000)⟩, ⟨135, false, (132137/200000)⟩, ⟨134, false, (163837/250000)⟩, ⟨123, true, (421701/1000000)⟩, ⟨135, true, (591111/1000000)⟩, ⟨137, true, (271189/1000000)⟩, ⟨146, true, (217763/1000000)⟩, ⟨367, true, (170181/1000000)⟩, ⟨268, false, (165957/500000)⟩, ⟨236, false, (173963/500000)⟩, ⟨258, false, (810444793041/1000000000000)⟩, ⟨248, false, (267106047201/500000000000)⟩, ⟨245, false, (31218091539/50000000000)⟩, ⟨58, false, (870931/1000000)⟩, ⟨45, false, (31330395399/50000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (189555206959/1000000000000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 20, 21, 22, 23, 25, 26, 31, 33, 34, 35, 37, 39, 40, 43, 45, 47, 49, 55, 57, 59, 65, 66, 69, 70, 71, 73, 74, 75, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 52, [12, 31, 30, 9, 29], ⟨235, true, (155693/250000)⟩⟩, ⟨.polynomial 66, [31, 47, 51, 15, 37], ⟨138, true, (38351/200000)⟩⟩, ⟨.polynomial 54, [33, 48, 49, 0, 23], ⟨358, true, (211287/1000000)⟩⟩, ⟨.polynomial 95, [35, 49, 1, 37, 24], ⟨378, true, (167893/1000000)⟩⟩, ⟨.polynomial 96, [16, 9, 5, 13, 33], ⟨245, true, (273007/500000)⟩⟩, ⟨.polynomial 96, [44, 34, 17, 10, 14], ⟨124, false, (364407/500000)⟩⟩, ⟨.polynomial 97, [15, 39, 54, 11, 35], ⟨456, true, (165493/1000000)⟩⟩, ⟨.polynomial 98, [60, 27, 58, 2, 48], ⟨257, true, (4103/31250)⟩⟩]
def state38 : List Endpoint := [⟨257, true, (4103/31250)⟩, ⟨456, true, (165493/1000000)⟩, ⟨124, false, (364407/500000)⟩, ⟨245, true, (273007/500000)⟩, ⟨378, true, (167893/1000000)⟩, ⟨358, true, (211287/1000000)⟩, ⟨138, true, (38351/200000)⟩, ⟨235, true, (155693/250000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 55, [8, 13, 21, 17, 36], ⟨45, true, (111889/200000)⟩⟩, ⟨.polynomial 99, [9, 36, 22, 56, 37], ⟨56, true, (455921/1000000)⟩⟩, ⟨.polynomial 14, [10, 54, 61, 41, 26], ⟨15, true, (408983/1000000)⟩⟩, ⟨.polynomial 79, [10, 16, 21, 20, 50], ⟨135, true, (606349/1000000)⟩⟩, ⟨.polynomial 79, [51, 40, 22, 21, 11], ⟨145, false, (406613/1000000)⟩⟩, ⟨.polynomial 79, [52, 41, 12, 18, 22], ⟨125, false, (555733/1000000)⟩⟩, ⟨.polynomial 100, [13, 58, 6, 2, 30], ⟨125, true, (486721/1000000)⟩⟩, ⟨.polynomial 100, [14, 59, 7, 3, 1], ⟨357, true, (247473/1000000)⟩⟩]
def state39 : List Endpoint := [⟨357, true, (247473/1000000)⟩, ⟨125, true, (486721/1000000)⟩, ⟨125, false, (555733/1000000)⟩, ⟨145, false, (406613/1000000)⟩, ⟨135, true, (606349/1000000)⟩, ⟨15, true, (408983/1000000)⟩, ⟨56, true, (455921/1000000)⟩, ⟨45, true, (111889/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 100, [2, 32, 15, 60, 4], ⟨257, false, (2554/15625)⟩⟩, ⟨.polynomial 101, [26, 61, 1, 22, 45], ⟨457, true, (180837/1000000)⟩⟩, ⟨.polynomial 102, [70, 6, 7, 48, 4], ⟨13, true, (205907/500000)⟩⟩, ⟨.polynomial 56, [0, 24, 8, 27, 47], ⟨14, true, (594899/1000000)⟩⟩, ⟨.polynomial 103, [1, 47, 9, 34, 48], ⟨16, true, (435341/1000000)⟩⟩, ⟨.polynomial 81, [51, 26, 6, 29, 49], ⟨124, true, (167881/250000)⟩⟩, ⟨.polynomial 81, [52, 27, 7, 30, 16], ⟨135, true, (608751/1000000)⟩⟩, ⟨.polynomial 104, [53, 27, 1, 21, 52], ⟨128, true, (131193/250000)⟩⟩]
def state40 : List Endpoint := [⟨128, true, (131193/250000)⟩, ⟨135, true, (608751/1000000)⟩, ⟨124, true, (167881/250000)⟩, ⟨16, true, (435341/1000000)⟩, ⟨14, true, (594899/1000000)⟩, ⟨13, true, (205907/500000)⟩, ⟨457, true, (180837/1000000)⟩, ⟨257, false, (2554/15625)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 105, [54, 51, 9, 38, 52], ⟨126, true, (476189/1000000)⟩⟩, ⟨.polynomial 20, [33, 69, 2, 70, 12], ⟨137, true, (138969/500000)⟩⟩, ⟨.polynomial 106, [51, 19, 16, 75, 49], ⟨46, true, (126893/1000000)⟩⟩, ⟨.polynomial 107, [0, 41, 6, 75, 34], ⟨36, true, (11701/40000)⟩⟩, ⟨.polynomial 108, [0, 54, 7, 62, 49], ⟨67, true, (340057/1000000)⟩⟩, ⟨.polynomial 109, [1, 72, 0, 75, 44], ⟨68, true, (149813/500000)⟩⟩, ⟨.polynomial 110, [9, 72, 0, 32, 54], ⟨168, true, (208727/1000000)⟩⟩, ⟨.polynomial 111, [80, 45, 6, 79, 38], ⟨236, true, (26919/100000)⟩⟩]
def state41 : List Endpoint := [⟨236, true, (26919/100000)⟩, ⟨168, true, (208727/1000000)⟩, ⟨68, true, (149813/500000)⟩, ⟨67, true, (340057/1000000)⟩, ⟨36, true, (11701/40000)⟩, ⟨46, true, (126893/1000000)⟩, ⟨137, true, (138969/500000)⟩, ⟨126, true, (476189/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 112, [0, 58, 7, 66, 53], ⟨267, true, (70051/200000)⟩⟩, ⟨.polynomial 113, [1, 2, 8, 79, 68], ⟨136, true, (302707/1000000)⟩⟩, ⟨.polynomial 114, [2, 77, 1, 80, 49], ⟨268, true, (293403/1000000)⟩⟩, ⟨.polynomial 114, [3, 78, 2, 81, 70], ⟨367, true, (43391/250000)⟩⟩, ⟨.polynomial 115, [85, 63, 11, 29, 59], ⟨146, true, (227421/1000000)⟩⟩, ⟨.polynomial 116, [12, 79, 2, 39, 59], ⟨168, true, (212507/1000000)⟩⟩, ⟨.polynomial 117, [86, 64, 2, 1, 59], ⟨467, true, (154307/1000000)⟩⟩, ⟨.polynomial 118, [87, 1, 85, 2, 60], ⟨468, true, (29683/250000)⟩⟩]
def state42 : List Endpoint := [⟨468, true, (29683/250000)⟩, ⟨467, true, (154307/1000000)⟩, ⟨168, true, (212507/1000000)⟩, ⟨146, true, (227421/1000000)⟩, ⟨367, true, (43391/250000)⟩, ⟨268, true, (293403/1000000)⟩, ⟨136, true, (302707/1000000)⟩, ⟨267, true, (70051/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨468, true, (29683/250000)⟩, ⟨467, true, (154307/1000000)⟩, ⟨268, true, (293403/1000000)⟩, ⟨136, true, (302707/1000000)⟩, ⟨68, true, (149813/500000)⟩, ⟨46, true, (126893/1000000)⟩, ⟨137, true, (138969/500000)⟩, ⟨128, true, (131193/250000)⟩, ⟨135, true, (608751/1000000)⟩, ⟨14, true, (594899/1000000)⟩, ⟨13, true, (205907/500000)⟩, ⟨457, true, (180837/1000000)⟩, ⟨257, false, (2554/15625)⟩, ⟨357, true, (247473/1000000)⟩, ⟨15, true, (408983/1000000)⟩, ⟨45, true, (111889/200000)⟩, ⟨257, true, (4103/31250)⟩, ⟨124, false, (364407/500000)⟩, ⟨378, true, (167893/1000000)⟩, ⟨358, true, (211287/1000000)⟩, ⟨235, true, (155693/250000)⟩, ⟨478, true, (174177/500000)⟩, ⟨148, true, (510173/1000000)⟩, ⟨145, true, (176069/500000)⟩, ⟨347, true, (103893/250000)⟩, ⟨134, true, (121289/200000)⟩, ⟨345, true, (173829/500000)⟩, ⟨248, true, (228529/500000)⟩, ⟨234, true, (44243/100000)⟩, ⟨367, false, (39269/200000)⟩, ⟨357, false, (141281/500000)⟩, ⟨347, false, (90003/200000)⟩, ⟨237, true, (227617/500000)⟩, ⟨27, true, (68229/500000)⟩, ⟨136, false, (68917/200000)⟩, ⟨26, true, (136411/1000000)⟩, ⟨167, true, (14731/100000)⟩, ⟨134, false, (163837/250000)⟩, ⟨123, true, (421701/1000000)⟩, ⟨268, false, (165957/500000)⟩, ⟨258, false, (810444793041/1000000000000)⟩, ⟨248, false, (267106047201/500000000000)⟩, ⟨58, false, (870931/1000000)⟩, ⟨678, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨25, true, (189555206959/1000000000000)⟩]
theorem retainChecked43 : references state42 [0, 1, 5, 6, 10, 13, 14, 16, 17, 20, 21, 22, 23, 24, 29, 31, 32, 34, 36, 37, 39, 43, 44, 45, 46, 48, 49, 51, 52, 55, 56, 57, 58, 59, 61, 65, 66, 69, 70, 75, 77, 78, 80, 83, 84, 86, 88, 89, 90, 91, 93] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 119, [3, 43, 45, 36, 29], ⟨168, true, (213153/1000000)⟩⟩, ⟨.polynomial 120, [34, 14, 50, 33, 13], ⟨37, true, (58201/125000)⟩⟩, ⟨.polynomial 59, [0, 46, 51, 8, 32], ⟨17, true, (61181/250000)⟩⟩, ⟨.polynomial 121, [35, 14, 19, 27, 33], ⟨247, true, (242223/500000)⟩⟩, ⟨.polynomial 122, [36, 25, 0, 22, 35], ⟨278, true, (133283/250000)⟩⟩, ⟨.polynomial 123, [53, 4, 12, 50, 44], ⟨138, true, (206761/1000000)⟩⟩, ⟨.polynomial 124, [54, 49, 1, 51, 45], ⟨378, true, (175437/1000000)⟩⟩, ⟨.polynomial 125, [35, 21, 32, 57, 45, 22, 24], ⟨35, true, (145941/200000)⟩⟩]
def state43 : List Endpoint := [⟨35, true, (145941/200000)⟩, ⟨378, true, (175437/1000000)⟩, ⟨138, true, (206761/1000000)⟩, ⟨278, true, (133283/250000)⟩, ⟨247, true, (242223/500000)⟩, ⟨17, true, (61181/250000)⟩, ⟨37, true, (58201/125000)⟩, ⟨168, true, (213153/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 126, [30, 58, 15, 23, 35, 22, 25], ⟨58, true, (791993/1000000)⟩⟩, ⟨.polynomial 127, [56, 0, 9, 59, 11, 24, 50], ⟨56, true, (121817/250000)⟩⟩, ⟨.polynomial 128, [44, 52, 9, 2, 55, 24, 4], ⟨56, false, (25763/50000)⟩⟩, ⟨.polynomial 129, [54, 3, 4, 1, 56, 60, 53], ⟨367, true, (186003/1000000)⟩⟩, ⟨.polynomial 130, [58, 9, 13, 22, 0, 21, 43], ⟨16, true, (43767/100000)⟩⟩, ⟨.polynomial 131, [33, 17, 32, 48, 61, 3, 53], ⟨36, true, (8043/25000)⟩⟩, ⟨.polynomial 132, [51, 3, 37, 0, 22, 19, 1], ⟨345, false, (336187/1000000)⟩⟩]
def state44 : List Endpoint := [⟨345, false, (336187/1000000)⟩, ⟨36, true, (8043/25000)⟩, ⟨16, true, (43767/100000)⟩, ⟨367, true, (186003/1000000)⟩, ⟨56, false, (25763/50000)⟩, ⟨56, true, (121817/250000)⟩, ⟨58, true, (791993/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBEP hBQS hCFP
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
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  exact false_of_endpoints (index := areaIndex (3,4,5))
    (l := 41) (u := 0) (low := (173829/500000)) (high := (336187/1000000))
    hstate44 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsRmmpmp.bounds_hold p hc  hEHQ hAFP hAFQ hAEP hAQS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBEP hBQS hCFP
  exact Stage1.excluded p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBEP hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmpmpmpm
