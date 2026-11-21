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

/-! The scalar contradiction of the RE/SH route Rmmpmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmpmppp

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

def facts : List SFact := [Bracket.fact (6,3,9) false, Bracket.fact (6,2,9) false, Bracket.fact (8,9,6) false, Bracket.fact (8,9,7) true, Bracket.fact (6,9,0) true, Bracket.fact (6,8,5) true, Bracket.fact (6,2,8) true, Bracket.fact (3,6,5) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,4) true, Bracket.fact (6,0,8) true, Bracket.fact (3,7,5) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : BoundsRmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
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
  let tb16 := (Bracket.fact (6,8,5) true) :: (Bracket.fact (6,2,8) true) :: (Bracket.fact (3,6,5) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,4) true) :: (Bracket.fact (6,0,8) true) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (2,7,5) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 3, false, false⟩, ⟨3, .hull 5, .central false, .hull 4, false, true⟩, ⟨4, .central false, .hull 3, .hull 4, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨5, .hull 5, .central false, .hull 4, false, false⟩, ⟨3, .hull 6, .central false, .hull 4, false, true⟩, ⟨5, .hull 6, .central false, .hull 4, false, true⟩]) ht8 (by rfl)
  let tb17 := (Bracket.fact (6,9,0) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 6, .central false, .hull 4, false, true⟩]) ht16 (by rfl)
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
  let tb21 := (Bracket.fact (6,3,9) false) :: (Bracket.fact (6,2,9) false) :: tb19
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyTrace_sound (steps := [(⟨6,0,2,8,9⟩, Bracket.fact (6,2,9) false), (⟨6,0,3,8,9⟩, Bracket.fact (6,3,9) false)]) ht19 (by decide +kernel)
  exact ht21

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨589, false, (43575678661/63001000000)⟩, ⟨159, false, (102036753/251000000)⟩, ⟨158, false, (52600782937/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (539877/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨235, false, (189/251)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (460531675513/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (279/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (460123/1000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,8,9) false (43575678661/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((43575678661/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,9) false (102036753/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((102036753/251000000))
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
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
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
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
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
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [[(-1,[23, 125]), (1,[25, 123]), (-1,[12, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,1,8⟩
def clause : Clause := [[(-1,[35, 158]), (-1,[15, 358]), (1,[58, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,2,3,1,6⟩
def clause : Clause := [[(-1,[235, 156]), (1,[125, 356]), (-1,[256, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,2,3,1,8⟩
def clause : Clause := [[(-1,[235, 158]), (-1,[125, 358]), (1,[258, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,2,1,6,8⟩
def clause : Clause := [[(1,[125, 568]), (-1,[256, 158]), (-1,[258, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [[(-1,[12, 145]), (1,[14, 125]), (-1,[15, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,5,8⟩
def clause : Clause := [[(-1,[13, 158]), (-1,[15, 138]), (1,[18, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨6,5,1,8,9⟩
def clause : Clause := [[(-1,[156, 689]), (-1,[568, 169]), (1,[569, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,5,6,9⟩
def clause : Clause := [[(-1,[58, 689]), (1,[68, 589]), (-1,[89, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 3 2 5 1 8
def clause : Clause := [[(-1,[125, 38]), (-1,[158, 23]), (1,[128, 35]), (-1,[258, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 6 4 5 1 8
def clause : Clause := [[(-1,[145, 68]), (-1,[158, 46]), (1,[148, 56]), (-1,[458, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 0 4 1 6
def clause : Clause := [[(-1,[14, 256]), (1,[146, 25]), (-1,[16, 245]), (-1,[46, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 5 1 6 8 9
def clause : Clause := [[(1,[168, 259]), (-1,[689, 125]), (-1,[189, 256]), (-1,[169, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 1 5 6 7 8
def clause : Clause := [[(-1,[567, 128]), (-1,[678, 125]), (1,[578, 126]), (-1,[568, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 4 2 5 1 6
def clause : Clause := [[(1,[125, 346]), (-1,[156, 234]), (-1,[126, 345]), (-1,[256, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 5 6 7 8
def clause : Clause := [[(1,[567, 148]), (-1,[678, 145]), (-1,[578, 146]), (-1,[568, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 6 0 2 5 1
def clause : Clause := [[(1,[25, 146]), (-1,[125, 46]), (-1,[15, 246]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 1 2 3 8 9
def clause : Clause := [[(-1,[238, 159]), (-1,[389, 125]), (1,[289, 135]), (-1,[239, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 1 8 0 3 5 6
def clause : Clause := [[(-1,[35, 168]), (-1,[356, 18]), (-1,[56, 138]), (1,[36, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 8 0 4 5 6
def clause : Clause := [[(-1,[45, 168]), (-1,[456, 18]), (1,[56, 148]), (-1,[46, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 7 2 5 1 8
def clause : Clause := [[(-1,[125, 678]), (1,[158, 267]), (-1,[128, 567]), (-1,[258, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 3 5 1 8
def clause : Clause := [[(-1,[135, 678]), (1,[158, 367]), (-1,[138, 567]), (-1,[358, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(-1,[35, 168]), (1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 9 2 5 1 8
def clause : Clause := [[(-1,[125, 689]), (1,[158, 269]), (-1,[128, 569]), (-1,[258, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 8 9 0 2 5 6
def clause : Clause := [[(-1,[25, 689]), (-1,[256, 89]), (-1,[56, 289]), (1,[26, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 8 9 2 5 1 6
def clause : Clause := [[(-1,[125, 689]), (-1,[156, 289]), (1,[126, 589]), (-1,[256, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 8 9 3 5 1 6
def clause : Clause := [[(-1,[135, 689]), (-1,[156, 389]), (1,[136, 589]), (-1,[356, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 8 9 4 5 1 7
def clause : Clause := [[(-1,[145, 789]), (-1,[157, 489]), (-1,[147, 589]), (1,[457, 189])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(-1,[256]), (-1,[267]), (1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨3,0,2,4,8⟩
def clause : Clause := [[(-1,[23, 348]), (-1,[34, 238]), (1,[38, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(-1,[13, 156]), (-1,[15, 136]), (1,[16, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨1,0,5,6,7⟩
def clause : Clause := [[(-1,[15, 167]), (-1,[16, 157]), (1,[17, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨1,2,3,5,8⟩
def clause : Clause := [[(-1,[123, 158]), (-1,[125, 138]), (1,[128, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨1,2,5,6,7⟩
def clause : Clause := [[(-1,[125, 167]), (-1,[126, 157]), (1,[127, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(-1,[236, 156]), (-1,[256, 136]), (1,[126, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨8,2,3,5,1⟩
def clause : Clause := [[(-1,[238, 158]), (1,[258, 138]), (-1,[128, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨8,3,1,6,9⟩
def clause : Clause := [[(-1,[138, 689]), (-1,[368, 189]), (1,[389, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 2 5 3 4 1 8
def clause : Clause := [[(1,[134, 258]), (-1,[148, 235]), (-1,[138, 245]), (-1,[348, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 3 4 2 5 1 8
def clause : Clause := [[(-1,[125, 348]), (-1,[158, 234]), (-1,[128, 345]), (1,[258, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (1,[567, 134]), (-1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 4 1 3 5 6 8
def clause : Clause := [[(-1,[356, 148]), (1,[568, 134]), (-1,[368, 145]), (-1,[358, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 5 6 2 3 1 8
def clause : Clause := [[(-1,[123, 568]), (-1,[138, 256]), (1,[128, 356]), (-1,[238, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(-1,[234, 168]), (-1,[348, 126]), (1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 1 8 0 2 5 6
def clause : Clause := [[(-1,[25, 168]), (-1,[256, 18]), (-1,[56, 128]), (1,[26, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(-1,[34, 168]), (1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 6 8 4 5 1 7
def clause : Clause := [[(-1,[145, 678]), (-1,[157, 468]), (-1,[147, 568]), (1,[457, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (5,1,6,8)
def clause : Clause := [[(-1,[156]), (-1,[568]), (1,[158]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C49.terms (by simpa [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C50.terms (by
      have h := p.upper_area.1
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 46, 31], ⟨126, false, (46733/100000)⟩⟩, ⟨.polynomial 1, [4, 32, 27], ⟨168, false, (11573/25000)⟩⟩, ⟨.polynomial 2, [5, 32, 24], ⟨578, false, (16223/25000)⟩⟩, ⟨.polynomial 3, [69, 50, 67, 56, 17], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [70, 45, 66, 55, 16], ⟨235, true, (62871/500000)⟩⟩, ⟨.polynomial 5, [1, 46, 56, 47, 15], ⟨138, true, (19763/200000)⟩⟩, ⟨.polynomial 6, [68, 44, 65, 51, 12], ⟨45, true, (41583/200000)⟩⟩, ⟨.polynomial 7, [69, 36, 66, 48, 13], ⟨58, true, (448991/1000000)⟩⟩]
def state0 : List Endpoint := [⟨58, true, (448991/1000000)⟩, ⟨45, true, (41583/200000)⟩, ⟨138, true, (19763/200000)⟩, ⟨235, true, (62871/500000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨578, false, (16223/25000)⟩, ⟨168, false, (11573/25000)⟩, ⟨126, false, (46733/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [3, 39, 54, 50, 17], ⟨356, true, (59347/500000)⟩⟩, ⟨.polynomial 9, [4, 38, 56, 50, 15], ⟨258, true, (173197/1000000)⟩⟩, ⟨.polynomial 10, [56, 39, 0, 41, 19], ⟨568, true, (134469/1000000)⟩⟩, ⟨.polynomial 11, [75, 53, 70, 7, 20], ⟨13, true, (28039/250000)⟩⟩, ⟨.polynomial 12, [76, 50, 71, 60, 21], ⟨14, true, (91931/500000)⟩⟩, ⟨.polynomial 13, [1, 42, 72, 7, 19], ⟨18, true, (60129/500000)⟩⟩, ⟨.polynomial 14, [62, 44, 61, 48, 19], ⟨127, true, (19881/100000)⟩⟩, ⟨.polynomial 15, [59, 45, 57, 49, 20], ⟨137, true, (19881/100000)⟩⟩]
def state1 : List Endpoint := [⟨137, true, (19881/100000)⟩, ⟨127, true, (19881/100000)⟩, ⟨18, true, (60129/500000)⟩, ⟨14, true, (91931/500000)⟩, ⟨13, true, (28039/250000)⟩, ⟨568, true, (134469/1000000)⟩, ⟨258, true, (173197/1000000)⟩, ⟨356, true, (59347/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [47, 33, 5, 39, 14], ⟨569, true, (68547/500000)⟩⟩, ⟨.polynomial 17, [9, 34, 72, 6, 18], ⟨68, true, (114611/1000000)⟩⟩, ⟨.polynomial 18, [61, 47, 12, 54, 22], ⟨358, true, (48959/500000)⟩⟩, ⟨.polynomial 19, [66, 80, 48, 85, 9, 7, 32], ⟨128, true, (33887/200000)⟩⟩, ⟨.polynomial 20, [58, 2, 49, 80, 56, 77, 24], ⟨56, true, (69833/500000)⟩⟩, ⟨.polynomial 21, [8, 67, 78, 70, 81, 68, 35], ⟨146, true, (17497/125000)⟩⟩, ⟨.polynomial 22, [39, 69, 42, 68, 45, 12, 30], ⟨168, true, (92173/500000)⟩⟩, ⟨.polynomial 23, [50, 3, 42, 70, 12, 8, 20], ⟨126, true, (8247/50000)⟩⟩]
def state2 : List Endpoint := [⟨126, true, (8247/50000)⟩, ⟨168, true, (92173/500000)⟩, ⟨146, true, (17497/125000)⟩, ⟨56, true, (69833/500000)⟩, ⟨128, true, (33887/200000)⟩, ⟨358, true, (48959/500000)⟩, ⟨68, true, (114611/1000000)⟩, ⟨569, true, (68547/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [69, 0, 62, 76, 68, 70, 30], ⟨246, true, (20333/200000)⟩⟩, ⟨.polynomial 25, [56, 79, 1, 70, 71, 69, 34], ⟨346, true, (106167/1000000)⟩⟩, ⟨.polynomial 26, [45, 64, 51, 4, 15, 60, 30], ⟨567, true, (102931/1000000)⟩⟩, ⟨.polynomial 27, [74, 87, 86, 2, 91, 64, 41], ⟨146, true, (147181/1000000)⟩⟩, ⟨.polynomial 28, [79, 56, 67, 75, 78, 57, 34], ⟨289, true, (7857/50000)⟩⟩, ⟨.polynomial 29, [91, 6, 20, 15, 8, 23, 32], ⟨36, true, (75287/500000)⟩⟩, ⟨.polynomial 30, [23, 7, 67, 16, 90, 59, 34], ⟨56, true, (37867/250000)⟩⟩, ⟨.polynomial 31, [78, 50, 11, 4, 21, 55, 34], ⟨267, true, (117483/1000000)⟩⟩]
def state3 : List Endpoint := [⟨267, true, (117483/1000000)⟩, ⟨56, true, (37867/250000)⟩, ⟨36, true, (75287/500000)⟩, ⟨289, true, (7857/50000)⟩, ⟨146, true, (147181/1000000)⟩, ⟨567, true, (102931/1000000)⟩, ⟨346, true, (106167/1000000)⟩, ⟨246, true, (20333/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [74, 51, 26, 5, 13, 56, 35], ⟨367, true, (12549/125000)⟩⟩, ⟨.polynomial 33, [95, 10, 92, 73, 21, 22, 39], ⟨68, true, (158211/1000000)⟩⟩, ⟨.polynomial 34, [81, 51, 14, 17, 24, 57, 37], ⟨269, true, (163/1000)⟩⟩, ⟨.polynomial 35, [100, 52, 81, 90, 4, 6, 36], ⟨26, true, (109439/1000000)⟩⟩, ⟨.polynomial 36, [83, 53, 67, 7, 82, 56, 37], ⟨126, true, (194213/1000000)⟩⟩, ⟨.polynomial 36, [84, 54, 68, 8, 83, 57, 36], ⟨589, true, (287443/1000000)⟩⟩, ⟨.polynomial 37, [80, 55, 69, 77, 29, 58, 39], ⟨136, true, (35741/200000)⟩⟩, ⟨.polynomial 38, [77, 55, 69, 71, 73, 1, 39], ⟨457, true, (113951/1000000)⟩⟩]
def state4 : List Endpoint := [⟨457, true, (113951/1000000)⟩, ⟨136, true, (35741/200000)⟩, ⟨589, true, (287443/1000000)⟩, ⟨126, true, (194213/1000000)⟩, ⟨26, true, (109439/1000000)⟩, ⟨269, true, (163/1000)⟩, ⟨68, true, (158211/1000000)⟩, ⟨367, true, (12549/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨457, true, (113951/1000000)⟩, ⟨136, true, (35741/200000)⟩, ⟨126, true, (194213/1000000)⟩, ⟨26, true, (109439/1000000)⟩, ⟨269, true, (163/1000)⟩, ⟨68, true, (158211/1000000)⟩, ⟨367, true, (12549/125000)⟩, ⟨267, true, (117483/1000000)⟩, ⟨56, true, (37867/250000)⟩, ⟨36, true, (75287/500000)⟩, ⟨146, true, (147181/1000000)⟩, ⟨567, true, (102931/1000000)⟩, ⟨346, true, (106167/1000000)⟩, ⟨246, true, (20333/200000)⟩, ⟨168, true, (92173/500000)⟩, ⟨128, true, (33887/200000)⟩, ⟨358, true, (48959/500000)⟩, ⟨569, true, (68547/500000)⟩, ⟨137, true, (19881/100000)⟩, ⟨127, true, (19881/100000)⟩, ⟨568, true, (134469/1000000)⟩, ⟨258, true, (173197/1000000)⟩, ⟨138, true, (19763/200000)⟩, ⟨235, true, (62871/500000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨589, false, (43575678661/63001000000)⟩, ⟨159, false, (102036753/251000000)⟩, ⟨158, false, (52600782937/63001000000)⟩, ⟨145, false, (539877/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (6243328316693/11000000000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (460531675513/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (460123/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 20, 21, 23, 24, 25, 29, 30, 34, 35, 36, 41, 42, 43, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 68, 69, 70, 73, 74, 75, 76, 82, 83, 84, 85, 86, 87, 89, 91, 94, 96, 98, 99, 100, 101, 102, 103, 104, 106] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [3, 62, 13], ⟨24, true, (38013/125000)⟩⟩, ⟨.polynomial 40, [4, 9, 55], ⟨25, true, (353907/1000000)⟩⟩, ⟨.polynomial 41, [11, 64, 14], ⟨34, true, (349741/1000000)⟩⟩, ⟨.polynomial 42, [65, 8, 49], ⟨48, true, (344211/1000000)⟩⟩, ⟨.polynomial 43, [58, 11, 15], ⟨257, true, (156707/500000)⟩⟩, ⟨.polynomial 44, [59, 9, 22], ⟨259, true, (196547/500000)⟩⟩, ⟨.polynomial 45, [6, 53, 51], ⟨145, true, (299951/1000000)⟩⟩, ⟨.polynomial 46, [17, 53, 21], ⟨148, true, (424527/1000000)⟩⟩]
def state5 : List Endpoint := [⟨148, true, (424527/1000000)⟩, ⟨145, true, (299951/1000000)⟩, ⟨259, true, (196547/500000)⟩, ⟨257, true, (156707/500000)⟩, ⟨48, true, (344211/1000000)⟩, ⟨34, true, (349741/1000000)⟩, ⟨25, true, (353907/1000000)⟩, ⟨24, true, (38013/125000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [19, 28, 49], ⟨578, true, (413/1250)⟩⟩, ⟨.polynomial 48, [5, 46], ⟨248, true, (22409/200000)⟩⟩, ⟨.polynomial 49, [71], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 50, [4], ⟨134, false, (700049/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [49, 25, 74, 15, 73, 67, 5], ⟨156, true, (338257/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [50, 26, 75, 16, 72, 32, 60], ⟨167, true, (107261/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [50, 68, 22, 17, 10, 4, 63], ⟨468, true, (131039/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,7, false⟩, [48, 0, 20, 77, 75, 15, 6], ⟨567, true, (63361/500000)⟩⟩]
def state6 : List Endpoint := [⟨567, true, (63361/500000)⟩, ⟨468, true, (131039/1000000)⟩, ⟨167, true, (107261/1000000)⟩, ⟨156, true, (338257/1000000)⟩, ⟨134, false, (700049/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨248, true, (22409/200000)⟩, ⟨578, true, (413/1250)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 2,1, false⟩, [48, 3, 18, 70, 48], ⟨126, false, (408073/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [49, 4, 19, 71, 75, 70, 69], ⟨346, true, (140737/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [50, 5, 20, 72, 41, 68], ⟨356, true, (31893/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,1, false⟩, [51, 6, 21, 73, 43, 48], ⟨136, false, (191697/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [52, 7, 22, 74, 77, 36, 42], ⟨368, true, (47391/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,5, false⟩, [53, 8, 23, 75, 77, 14], ⟨456, true, (48993/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 5,8, true⟩, [54, 9, 24, 76, 43, 66], ⟨568, true, (18337/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 5,9, false⟩, [55, 10, 25, 77, 17, 66], ⟨569, true, (42181/250000)⟩⟩]
def state7 : List Endpoint := [⟨569, true, (42181/250000)⟩, ⟨568, true, (18337/125000)⟩, ⟨456, true, (48993/500000)⟩, ⟨368, true, (47391/500000)⟩, ⟨136, false, (191697/500000)⟩, ⟨356, true, (31893/250000)⟩, ⟨346, true, (140737/1000000)⟩, ⟨126, false, (408073/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 1,8, true⟩, [56, 11, 26, 78, 39, 51], ⟨168, false, (67529/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,5, false⟩, [57, 70, 44, 20, 81, 18], ⟨457, true, (129807/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 1,9, false⟩, [57, 2, 30, 80, 56, 52], ⟨169, false, (115653/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [56, 14, 28, 8, 78, 76, 19], ⟨468, true, (141253/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [56, 73, 75, 2, 27, 26, 94], ⟨27, true, (174309/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [57, 74, 76, 3, 26, 93, 18], ⟨37, true, (167183/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [58, 75, 77, 4, 79, 57], ⟨578, false, (531251/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [59, 76, 78, 5, 23, 75], ⟨178, true, (192679/1000000)⟩⟩]
def state8 : List Endpoint := [⟨178, true, (192679/1000000)⟩, ⟨578, false, (531251/1000000)⟩, ⟨37, true, (167183/500000)⟩, ⟨27, true, (174309/1000000)⟩, ⟨468, true, (141253/1000000)⟩, ⟨169, false, (115653/250000)⟩, ⟨457, true, (129807/1000000)⟩, ⟨168, false, (67529/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨178, true, (192679/1000000)⟩, ⟨578, false, (531251/1000000)⟩, ⟨37, true, (167183/500000)⟩, ⟨27, true, (174309/1000000)⟩, ⟨468, true, (141253/1000000)⟩, ⟨169, false, (115653/250000)⟩, ⟨168, false, (67529/200000)⟩, ⟨568, true, (18337/125000)⟩, ⟨456, true, (48993/500000)⟩, ⟨368, true, (47391/500000)⟩, ⟨136, false, (191697/500000)⟩, ⟨356, true, (31893/250000)⟩, ⟨346, true, (140737/1000000)⟩, ⟨126, false, (408073/1000000)⟩, ⟨567, true, (63361/500000)⟩, ⟨167, true, (107261/1000000)⟩, ⟨156, true, (338257/1000000)⟩, ⟨134, false, (700049/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨145, true, (299951/1000000)⟩, ⟨25, true, (353907/1000000)⟩, ⟨367, true, (12549/125000)⟩, ⟨56, true, (37867/250000)⟩, ⟨146, true, (147181/1000000)⟩, ⟨168, true, (92173/500000)⟩, ⟨128, true, (33887/200000)⟩, ⟨358, true, (48959/500000)⟩, ⟨137, true, (19881/100000)⟩, ⟨127, true, (19881/100000)⟩, ⟨138, true, (19763/200000)⟩, ⟨235, true, (62871/500000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨589, false, (43575678661/63001000000)⟩, ⟨158, false, (52600782937/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (460531675513/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 25, 30, 38, 40, 42, 46, 47, 48, 50, 51, 54, 55, 56, 57, 59, 61, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 92, 93, 94, 95, 96, 97, 99] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [33, 24, 7, 16, 30, 31, 57], ⟨236, true, (51263/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,5, true⟩, [34, 25, 8, 17, 35, 27], ⟨356, false, (288199/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,2, false⟩, [3, 46, 9, 16, 22, 5, 65], ⟨26, true, (80563/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,3, false⟩, [4, 47, 10, 17, 65, 5, 64], ⟨36, true, (59023/250000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,1, true⟩, [5, 48, 11, 18, 59, 32, 29], ⟨126, true, (431/1600)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [6, 49, 12, 19, 56, 32, 34], ⟨136, true, (230619/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 5,8, false⟩, [7, 50, 13, 20, 7], ⟨568, false, (311529/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [12, 50, 52, 22, 26, 15, 56], ⟨457, true, (67803/500000)⟩⟩]
def state9 : List Endpoint := [⟨457, true, (67803/500000)⟩, ⟨568, false, (311529/1000000)⟩, ⟨136, true, (230619/1000000)⟩, ⟨126, true, (431/1600)⟩, ⟨36, true, (59023/250000)⟩, ⟨26, true, (80563/500000)⟩, ⟨356, false, (288199/1000000)⟩, ⟨236, true, (51263/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 51, [5, 30, 62], ⟨25, true, (202797/500000)⟩⟩, ⟨.polynomial 52, [5, 69, 21], ⟨34, true, (469829/1000000)⟩⟩, ⟨.polynomial 0, [64, 5, 26], ⟨125, true, (87579/125000)⟩⟩, ⟨.polynomial 0, [47, 65, 6], ⟨156, false, (95391/200000)⟩⟩, ⟨.polynomial 53, [24, 6, 35], ⟨134, true, (518537/1000000)⟩⟩, ⟨.polynomial 54, [24, 7, 29], ⟨135, true, (10882/15625)⟩⟩, ⟨.polynomial 55, [25, 35, 28], ⟨357, true, (177343/500000)⟩⟩, ⟨.polynomial 56, [7, 63, 62], ⟨145, true, (160803/500000)⟩⟩]
def state10 : List Endpoint := [⟨145, true, (160803/500000)⟩, ⟨357, true, (177343/500000)⟩, ⟨135, true, (10882/15625)⟩, ⟨134, true, (518537/1000000)⟩, ⟨156, false, (95391/200000)⟩, ⟨125, true, (87579/125000)⟩, ⟨34, true, (469829/1000000)⟩, ⟨25, true, (202797/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [39, 20, 40], ⟨148, true, (23639/50000)⟩⟩, ⟨.polynomial 58, [32, 62, 60], ⟨169, true, (293261/1000000)⟩⟩, ⟨.polynomial 59, [18, 63, 59], ⟨189, true, (378679/1000000)⟩⟩, ⟨.polynomial 60, [83, 71, 9, 76, 57], ⟨234, true, (113657/1000000)⟩⟩, ⟨.polynomial 61, [84, 6, 38, 50, 59], ⟨123, true, (113921/1000000)⟩⟩, ⟨.polynomial 62, [39, 47, 82, 7, 60], ⟨138, true, (13133/125000)⟩⟩, ⟨.polynomial 63, [2, 8, 1, 75, 39], ⟨235, true, (13317/100000)⟩⟩, ⟨.polynomial 64, [76, 1, 75, 9, 40], ⟨358, true, (111057/1000000)⟩⟩]
def state11 : List Endpoint := [⟨358, true, (111057/1000000)⟩, ⟨235, true, (13317/100000)⟩, ⟨138, true, (13133/125000)⟩, ⟨123, true, (113921/1000000)⟩, ⟨234, true, (113657/1000000)⟩, ⟨189, true, (378679/1000000)⟩, ⟨169, true, (293261/1000000)⟩, ⟨148, true, (23639/50000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨358, true, (111057/1000000)⟩, ⟨235, true, (13317/100000)⟩, ⟨138, true, (13133/125000)⟩, ⟨123, true, (113921/1000000)⟩, ⟨234, true, (113657/1000000)⟩, ⟨189, true, (378679/1000000)⟩, ⟨169, true, (293261/1000000)⟩, ⟨148, true, (23639/50000)⟩, ⟨145, true, (160803/500000)⟩, ⟨357, true, (177343/500000)⟩, ⟨135, true, (10882/15625)⟩, ⟨134, true, (518537/1000000)⟩, ⟨156, false, (95391/200000)⟩, ⟨125, true, (87579/125000)⟩, ⟨34, true, (469829/1000000)⟩, ⟨25, true, (202797/500000)⟩, ⟨568, false, (311529/1000000)⟩, ⟨136, true, (230619/1000000)⟩, ⟨126, true, (431/1600)⟩, ⟨36, true, (59023/250000)⟩, ⟨356, false, (288199/1000000)⟩, ⟨236, true, (51263/500000)⟩, ⟨468, true, (141253/1000000)⟩, ⟨168, false, (67529/200000)⟩, ⟨368, true, (47391/500000)⟩, ⟨136, false, (191697/500000)⟩, ⟨126, false, (408073/1000000)⟩, ⟨167, true, (107261/1000000)⟩, ⟨156, true, (338257/1000000)⟩, ⟨134, false, (700049/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨367, true, (12549/125000)⟩, ⟨589, false, (43575678661/63001000000)⟩, ⟨158, false, (52600782937/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 28, 30, 33, 34, 37, 39, 40, 41, 42, 45, 56, 57, 58, 59, 60, 61, 63, 64, 66, 68, 70, 71, 72, 74, 76, 77, 78, 80, 81, 82, 83, 84, 85, 88] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 9, [1, 42, 13, 0, 34], ⟨258, true, (194217/1000000)⟩⟩, ⟨.polynomial 10, [37, 17, 49, 43, 29], ⟨258, false, (582201/1000000)⟩⟩, ⟨.polynomial 65, [32, 10, 54, 13, 36], ⟨14, true, (66857/250000)⟩⟩, ⟨.polynomial 66, [33, 31, 55, 20, 37], ⟨16, true, (4527/25000)⟩⟩, ⟨.polynomial 13, [34, 46, 56, 6, 38], ⟨18, true, (15897/62500)⟩⟩, ⟨.polynomial 67, [57, 32, 1, 48, 17], ⟨17, true, (98051/1000000)⟩⟩, ⟨.polynomial 68, [9, 48, 19, 8, 40], ⟨128, true, (34837/200000)⟩⟩, ⟨.polynomial 69, [20, 34, 25, 50, 19], ⟨127, true, (210087/1000000)⟩⟩]
def state12 : List Endpoint := [⟨127, true, (210087/1000000)⟩, ⟨128, true, (34837/200000)⟩, ⟨17, true, (98051/1000000)⟩, ⟨18, true, (15897/62500)⟩, ⟨16, true, (4527/25000)⟩, ⟨14, true, (66857/250000)⟩, ⟨258, false, (582201/1000000)⟩, ⟨258, true, (194217/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 70, [29, 36, 56, 25, 34], ⟨356, true, (137543/1000000)⟩⟩, ⟨.polynomial 71, [59, 51, 2, 9, 7], ⟨138, true, (28817/200000)⟩⟩, ⟨.polynomial 72, [0, 50, 34, 15, 33], ⟨389, true, (145987/1000000)⟩⟩, ⟨.polynomial 19, [24, 65, 53, 66, 10, 41, 49], ⟨128, true, (104899/500000)⟩⟩, ⟨.polynomial 73, [59, 8, 20, 31, 22, 65, 41], ⟨56, true, (23293/100000)⟩⟩, ⟨.polynomial 21, [10, 61, 9, 62, 66, 26, 52], ⟨146, true, (172643/1000000)⟩⟩, ⟨.polynomial 74, [21, 15, 4, 63, 60, 27, 43], ⟨258, true, (216083/1000000)⟩⟩, ⟨.polynomial 22, [55, 28, 20, 63, 21, 0, 50], ⟨168, true, (217459/1000000)⟩⟩]
def state13 : List Endpoint := [⟨168, true, (217459/1000000)⟩, ⟨258, true, (216083/1000000)⟩, ⟨146, true, (172643/1000000)⟩, ⟨56, true, (23293/100000)⟩, ⟨128, true, (104899/500000)⟩, ⟨389, true, (145987/1000000)⟩, ⟨138, true, (28817/200000)⟩, ⟨356, true, (137543/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 25, [44, 20, 34, 63, 64, 27, 52], ⟨346, true, (71449/500000)⟩⟩, ⟨.polynomial 75, [30, 63, 59, 21, 5, 64, 46], ⟨258, true, (48553/200000)⟩⟩, ⟨.polynomial 76, [9, 62, 49, 26, 27, 4, 47], ⟨567, true, (151863/1000000)⟩⟩, ⟨.polynomial 77, [10, 26, 43, 27, 19, 5, 48], ⟨568, true, (163821/1000000)⟩⟩, ⟨.polynomial 78, [23, 0, 10, 68, 70, 48, 40], ⟨128, true, (55101/250000)⟩⟩, ⟨.polynomial 79, [25, 5, 67, 39, 71, 7, 46], ⟨248, true, (85843/500000)⟩⟩, ⟨.polynomial 80, [37, 6, 70, 17, 9, 1, 55], ⟨26, true, (9773/50000)⟩⟩, ⟨.polynomial 31, [36, 64, 2, 4, 5, 50, 56], ⟨267, true, (74659/500000)⟩⟩]
def state14 : List Endpoint := [⟨267, true, (74659/500000)⟩, ⟨26, true, (9773/50000)⟩, ⟨248, true, (85843/500000)⟩, ⟨128, true, (55101/250000)⟩, ⟨568, true, (163821/1000000)⟩, ⟨567, true, (151863/1000000)⟩, ⟨258, true, (48553/200000)⟩, ⟨346, true, (71449/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨267, true, (74659/500000)⟩, ⟨26, true, (9773/50000)⟩, ⟨248, true, (85843/500000)⟩, ⟨568, true, (163821/1000000)⟩, ⟨567, true, (151863/1000000)⟩, ⟨346, true, (71449/500000)⟩, ⟨168, true, (217459/1000000)⟩, ⟨146, true, (172643/1000000)⟩, ⟨56, true, (23293/100000)⟩, ⟨389, true, (145987/1000000)⟩, ⟨138, true, (28817/200000)⟩, ⟨356, true, (137543/1000000)⟩, ⟨127, true, (210087/1000000)⟩, ⟨17, true, (98051/1000000)⟩, ⟨14, true, (66857/250000)⟩, ⟨358, true, (111057/1000000)⟩, ⟨234, true, (113657/1000000)⟩, ⟨189, true, (378679/1000000)⟩, ⟨145, true, (160803/500000)⟩, ⟨135, true, (10882/15625)⟩, ⟨34, true, (469829/1000000)⟩, ⟨126, true, (431/1600)⟩, ⟨468, true, (141253/1000000)⟩, ⟨168, false, (67529/200000)⟩, ⟨368, true, (47391/500000)⟩, ⟨167, true, (107261/1000000)⟩, ⟨156, true, (338257/1000000)⟩, ⟨134, false, (700049/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨589, false, (43575678661/63001000000)⟩, ⟨158, false, (52600782937/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 15, 16, 18, 21, 24, 28, 29, 32, 34, 38, 42, 46, 47, 48, 51, 52, 53, 54, 56, 57, 60, 61, 63, 64, 65, 67, 68, 69, 71, 72, 73, 75, 77] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 32, [19, 35, 10, 4, 15, 25, 30], ⟨367, true, (2361/20000)⟩⟩, ⟨.polynomial 81, [21, 7, 15, 25, 29, 23, 28], ⟨68, true, (14903/62500)⟩⟩, ⟨.polynomial 82, [20, 37, 38, 24, 39, 5, 25], ⟨457, true, (17261/100000)⟩⟩, ⟨.polynomial 37, [22, 37, 29, 12, 14, 20, 32], ⟨136, true, (12017/50000)⟩⟩, ⟨.polynomial 42, [47, 2, 26], ⟨48, true, (472701/1000000)⟩⟩, ⟨.polynomial 83, [47, 18, 41], ⟨15, true, (284051/1000000)⟩⟩, ⟨.polynomial 43, [46, 6, 10], ⟨257, true, (394181/1000000)⟩⟩, ⟨.polynomial 84, [12, 3, 14], ⟨134, true, (555881/1000000)⟩⟩]
def state15 : List Endpoint := [⟨134, true, (555881/1000000)⟩, ⟨257, true, (394181/1000000)⟩, ⟨15, true, (284051/1000000)⟩, ⟨48, true, (472701/1000000)⟩, ⟨136, true, (12017/50000)⟩, ⟨457, true, (17261/100000)⟩, ⟨68, true, (14903/62500)⟩, ⟨367, true, (2361/20000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 45, [5, 45, 44], ⟨145, true, (35861/100000)⟩⟩, ⟨.polynomial 85, [45, 13, 34], ⟨156, true, (88031/250000)⟩⟩, ⟨.polynomial 86, [0, 13, 16], ⟨158, true, (183351/250000)⟩⟩, ⟨.polynomial 50, [2], ⟨134, false, (64139/100000)⟩⟩, ⟨.polynomial 50, [4], ⟨145, false, (444119/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [46, 53, 21, 14, 8, 15, 51], ⟨468, true, (170739/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,1, false⟩, [46, 0, 12, 57, 8, 5, 3], ⟨156, true, (9079/25000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [46, 0, 36, 55, 31, 54, 7], ⟨346, true, (165817/1000000)⟩⟩]
def state16 : List Endpoint := [⟨346, true, (165817/1000000)⟩, ⟨156, true, (9079/25000)⟩, ⟨468, true, (170739/1000000)⟩, ⟨145, false, (444119/1000000)⟩, ⟨134, false, (64139/100000)⟩, ⟨158, true, (183351/250000)⟩, ⟨156, true, (88031/250000)⟩, ⟨145, true, (35861/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨346, true, (165817/1000000)⟩, ⟨145, false, (444119/1000000)⟩, ⟨134, false, (64139/100000)⟩, ⟨145, true, (35861/100000)⟩, ⟨257, true, (394181/1000000)⟩, ⟨136, true, (12017/50000)⟩, ⟨367, true, (2361/20000)⟩, ⟨146, true, (172643/1000000)⟩, ⟨356, true, (137543/1000000)⟩, ⟨127, true, (210087/1000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩]
theorem retainChecked17 : references state16 [0, 3, 4, 7, 9, 12, 15, 23, 27, 28, 47, 52, 53, 57] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,5, false⟩, [10, 11, 9, 4, 13, 3], ⟨457, true, (186219/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [3, 8, 6, 1, 3], ⟨136, false, (30293/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [3, 13, 14, 1, 2, 10, 0], ⟨367, false, (112537/1000000)⟩⟩]
def state17 : List Endpoint := [⟨367, false, (112537/1000000)⟩, ⟨136, false, (30293/100000)⟩, ⟨457, true, (186219/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : BoundsRmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBEP hBFP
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  exact false_of_endpoints (index := areaIndex (3,6,7))
    (l := 9) (u := 0) (low := (2361/20000)) (high := (112537/1000000))
    hstate17 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : False := by
  have hbox := BoundsRmmpmp.bounds_hold p hc  hEHQ hAFP hAFQ hAEP hAQS
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBEP hBFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmpmppp
