module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsR

/-! The scalar contradiction of the HA/RE route Rmmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmmmmp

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

open MixedSigns.RE_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (2,4,7) false, Bracket.fact (5,0,7) true, Bracket.fact (2,4,6) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (6,9,2) true, Bracket.fact (1,6,2) false, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (7,2,1) false, Bracket.fact (7,2,5) false, Bracket.fact (7,0,3) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) false, Bracket.fact (2,5,6) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) false :: Bracket.fact (2,5,6) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((253826001101/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (3,5,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((39280574551353/552200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (4,6,9) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((10658156073769/690250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (5,6,8) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  let tb11 := (Bracket.fact (1,6,2) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,8) false) :: tb3
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨1, .hull 6, .central false, .hull 4, false, false⟩]) ht3 (by rfl)
  let tb17 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (6,9,2) true) :: tb11
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    exact p.exit_cap_outside (k := 1) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb18 := (Bracket.fact (2,4,6) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (5,0,7) true) := by
    apply Bracket.fact_intro (5,0,7) true
    exact p.entry_cap_outside (k := 5) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb19 := (Bracket.fact (5,0,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (2,4,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 4) (W 5) := ⟨Bracket.read_sound (b := (2,4,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (5,2,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 5) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,2,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,4,7) false
    exact h
  let tb20 := (Bracket.fact (2,4,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  let tb22 := (Bracket.fact (0,7,9) true) :: (Bracket.fact (0,4,7) false) :: tb20
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    applyTrace_sound (steps := [(⟨0,2,4,6,7⟩, Bracket.fact (0,4,7) false), (⟨0,2,4,7,9⟩, Bracket.fact (0,7,9) true)]) ht20 (by decide +kernel)
  exact ht22

def seeds : List Endpoint := [⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3062019155167/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10257793639/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨34, true, (347/500)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((141208199/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52743206361/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52743206361/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (3062019155167/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-3062019155167/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (283799081883/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-283799081883/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10257793639/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10257793639/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (5180129643639/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-5180129643639/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,2,3,4,8⟩
def clause : Clause := [[(-1,[23, 48]), (-1,[24, 38]), (1,[28, 34])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,3,4,6,7⟩
def clause : Clause := [[(-1,[34, 67]), (1,[36, 47]), (-1,[37, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,4,6,7,8⟩
def clause : Clause := [[(-1,[46, 78]), (1,[47, 68]), (-1,[48, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,4,5,7⟩
def clause : Clause := [[(-1,[34, 357]), (-1,[35, 347]), (1,[37, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(1,[345, 137]), (-1,[134, 357]), (-1,[347, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [[(1,[34, 478]), (-1,[47, 348]), (-1,[48, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,2,6,8⟩
def clause : Clause := [[(-1,[25, 568]), (1,[56, 258]), (-1,[58, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,2,1,6,8⟩
def clause : Clause := [[(-1,[125, 568]), (-1,[256, 158]), (1,[258, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(1,[37, 457]), (-1,[47, 357]), (-1,[57, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,2,3,4⟩
def clause : Clause := [[(-1,[28, 348]), (1,[38, 248]), (-1,[48, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,2,5,6⟩
def clause : Clause := [[(-1,[28, 568]), (1,[58, 268]), (-1,[68, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,0,4,6,7⟩
def clause : Clause := [[(-1,[48, 678]), (-1,[68, 478]), (1,[78, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,2,5,6,7⟩
def clause : Clause := [[(-1,[258, 678]), (-1,[268, 578]), (1,[278, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 7 2 5 6 8
def clause : Clause := [[(-1,[256, 78]), (-1,[568, 27]), (1,[268, 57]), (-1,[258, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 8 3 4 5 1
def clause : Clause := [[(-1,[345, 18]), (-1,[145, 38]), (-1,[135, 48]), (1,[134, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 3 0 4 6 8
def clause : Clause := [[(-1,[46, 238]), (-1,[468, 23]), (-1,[68, 234]), (1,[48, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 5 0 1 6 7
def clause : Clause := [[(1,[16, 257]), (-1,[167, 25]), (-1,[67, 125]), (-1,[17, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 5 0 6 7 8
def clause : Clause := [[(-1,[67, 258]), (-1,[678, 25]), (-1,[78, 256]), (1,[68, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 5 3 4 1 6
def clause : Clause := [[(-1,[134, 256]), (1,[146, 235]), (-1,[136, 245]), (-1,[346, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 5 3 1 6 8
def clause : Clause := [[(-1,[136, 258]), (1,[168, 235]), (-1,[368, 125]), (-1,[138, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [[(-1,[46, 137]), (1,[467, 13]), (-1,[67, 134]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 0 2 5 8
def clause : Clause := [[(-1,[25, 678]), (-1,[258, 67]), (1,[58, 267]), (-1,[28, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 7 0 3 4 8
def clause : Clause := [[(-1,[34, 678]), (-1,[348, 67]), (1,[48, 367]), (-1,[38, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(-1,[46]), (-1,[67]), (1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(1,[346]), (-1,[367]), (-1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (-1,[478]), (1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.supportPent (0,1,9,5,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,2,8)]), (1,[(2,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 0 7 2 5 1 6
def clause : Clause := [[(-1,[125, 67]), (-1,[156, 27]), (1,[126, 57]), (-1,[256, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 0 8 3 5 1 7
def clause : Clause := [[(-1,[135, 78]), (-1,[157, 38]), (1,[137, 58]), (-1,[357, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 4 0 6 7 8
def clause : Clause := [[(-1,[67, 348]), (-1,[678, 34]), (1,[78, 346]), (-1,[68, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(-1,[34, 678]), (-1,[347, 68]), (-1,[47, 368]), (1,[37, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.supportQuad (0,4,8,3) [6, 7] false 2
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨3,0,5,1,7⟩
def clause : Clause := [[(1,[35, 137]), (-1,[13, 357]), (-1,[37, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨7,0,3,4,8⟩
def clause : Clause := [[(1,[37, 478]), (-1,[47, 378]), (-1,[78, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨6,0,4,5,8⟩
def clause : Clause := [[(-1,[46, 568]), (1,[56, 468]), (-1,[68, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(1,[35, 147]), (-1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(-1,[256]), (-1,[267]), (1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,7) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C48.terms (by
      have hS := p.triangle_spread (i := 4) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 4) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C49.terms (by
      have hS := p.triangle_spread (i := 5) (j := 1) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 2) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 2) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (0,4,8,3) [6, 7] false 2 (by decide +kernel) (by decide +kernel),
    signed_clause hs C66.terms (by
      have h := p.upper_area.2
      norm_num [C66.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    signed_clause hs C73.terms (by
      have h := p.upper_area.1
      norm_num [C73.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 56, 32], ⟨37, false, (465181/1000000)⟩⟩, ⟨.polynomial 1, [11, 58, 49], ⟨468, false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [12, 49, 23], ⟨47, false, (566989/1000000)⟩⟩, ⟨.polynomial 3, [11, 50, 20], ⟨57, false, (138099/200000)⟩⟩, ⟨.polynomial 4, [6, 43, 41], ⟨568, false, (65333/100000)⟩⟩, ⟨.polynomial 5, [7, 41, 22], ⟨257, false, (65333/100000)⟩⟩, ⟨.polynomial 6, [74, 61, 73, 65, 20], ⟨28, true, (108087/1000000)⟩⟩, ⟨.polynomial 7, [69, 56, 67, 64, 4], ⟨36, true, (129087/1000000)⟩⟩]
def state0 : List Endpoint := [⟨36, true, (129087/1000000)⟩, ⟨28, true, (108087/1000000)⟩, ⟨257, false, (65333/100000)⟩, ⟨568, false, (65333/100000)⟩, ⟨57, false, (138099/200000)⟩, ⟨47, false, (566989/1000000)⟩, ⟨468, false, (566989/1000000)⟩, ⟨37, false, (465181/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [65, 55, 63, 57, 5], ⟨68, true, (129087/1000000)⟩⟩, ⟨.polynomial 9, [51, 48, 50, 49, 13], ⟨126, true, (101353/1000000)⟩⟩, ⟨.polynomial 10, [72, 39, 71, 42, 11], ⟨37, true, (48143/250000)⟩⟩, ⟨.polynomial 11, [56, 39, 55, 41, 17], ⟨138, true, (787/5000)⟩⟩, ⟨.polynomial 12, [46, 41, 44, 42, 13], ⟨137, true, (72309/500000)⟩⟩, ⟨.polynomial 13, [69, 44, 68, 45, 27], ⟨478, true, (108087/1000000)⟩⟩, ⟨.polynomial 14, [80, 32, 67, 53, 16], ⟨56, true, (26061/200000)⟩⟩, ⟨.polynomial 15, [55, 33, 54, 35, 17], ⟨156, true, (118611/1000000)⟩⟩]
def state1 : List Endpoint := [⟨156, true, (118611/1000000)⟩, ⟨56, true, (26061/200000)⟩, ⟨478, true, (108087/1000000)⟩, ⟨137, true, (72309/500000)⟩, ⟨138, true, (787/5000)⟩, ⟨37, true, (48143/250000)⟩, ⟨126, true, (101353/1000000)⟩, ⟨68, true, (129087/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [72, 45, 70, 48, 15], ⟨457, true, (27889/250000)⟩⟩, ⟨.polynomial 17, [10, 48, 72, 61, 20], ⟨38, true, (113023/1000000)⟩⟩, ⟨.polynomial 18, [11, 36, 9, 56, 26], ⟨268, true, (27323/200000)⟩⟩, ⟨.polynomial 19, [74, 34, 10, 5, 17], ⟨78, true, (138441/1000000)⟩⟩, ⟨.polynomial 20, [58, 35, 1, 37, 15], ⟨278, true, (29559/250000)⟩⟩, ⟨.polynomial 21, [60, 1, 39, 84, 59, 70, 17], ⟨268, true, (29939/200000)⟩⟩, ⟨.polynomial 22, [57, 73, 46, 4, 52, 77, 30], ⟨134, true, (225539/500000)⟩⟩, ⟨.polynomial 23, [53, 14, 7, 5, 50, 76, 30], ⟨356, true, (35701/200000)⟩⟩]
def state2 : List Endpoint := [⟨356, true, (35701/200000)⟩, ⟨134, true, (225539/500000)⟩, ⟨268, true, (29939/200000)⟩, ⟨278, true, (29559/250000)⟩, ⟨78, true, (138441/1000000)⟩, ⟨268, true, (27323/200000)⟩, ⟨38, true, (113023/1000000)⟩, ⟨457, true, (27889/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [81, 68, 46, 92, 15, 70, 34], ⟨236, true, (46887/500000)⟩⟩, ⟨.polynomial 25, [41, 91, 74, 65, 77, 64, 19], ⟨16, true, (51427/500000)⟩⟩, ⟨.polynomial 26, [75, 64, 41, 92, 6, 65, 20], ⟨68, true, (141367/1000000)⟩⟩, ⟨.polynomial 27, [4, 66, 54, 70, 60, 67, 33], ⟨146, true, (48747/250000)⟩⟩, ⟨.polynomial 28, [55, 66, 54, 68, 16, 67, 34], ⟨168, true, (140093/1000000)⟩⟩, ⟨.polynomial 29, [86, 16, 78, 6, 85, 56, 41], ⟨467, true, (61627/500000)⟩⟩, ⟨.polynomial 30, [15, 17, 79, 60, 84, 57, 42], ⟨567, true, (129503/1000000)⟩⟩, ⟨.polynomial 31, [74, 58, 70, 8, 72, 61, 36], ⟨456, true, (164513/1000000)⟩⟩]
def state3 : List Endpoint := [⟨456, true, (164513/1000000)⟩, ⟨567, true, (129503/1000000)⟩, ⟨467, true, (61627/500000)⟩, ⟨168, true, (140093/1000000)⟩, ⟨146, true, (48747/250000)⟩, ⟨68, true, (141367/1000000)⟩, ⟨16, true, (51427/500000)⟩, ⟨236, true, (46887/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨456, true, (164513/1000000)⟩, ⟨567, true, (129503/1000000)⟩, ⟨467, true, (61627/500000)⟩, ⟨168, true, (140093/1000000)⟩, ⟨146, true, (48747/250000)⟩, ⟨68, true, (141367/1000000)⟩, ⟨16, true, (51427/500000)⟩, ⟨236, true, (46887/500000)⟩, ⟨356, true, (35701/200000)⟩, ⟨268, true, (29939/200000)⟩, ⟨278, true, (29559/250000)⟩, ⟨78, true, (138441/1000000)⟩, ⟨38, true, (113023/1000000)⟩, ⟨457, true, (27889/250000)⟩, ⟨56, true, (26061/200000)⟩, ⟨478, true, (108087/1000000)⟩, ⟨37, true, (48143/250000)⟩, ⟨126, true, (101353/1000000)⟩, ⟨36, true, (129087/1000000)⟩, ⟨28, true, (108087/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10257793639/63001000000)⟩, ⟨34, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 17, 18, 21, 22, 24, 25, 32, 33, 34, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 55, 56, 57, 59, 60, 61, 62, 63, 64, 70, 71, 72, 73, 76, 81, 82, 85, 87, 89, 90, 94, 96, 97, 98, 99, 100] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [60, 33, 46, 51, 19, 1, 26], ⟨267, true, (53327/500000)⟩⟩, ⟨.polynomial 33, [58, 34, 45, 52, 13, 3, 29], ⟨367, true, (115701/1000000)⟩⟩, ⟨.polynomial 34, [57, 53, 4], ⟨47, true, (154627/500000)⟩⟩, ⟨.polynomial 35, [31, 14, 18], ⟨47, false, (506461/1000000)⟩⟩, ⟨.polynomial 36, [18, 55, 5], ⟨57, true, (44101/125000)⟩⟩, ⟨.polynomial 37, [31, 16, 40], ⟨57, false, (322527/500000)⟩⟩, ⟨.polynomial 38, [12, 57, 40], ⟨17, true, (144427/500000)⟩⟩, ⟨.polynomial 39, [13, 12, 10], ⟨18, true, (192157/500000)⟩⟩]
def state4 : List Endpoint := [⟨18, true, (192157/500000)⟩, ⟨17, true, (144427/500000)⟩, ⟨57, false, (322527/500000)⟩, ⟨57, true, (44101/125000)⟩, ⟨47, false, (506461/1000000)⟩, ⟨47, true, (154627/500000)⟩, ⟨367, true, (115701/1000000)⟩, ⟨267, true, (53327/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [15, 55, 16], ⟨235, true, (365279/1000000)⟩⟩, ⟨.polynomial 41, [58, 56, 9], ⟨245, true, (350513/1000000)⟩⟩, ⟨.polynomial 42, [27, 19, 13], ⟨128, true, (391141/1000000)⟩⟩, ⟨.polynomial 43, [56, 53, 24], ⟨345, true, (74389/250000)⟩⟩, ⟨.polynomial 44, [57, 10, 14], ⟨346, true, (66391/200000)⟩⟩, ⟨.polynomial 45, [15, 28, 46], ⟨468, true, (324341/1000000)⟩⟩, ⟨.polynomial 46, [15, 49, 47], ⟨568, true, (315503/1000000)⟩⟩, ⟨.polynomial 47, [8, 9], ⟨15, true, (26679/250000)⟩⟩]
def state5 : List Endpoint := [⟨15, true, (26679/250000)⟩, ⟨568, true, (315503/1000000)⟩, ⟨468, true, (324341/1000000)⟩, ⟨346, true, (66391/200000)⟩, ⟨345, true, (74389/250000)⟩, ⟨128, true, (391141/1000000)⟩, ⟨245, true, (350513/1000000)⟩, ⟨235, true, (365279/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [48, 3, 71, 34, 0, 59, 54], ⟨156, true, (146041/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,3, true⟩, [49, 62, 14, 33, 49], ⟨37, false, (434927/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,5, false⟩, [50, 63, 15, 34, 74, 6], ⟨457, true, (32001/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [51, 64, 16, 35, 73, 63], ⟨478, true, (13931/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [52, 65, 17, 36, 4, 63, 58], ⟨157, true, (232739/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [51, 61, 27, 39, 16, 63, 0], ⟨567, true, (156941/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,3, false⟩, [18, 24, 73, 77, 79, 38], ⟨36, true, (81399/500000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,8, false⟩, [19, 25, 74, 78, 77, 34], ⟨68, true, (76429/500000)⟩⟩]
def state6 : List Endpoint := [⟨68, true, (76429/500000)⟩, ⟨36, true, (81399/500000)⟩, ⟨567, true, (156941/1000000)⟩, ⟨157, true, (232739/1000000)⟩, ⟨478, true, (13931/125000)⟩, ⟨457, true, (32001/250000)⟩, ⟨37, false, (434927/1000000)⟩, ⟨156, true, (146041/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [52, 10, 0, 79, 56, 68], ⟨346, false, (552347/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [53, 11, 1, 80, 53], ⟨468, false, (507131/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,8, false⟩, [20, 4, 77, 40, 45, 72, 36], ⟨268, true, (19461/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [53, 12, 3, 41, 89, 18, 77], ⟨236, true, (35121/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,5, false⟩, [54, 63, 39, 23, 88, 50], ⟨257, false, (120131/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [52, 69, 46, 1, 19, 17, 67], ⟨456, true, (91111/500000)⟩⟩, ⟨.barycentric ⟨(2,7,5), 6, 3,8, false⟩, [1, 8, 29, 77, 80, 71, 69], ⟨368, true, (63013/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,5, true⟩, [53, 16, 4, 78, 91, 84], ⟨56, true, (34323/250000)⟩⟩]
def state7 : List Endpoint := [⟨56, true, (34323/250000)⟩, ⟨368, true, (63013/500000)⟩, ⟨456, true, (91111/500000)⟩, ⟨257, false, (120131/200000)⟩, ⟨236, true, (35121/250000)⟩, ⟨268, true, (19461/100000)⟩, ⟨468, false, (507131/1000000)⟩, ⟨346, false, (552347/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [54, 17, 5, 79, 91, 16, 24], ⟨16, true, (64229/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 2,1, true⟩, [55, 18, 6, 80, 81, 22], ⟨126, true, (108931/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 5,8, false⟩, [56, 19, 7, 81, 56], ⟨568, false, (13793/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [56, 16, 77, 80, 97, 96, 95], ⟨27, true, (67467/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [57, 17, 78, 81, 76, 40, 19], ⟨167, true, (118627/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [11, 70, 17, 39, 94, 14, 49], ⟨37, true, (230503/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,8, false⟩, [12, 71, 18, 40, 92, 14], ⟨78, true, (160861/1000000)⟩⟩, ⟨.polynomial 48, [90, 37], ⟨34, true, (715551/1000000)⟩⟩]
def state8 : List Endpoint := [⟨34, true, (715551/1000000)⟩, ⟨78, true, (160861/1000000)⟩, ⟨37, true, (230503/1000000)⟩, ⟨167, true, (118627/1000000)⟩, ⟨27, true, (67467/500000)⟩, ⟨568, false, (13793/25000)⟩, ⟨126, true, (108931/1000000)⟩, ⟨16, true, (64229/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨34, true, (715551/1000000)⟩, ⟨78, true, (160861/1000000)⟩, ⟨37, true, (230503/1000000)⟩, ⟨167, true, (118627/1000000)⟩, ⟨27, true, (67467/500000)⟩, ⟨568, false, (13793/25000)⟩, ⟨126, true, (108931/1000000)⟩, ⟨16, true, (64229/500000)⟩, ⟨56, true, (34323/250000)⟩, ⟨368, true, (63013/500000)⟩, ⟨456, true, (91111/500000)⟩, ⟨236, true, (35121/250000)⟩, ⟨268, true, (19461/100000)⟩, ⟨468, false, (507131/1000000)⟩, ⟨346, false, (552347/1000000)⟩, ⟨68, true, (76429/500000)⟩, ⟨36, true, (81399/500000)⟩, ⟨567, true, (156941/1000000)⟩, ⟨157, true, (232739/1000000)⟩, ⟨478, true, (13931/125000)⟩, ⟨457, true, (32001/250000)⟩, ⟨37, false, (434927/1000000)⟩, ⟨156, true, (146041/1000000)⟩, ⟨346, true, (66391/200000)⟩, ⟨47, true, (154627/500000)⟩, ⟨267, true, (53327/500000)⟩, ⟨168, true, (140093/1000000)⟩, ⟨38, true, (113023/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 37, 39, 43, 52, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 99, 100, 101, 102] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 49, [25, 41], ⟨258, true, (88313/125000)⟩⟩, ⟨.polynomial 50, [17, 8, 48], ⟨13, true, (6004/15625)⟩⟩, ⟨.polynomial 2, [38, 3, 21], ⟨47, false, (12017/25000)⟩⟩, ⟨.polynomial 51, [11, 60, 20], ⟨57, true, (387233/1000000)⟩⟩, ⟨.polynomial 3, [38, 5, 46], ⟨57, false, (311317/500000)⟩⟩, ⟨.polynomial 52, [12, 62, 8], ⟨17, true, (68017/200000)⟩⟩, ⟨.polynomial 53, [13, 21, 32], ⟨18, true, (421409/1000000)⟩⟩, ⟨.polynomial 54, [18, 13, 54], ⟨123, true, (68483/200000)⟩⟩]
def state9 : List Endpoint := [⟨123, true, (68483/200000)⟩, ⟨18, true, (421409/1000000)⟩, ⟨17, true, (68017/200000)⟩, ⟨57, false, (311317/500000)⟩, ⟨57, true, (387233/1000000)⟩, ⟨47, false, (12017/25000)⟩, ⟨13, true, (6004/15625)⟩, ⟨258, true, (88313/125000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 55, [63, 61, 18], ⟨245, true, (184111/500000)⟩⟩, ⟨.polynomial 56, [61, 58, 29], ⟨345, true, (78501/250000)⟩⟩, ⟨.polynomial 57, [27, 52, 51], ⟨568, true, (342941/1000000)⟩⟩, ⟨.polynomial 6, [77, 71, 76, 38, 51], ⟨28, true, (2869/25000)⟩⟩, ⟨.polynomial 7, [12, 69, 14, 73, 9], ⟨36, true, (91519/500000)⟩⟩, ⟨.polynomial 8, [74, 14, 73, 70, 10], ⟨68, true, (33079/200000)⟩⟩, ⟨.polynomial 11, [6, 62, 70, 64, 46], ⟨138, true, (180897/1000000)⟩⟩, ⟨.polynomial 14, [79, 4, 74, 68, 45], ⟨56, true, (28509/200000)⟩⟩]
def state10 : List Endpoint := [⟨56, true, (28509/200000)⟩, ⟨138, true, (180897/1000000)⟩, ⟨68, true, (33079/200000)⟩, ⟨36, true, (91519/500000)⟩, ⟨28, true, (2869/25000)⟩, ⟨568, true, (342941/1000000)⟩, ⟨345, true, (78501/250000)⟩, ⟨245, true, (184111/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 16, [40, 65, 12, 68, 37], ⟨457, true, (148929/1000000)⟩⟩, ⟨.polynomial 58, [5, 65, 76, 73, 47], ⟨38, true, (28761/250000)⟩⟩, ⟨.polynomial 19, [78, 59, 4, 37, 31], ⟨78, true, (5113/31250)⟩⟩, ⟨.polynomial 20, [18, 60, 31, 61, 24], ⟨278, true, (30379/200000)⟩⟩, ⟨.polynomial 59, [74, 77, 42, 24, 73, 14, 15], ⟨126, true, (1247/10000)⟩⟩, ⟨.polynomial 21, [74, 2, 10, 25, 20, 78, 16], ⟨268, true, (102143/500000)⟩⟩, ⟨.polynomial 22, [12, 15, 67, 4, 72, 82, 56], ⟨134, true, (513523/1000000)⟩⟩, ⟨.polynomial 23, [73, 9, 45, 5, 70, 82, 56], ⟨356, true, (102053/500000)⟩⟩]
def state11 : List Endpoint := [⟨356, true, (102053/500000)⟩, ⟨134, true, (513523/1000000)⟩, ⟨268, true, (102143/500000)⟩, ⟨126, true, (1247/10000)⟩, ⟨278, true, (30379/200000)⟩, ⟨78, true, (5113/31250)⟩, ⟨38, true, (28761/250000)⟩, ⟨457, true, (148929/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 60, [74, 5, 42, 6, 73, 17, 58], ⟨137, true, (78457/500000)⟩⟩, ⟨.polynomial 61, [23, 78, 72, 89, 12, 79, 57], ⟨16, true, (34017/250000)⟩⟩, ⟨.polynomial 27, [3, 79, 73, 17, 49, 80, 58], ⟨146, true, (116807/500000)⟩⟩, ⟨.polynomial 28, [74, 26, 36, 81, 12, 80, 59], ⟨168, true, (156947/1000000)⟩⟩, ⟨.polynomial 62, [85, 79, 69, 28, 14, 80, 42], ⟨78, true, (32797/200000)⟩⟩, ⟨.polynomial 29, [90, 4, 86, 6, 53, 76, 67], ⟨467, true, (138049/1000000)⟩⟩, ⟨.polynomial 31, [21, 77, 83, 7, 85, 80, 61], ⟨456, true, (46471/250000)⟩⟩, ⟨.polynomial 32, [95, 72, 30, 88, 19, 48, 65], ⟨267, true, (112559/1000000)⟩⟩]
def state12 : List Endpoint := [⟨267, true, (112559/1000000)⟩, ⟨456, true, (46471/250000)⟩, ⟨467, true, (138049/1000000)⟩, ⟨78, true, (32797/200000)⟩, ⟨168, true, (156947/1000000)⟩, ⟨146, true, (116807/500000)⟩, ⟨16, true, (34017/250000)⟩, ⟨137, true, (78457/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨267, true, (112559/1000000)⟩, ⟨456, true, (46471/250000)⟩, ⟨467, true, (138049/1000000)⟩, ⟨78, true, (32797/200000)⟩, ⟨168, true, (156947/1000000)⟩, ⟨146, true, (116807/500000)⟩, ⟨16, true, (34017/250000)⟩, ⟨356, true, (102053/500000)⟩, ⟨268, true, (102143/500000)⟩, ⟨126, true, (1247/10000)⟩, ⟨278, true, (30379/200000)⟩, ⟨38, true, (28761/250000)⟩, ⟨457, true, (148929/1000000)⟩, ⟨56, true, (28509/200000)⟩, ⟨68, true, (33079/200000)⟩, ⟨36, true, (91519/500000)⟩, ⟨28, true, (2869/25000)⟩, ⟨568, true, (342941/1000000)⟩, ⟨258, true, (88313/125000)⟩, ⟨34, true, (715551/1000000)⟩, ⟨167, true, (118627/1000000)⟩, ⟨27, true, (67467/500000)⟩, ⟨368, true, (63013/500000)⟩, ⟨236, true, (35121/250000)⟩, ⟨468, false, (507131/1000000)⟩, ⟨567, true, (156941/1000000)⟩, ⟨478, true, (13931/125000)⟩, ⟨47, true, (154627/500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 14, 15, 16, 18, 19, 20, 21, 31, 32, 35, 36, 41, 43, 45, 49, 51, 56, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 33, [19, 40, 50, 56, 11, 2, 35], ⟨367, true, (60477/500000)⟩⟩, ⟨.polynomial 63, [20, 41, 52, 15, 28, 23, 25], ⟨37, true, (238403/1000000)⟩⟩, ⟨.polynomial 34, [62, 58, 4], ⟨47, true, (324049/1000000)⟩⟩, ⟨.polynomial 35, [38, 6, 29], ⟨47, false, (119389/250000)⟩⟩, ⟨.polynomial 36, [17, 60, 29], ⟨57, true, (196243/500000)⟩⟩, ⟨.polynomial 37, [38, 8, 46], ⟨57, false, (61951/100000)⟩⟩, ⟨.polynomial 38, [12, 62, 26], ⟨17, true, (69539/200000)⟩⟩, ⟨.polynomial 39, [13, 21, 11], ⟨18, true, (45841/100000)⟩⟩]
def state13 : List Endpoint := [⟨18, true, (45841/100000)⟩, ⟨17, true, (69539/200000)⟩, ⟨57, false, (61951/100000)⟩, ⟨57, true, (196243/500000)⟩, ⟨47, false, (119389/250000)⟩, ⟨47, true, (324049/1000000)⟩, ⟨37, true, (238403/1000000)⟩, ⟨367, true, (60477/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 40, [31, 60, 15], ⟨235, true, (43759/100000)⟩⟩, ⟨.polynomial 41, [63, 61, 10], ⟨245, true, (92971/250000)⟩⟩, ⟨.polynomial 42, [19, 18, 14], ⟨128, true, (485933/1000000)⟩⟩, ⟨.polynomial 43, [62, 59, 23], ⟨345, true, (334929/1000000)⟩⟩, ⟨.polynomial 44, [63, 11, 14], ⟨346, true, (352003/1000000)⟩⟩, ⟨.polynomial 45, [15, 39, 53], ⟨468, true, (342497/1000000)⟩⟩, ⟨.polynomial 47, [7, 8], ⟨15, true, (137137/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [54, 2, 75, 30, 0, 64, 59], ⟨156, true, (41027/250000)⟩⟩]
def state14 : List Endpoint := [⟨156, true, (41027/250000)⟩, ⟨15, true, (137137/1000000)⟩, ⟨468, true, (342497/1000000)⟩, ⟨346, true, (352003/1000000)⟩, ⟨345, true, (334929/1000000)⟩, ⟨128, true, (485933/1000000)⟩, ⟨245, true, (92971/250000)⟩, ⟨235, true, (43759/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 0,3, true⟩, [55, 67, 13, 14, 55], ⟨37, false, (105033/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [56, 68, 14, 15, 76, 67], ⟨478, true, (28273/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [57, 69, 15, 16, 3, 67, 62], ⟨157, true, (123263/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [56, 65, 25, 34, 14, 67, 0], ⟨567, true, (177779/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,3, false⟩, [16, 22, 76, 80, 39, 18], ⟨36, true, (92887/500000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,8, false⟩, [17, 23, 77, 81, 80, 24], ⟨68, true, (33417/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [57, 8, 0, 82, 61, 72], ⟨346, false, (536529/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [58, 9, 1, 83, 58], ⟨468, false, (61613/125000)⟩⟩]
def state15 : List Endpoint := [⟨468, false, (61613/125000)⟩, ⟨346, false, (536529/1000000)⟩, ⟨68, true, (33417/200000)⟩, ⟨36, true, (92887/500000)⟩, ⟨567, true, (177779/1000000)⟩, ⟨157, true, (123263/500000)⟩, ⟨478, true, (28273/250000)⟩, ⟨37, false, (105033/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 2,8, false⟩, [18, 4, 80, 37, 40, 42, 34], ⟨268, true, (26517/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [58, 42, 3, 38, 90, 16, 80], ⟨236, true, (4959/31250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,5, false⟩, [59, 67, 29, 21, 89, 56], ⟨257, false, (288097/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [58, 73, 36, 1, 17, 15, 71], ⟨456, true, (49613/250000)⟩⟩, ⟨.barycentric ⟨(2,7,5), 6, 3,8, false⟩, [1, 8, 28, 80, 83, 75, 73], ⟨368, true, (64667/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [59, 46, 4, 81, 91, 14, 21], ⟨16, true, (144643/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 2,1, true⟩, [60, 47, 5, 82, 83, 19], ⟨126, true, (125341/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 5,8, false⟩, [61, 48, 6, 83, 61], ⟨568, false, (267097/500000)⟩⟩]
def state16 : List Endpoint := [⟨568, false, (267097/500000)⟩, ⟨126, true, (125341/1000000)⟩, ⟨16, true, (144643/1000000)⟩, ⟨368, true, (64667/500000)⟩, ⟨456, true, (49613/250000)⟩, ⟨257, false, (288097/500000)⟩, ⟨236, true, (4959/31250)⟩, ⟨268, true, (26517/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [61, 44, 80, 83, 78, 37, 16], ⟨167, true, (127999/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [9, 73, 15, 35, 52, 12, 44], ⟨37, true, (122287/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,8, false⟩, [10, 74, 16, 36, 93, 12], ⟨78, true, (84639/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [3, 75, 76, 15, 26, 9, 90], ⟨237, true, (82213/500000)⟩⟩, ⟨.polynomial 48, [92, 35], ⟨34, true, (180201/250000)⟩⟩, ⟨.polynomial 49, [37, 77], ⟨258, true, (712409/1000000)⟩⟩, ⟨.polynomial 2, [73, 3, 20], ⟨47, false, (470619/1000000)⟩⟩, ⟨.polynomial 51, [52, 95, 19], ⟨57, true, (103331/250000)⟩⟩]
def state17 : List Endpoint := [⟨57, true, (103331/250000)⟩, ⟨47, false, (470619/1000000)⟩, ⟨258, true, (712409/1000000)⟩, ⟨34, true, (180201/250000)⟩, ⟨237, true, (82213/500000)⟩, ⟨78, true, (84639/500000)⟩, ⟨37, true, (122287/500000)⟩, ⟨167, true, (127999/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨57, true, (103331/250000)⟩, ⟨47, false, (470619/1000000)⟩, ⟨258, true, (712409/1000000)⟩, ⟨34, true, (180201/250000)⟩, ⟨237, true, (82213/500000)⟩, ⟨78, true, (84639/500000)⟩, ⟨37, true, (122287/500000)⟩, ⟨167, true, (127999/1000000)⟩, ⟨568, false, (267097/500000)⟩, ⟨126, true, (125341/1000000)⟩, ⟨16, true, (144643/1000000)⟩, ⟨368, true, (64667/500000)⟩, ⟨456, true, (49613/250000)⟩, ⟨236, true, (4959/31250)⟩, ⟨268, true, (26517/125000)⟩, ⟨468, false, (61613/125000)⟩, ⟨346, false, (536529/1000000)⟩, ⟨68, true, (33417/200000)⟩, ⟨567, true, (177779/1000000)⟩, ⟨157, true, (123263/500000)⟩, ⟨478, true, (28273/250000)⟩, ⟨37, false, (105033/250000)⟩, ⟨156, true, (41027/250000)⟩, ⟨346, true, (352003/1000000)⟩, ⟨345, true, (334929/1000000)⟩, ⟨47, true, (324049/1000000)⟩, ⟨168, true, (156947/1000000)⟩, ⟨38, true, (28761/250000)⟩, ⟨27, true, (67467/500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 27, 28, 37, 44, 51, 61, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 3, [34, 5, 42], ⟨57, false, (614217/1000000)⟩⟩, ⟨.polynomial 52, [11, 58, 8], ⟨17, true, (182821/500000)⟩⟩, ⟨.polynomial 53, [12, 19, 28], ⟨18, true, (18747/40000)⟩⟩, ⟨.polynomial 54, [16, 12, 50], ⟨123, true, (377029/1000000)⟩⟩, ⟨.polynomial 55, [59, 57, 16], ⟨245, true, (96113/250000)⟩⟩, ⟨.polynomial 57, [23, 47, 46], ⟨568, true, (363779/1000000)⟩⟩, ⟨.polynomial 6, [72, 66, 71, 33, 46], ⟨28, true, (57717/500000)⟩⟩, ⟨.polynomial 7, [10, 64, 13, 68, 8], ⟨36, true, (19077/100000)⟩⟩]
def state18 : List Endpoint := [⟨36, true, (19077/100000)⟩, ⟨28, true, (57717/500000)⟩, ⟨568, true, (363779/1000000)⟩, ⟨245, true, (96113/250000)⟩, ⟨123, true, (377029/1000000)⟩, ⟨18, true, (18747/40000)⟩, ⟨17, true, (182821/500000)⟩, ⟨57, false, (614217/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 8, [69, 13, 68, 65, 9], ⟨68, true, (85297/500000)⟩⟩, ⟨.polynomial 11, [5, 57, 65, 59, 42], ⟨138, true, (96861/500000)⟩⟩, ⟨.polynomial 64, [34, 57, 33, 60, 39], ⟨356, true, (42241/200000)⟩⟩, ⟨.polynomial 14, [75, 5, 70, 64, 42], ⟨56, true, (73267/500000)⟩⟩, ⟨.polynomial 16, [37, 61, 12, 64, 33], ⟨457, true, (20403/125000)⟩⟩, ⟨.polynomial 58, [6, 61, 72, 69, 44], ⟨38, true, (28817/250000)⟩⟩, ⟨.polynomial 19, [74, 55, 5, 34, 29], ⟨78, true, (170083/1000000)⟩⟩, ⟨.polynomial 20, [17, 56, 29, 57, 23], ⟨278, true, (160957/1000000)⟩⟩]
def state19 : List Endpoint := [⟨278, true, (160957/1000000)⟩, ⟨78, true, (170083/1000000)⟩, ⟨38, true, (28817/250000)⟩, ⟨457, true, (20403/125000)⟩, ⟨56, true, (73267/500000)⟩, ⟨356, true, (42241/200000)⟩, ⟨138, true, (96861/500000)⟩, ⟨68, true, (85297/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 59, [70, 73, 38, 44, 69, 14, 15], ⟨126, true, (134247/1000000)⟩⟩, ⟨.polynomial 22, [41, 14, 62, 3, 67, 77, 51], ⟨134, true, (541677/1000000)⟩⟩, ⟨.polynomial 60, [68, 3, 37, 4, 67, 15, 52], ⟨137, true, (167029/1000000)⟩⟩, ⟨.polynomial 27, [1, 72, 66, 14, 42, 73, 52], ⟨146, true, (61657/250000)⟩⟩, ⟨.polynomial 28, [67, 22, 31, 74, 10, 73, 53], ⟨168, true, (160503/1000000)⟩⟩, ⟨.polynomial 62, [78, 72, 62, 24, 12, 73, 37], ⟨78, true, (170631/1000000)⟩⟩, ⟨.polynomial 29, [83, 3, 79, 4, 47, 69, 60], ⟨467, true, (72763/500000)⟩⟩, ⟨.polynomial 32, [87, 64, 25, 80, 16, 41, 57], ⟨267, true, (116051/1000000)⟩⟩]
def state20 : List Endpoint := [⟨267, true, (116051/1000000)⟩, ⟨467, true, (72763/500000)⟩, ⟨78, true, (170631/1000000)⟩, ⟨168, true, (160503/1000000)⟩, ⟨146, true, (61657/250000)⟩, ⟨137, true, (167029/1000000)⟩, ⟨134, true, (541677/1000000)⟩, ⟨126, true, (134247/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 33, [27, 65, 75, 81, 10, 1, 60], ⟨367, true, (30697/250000)⟩⟩, ⟨.polynomial 63, [28, 66, 77, 16, 50, 36, 40], ⟨37, true, (126607/500000)⟩⟩, ⟨.polynomial 34, [87, 83, 3], ⟨47, true, (165763/500000)⟩⟩, ⟨.polynomial 35, [63, 5, 47], ⟨47, false, (234633/500000)⟩⟩, ⟨.polynomial 36, [16, 85, 46], ⟨57, true, (417313/1000000)⟩⟩, ⟨.polynomial 37, [63, 7, 71], ⟨57, false, (9576/15625)⟩⟩, ⟨.polynomial 39, [40, 21, 9], ⟨18, true, (23787/50000)⟩⟩, ⟨.polynomial 40, [44, 84, 20], ⟨235, true, (462893/1000000)⟩⟩]
def state21 : List Endpoint := [⟨235, true, (462893/1000000)⟩, ⟨18, true, (23787/50000)⟩, ⟨57, false, (9576/15625)⟩, ⟨57, true, (417313/1000000)⟩, ⟨47, false, (234633/500000)⟩, ⟨47, true, (165763/500000)⟩, ⟨37, true, (126607/500000)⟩, ⟨367, true, (30697/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨235, true, (462893/1000000)⟩, ⟨18, true, (23787/50000)⟩, ⟨57, false, (9576/15625)⟩, ⟨57, true, (417313/1000000)⟩, ⟨47, false, (234633/500000)⟩, ⟨47, true, (165763/500000)⟩, ⟨37, true, (126607/500000)⟩, ⟨367, true, (30697/250000)⟩, ⟨267, true, (116051/1000000)⟩, ⟨467, true, (72763/500000)⟩, ⟨78, true, (170631/1000000)⟩, ⟨168, true, (160503/1000000)⟩, ⟨146, true, (61657/250000)⟩, ⟨134, true, (541677/1000000)⟩, ⟨126, true, (134247/1000000)⟩, ⟨278, true, (160957/1000000)⟩, ⟨457, true, (20403/125000)⟩, ⟨56, true, (73267/500000)⟩, ⟨36, true, (19077/100000)⟩, ⟨28, true, (57717/500000)⟩, ⟨568, true, (363779/1000000)⟩, ⟨245, true, (96113/250000)⟩, ⟨17, true, (182821/500000)⟩, ⟨258, true, (712409/1000000)⟩, ⟨34, true, (180201/250000)⟩, ⟨237, true, (82213/500000)⟩, ⟨16, true, (144643/1000000)⟩, ⟨478, true, (28273/250000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 19, 20, 24, 25, 26, 27, 30, 34, 35, 36, 42, 52, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 43, [51, 48, 16], ⟨345, true, (43653/125000)⟩⟩, ⟨.polynomial 44, [52, 8, 10], ⟨346, true, (180657/500000)⟩⟩, ⟨.polynomial 45, [11, 29, 42], ⟨468, true, (175809/500000)⟩⟩, ⟨.polynomial 65, [27, 38], ⟨38, true, (115723/1000000)⟩⟩, ⟨.polynomial 47, [26, 6], ⟨15, true, (146591/1000000)⟩⟩, ⟨.polynomial 66, [4], ⟨135, false, (81347/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [45, 4, 66, 24, 1, 55, 50], ⟨156, true, (8417/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,3, true⟩, [46, 58, 12, 13, 46], ⟨37, false, (82531/200000)⟩⟩]
def state22 : List Endpoint := [⟨37, false, (82531/200000)⟩, ⟨156, true, (8417/50000)⟩, ⟨135, false, (81347/125000)⟩, ⟨15, true, (146591/1000000)⟩, ⟨38, true, (115723/1000000)⟩, ⟨468, true, (175809/500000)⟩, ⟨346, true, (180657/500000)⟩, ⟨345, true, (43653/125000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [47, 59, 13, 14, 67, 58], ⟨478, true, (56961/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [48, 60, 14, 15, 4, 58, 53], ⟨157, true, (12519/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [47, 56, 36, 28, 13, 58, 0], ⟨567, true, (18419/100000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,3, false⟩, [15, 20, 67, 71, 35, 17], ⟨36, true, (24129/125000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,8, false⟩, [16, 21, 68, 72, 71, 22], ⟨68, true, (85677/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [48, 10, 0, 73, 52, 63], ⟨346, false, (531783/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [49, 11, 1, 74, 49], ⟨468, false, (97727/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [17, 4, 71, 32, 80, 15, 40], ⟨236, true, (166207/1000000)⟩⟩]
def state23 : List Endpoint := [⟨236, true, (166207/1000000)⟩, ⟨468, false, (97727/200000)⟩, ⟨346, false, (531783/1000000)⟩, ⟨68, true, (85677/500000)⟩, ⟨36, true, (24129/125000)⟩, ⟨567, true, (18419/100000)⟩, ⟨157, true, (12519/50000)⟩, ⟨478, true, (56961/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 2,8, false⟩, [18, 5, 72, 33, 35, 39, 31], ⟨268, true, (216907/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,5, false⟩, [50, 58, 27, 20, 80, 47], ⟨257, false, (569829/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [49, 64, 32, 2, 39, 17, 62], ⟨456, true, (206189/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,5), 6, 3,8, false⟩, [1, 8, 27, 71, 74, 66, 64], ⟨368, true, (409/3125)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [50, 40, 3, 72, 82, 15, 21], ⟨16, true, (74629/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 5,8, false⟩, [51, 41, 4, 73, 51], ⟨568, false, (529423/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [51, 38, 70, 73, 68, 34, 15], ⟨167, true, (2617/20000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [9, 32, 30, 74, 88, 87, 84], ⟨27, true, (135947/1000000)⟩⟩]
def state24 : List Endpoint := [⟨27, true, (135947/1000000)⟩, ⟨167, true, (2617/20000)⟩, ⟨568, false, (529423/1000000)⟩, ⟨16, true, (74629/500000)⟩, ⟨368, true, (409/3125)⟩, ⟨456, true, (206189/1000000)⟩, ⟨257, false, (569829/1000000)⟩, ⟨268, true, (216907/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 0,8, false⟩, [9, 64, 15, 33, 83, 11], ⟨78, true, (43009/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [3, 65, 66, 14, 25, 9, 80], ⟨237, true, (42709/250000)⟩⟩, ⟨.polynomial 48, [82, 33], ⟨34, true, (361319/500000)⟩⟩, ⟨.polynomial 49, [35, 67], ⟨258, true, (715901/1000000)⟩⟩, ⟨.polynomial 50, [16, 7, 74], ⟨13, true, (43529/100000)⟩⟩, ⟨.polynomial 2, [64, 4, 20], ⟨47, false, (467031/1000000)⟩⟩, ⟨.polynomial 51, [47, 86, 19], ⟨57, true, (105931/250000)⟩⟩, ⟨.polynomial 3, [64, 6, 72], ⟨57, false, (611459/1000000)⟩⟩]
def state25 : List Endpoint := [⟨57, false, (611459/1000000)⟩, ⟨57, true, (105931/250000)⟩, ⟨47, false, (467031/1000000)⟩, ⟨13, true, (43529/100000)⟩, ⟨258, true, (715901/1000000)⟩, ⟨34, true, (361319/500000)⟩, ⟨237, true, (42709/250000)⟩, ⟨78, true, (43009/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 52, [11, 88, 9], ⟨17, true, (93277/250000)⟩⟩, ⟨.polynomial 53, [12, 20, 44], ⟨18, true, (96223/200000)⟩⟩, ⟨.polynomial 54, [18, 48, 80], ⟨123, true, (196727/500000)⟩⟩, ⟨.polynomial 55, [89, 87, 16], ⟨245, true, (392189/1000000)⟩⟩, ⟨.polynomial 57, [25, 77, 76], ⟨568, true, (37019/100000)⟩⟩, ⟨.polynomial 6, [102, 96, 101, 33, 76], ⟨28, true, (5783/50000)⟩⟩, ⟨.polynomial 7, [11, 94, 44, 98, 8], ⟨36, true, (194321/1000000)⟩⟩, ⟨.polynomial 8, [99, 14, 98, 95, 9], ⟨68, true, (172453/1000000)⟩⟩]
def state26 : List Endpoint := [⟨68, true, (172453/1000000)⟩, ⟨36, true, (194321/1000000)⟩, ⟨28, true, (5783/50000)⟩, ⟨568, true, (37019/100000)⟩, ⟨245, true, (392189/1000000)⟩, ⟨123, true, (196727/500000)⟩, ⟨18, true, (96223/200000)⟩, ⟨17, true, (93277/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨68, true, (172453/1000000)⟩, ⟨36, true, (194321/1000000)⟩, ⟨28, true, (5783/50000)⟩, ⟨568, true, (37019/100000)⟩, ⟨245, true, (392189/1000000)⟩, ⟨123, true, (196727/500000)⟩, ⟨18, true, (96223/200000)⟩, ⟨17, true, (93277/250000)⟩, ⟨57, false, (611459/1000000)⟩, ⟨57, true, (105931/250000)⟩, ⟨13, true, (43529/100000)⟩, ⟨258, true, (715901/1000000)⟩, ⟨34, true, (361319/500000)⟩, ⟨237, true, (42709/250000)⟩, ⟨27, true, (135947/1000000)⟩, ⟨568, false, (529423/1000000)⟩, ⟨16, true, (74629/500000)⟩, ⟨368, true, (409/3125)⟩, ⟨268, true, (216907/1000000)⟩, ⟨236, true, (166207/1000000)⟩, ⟨468, false, (97727/200000)⟩, ⟨346, false, (531783/1000000)⟩, ⟨567, true, (18419/100000)⟩, ⟨478, true, (56961/500000)⟩, ⟨37, false, (82531/200000)⟩, ⟨156, true, (8417/50000)⟩, ⟨135, false, (81347/125000)⟩, ⟨38, true, (115723/1000000)⟩, ⟨346, true, (180657/500000)⟩, ⟨345, true, (43653/125000)⟩, ⟨47, true, (165763/500000)⟩, ⟨37, true, (126607/500000)⟩, ⟨134, true, (541677/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 18, 19, 20, 23, 24, 25, 26, 29, 31, 32, 33, 34, 36, 38, 39, 45, 46, 53, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 67, [10, 53, 31, 54, 43], ⟨137, true, (172553/1000000)⟩⟩, ⟨.polynomial 11, [6, 53, 61, 55, 38], ⟨138, true, (3122/15625)⟩⟩, ⟨.polynomial 64, [31, 53, 30, 56, 35], ⟨356, true, (217369/1000000)⟩⟩, ⟨.polynomial 14, [71, 6, 66, 60, 38], ⟨56, true, (147761/1000000)⟩⟩, ⟨.polynomial 68, [14, 51, 66, 58, 43], ⟨139, true, (61487/500000)⟩⟩, ⟨.polynomial 69, [37, 52, 0, 54, 31], ⟨149, true, (100747/1000000)⟩⟩, ⟨.polynomial 16, [36, 59, 15, 62, 30], ⟨457, true, (17021/100000)⟩⟩, ⟨.polynomial 20, [18, 52, 25, 53, 22], ⟨278, true, (163859/1000000)⟩⟩]
def state27 : List Endpoint := [⟨278, true, (163859/1000000)⟩, ⟨457, true, (17021/100000)⟩, ⟨149, true, (100747/1000000)⟩, ⟨139, true, (61487/500000)⟩, ⟨56, true, (147761/1000000)⟩, ⟨356, true, (217369/1000000)⟩, ⟨138, true, (3122/15625)⟩, ⟨137, true, (172553/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 59, [66, 69, 33, 22, 65, 15, 16], ⟨126, true, (137201/1000000)⟩⟩, ⟨.polynomial 22, [38, 15, 58, 36, 63, 73, 47], ⟨134, true, (554341/1000000)⟩⟩, ⟨.polynomial 27, [0, 67, 61, 14, 38, 68, 47], ⟨146, true, (126323/500000)⟩⟩, ⟨.polynomial 28, [62, 22, 28, 69, 9, 68, 48], ⟨168, true, (162267/1000000)⟩⟩, ⟨.polynomial 62, [73, 67, 57, 24, 12, 68, 33], ⟨78, true, (108/625)⟩⟩, ⟨.polynomial 29, [78, 12, 74, 3, 43, 64, 55], ⟨467, true, (149143/1000000)⟩⟩, ⟨.polynomial 32, [82, 59, 25, 75, 16, 36, 52], ⟨267, true, (117313/1000000)⟩⟩, ⟨.polynomial 33, [27, 60, 70, 76, 42, 1, 55], ⟨367, true, (61829/500000)⟩⟩]
def state28 : List Endpoint := [⟨367, true, (61829/500000)⟩, ⟨267, true, (117313/1000000)⟩, ⟨467, true, (149143/1000000)⟩, ⟨78, true, (108/625)⟩, ⟨168, true, (162267/1000000)⟩, ⟨146, true, (126323/500000)⟩, ⟨134, true, (554341/1000000)⟩, ⟨126, true, (137201/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 63, [28, 61, 72, 16, 46, 33, 36], ⟨37, true, (259157/1000000)⟩⟩, ⟨.polynomial 34, [82, 78, 3], ⟨47, true, (335143/1000000)⟩⟩, ⟨.polynomial 35, [58, 5, 41], ⟨47, false, (466267/1000000)⟩⟩, ⟨.polynomial 36, [15, 80, 41], ⟨57, true, (424951/1000000)⟩⟩, ⟨.polynomial 37, [58, 7, 66], ⟨57, false, (122139/200000)⟩⟩, ⟨.polynomial 39, [37, 21, 9], ⟨18, true, (241989/500000)⟩⟩, ⟨.polynomial 40, [41, 79, 19], ⟨235, true, (14893/31250)⟩⟩, ⟨.polynomial 43, [79, 76, 16], ⟨345, true, (35621/100000)⟩⟩]
def state29 : List Endpoint := [⟨345, true, (35621/100000)⟩, ⟨235, true, (14893/31250)⟩, ⟨18, true, (241989/500000)⟩, ⟨57, false, (122139/200000)⟩, ⟨57, true, (424951/1000000)⟩, ⟨47, false, (466267/1000000)⟩, ⟨47, true, (335143/1000000)⟩, ⟨37, true, (259157/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 44, [80, 8, 10], ⟨346, true, (365801/1000000)⟩⟩, ⟨.polynomial 45, [11, 48, 70], ⟨468, true, (71213/200000)⟩⟩, ⟨.polynomial 65, [38, 66], ⟨38, true, (58009/500000)⟩⟩, ⟨.polynomial 47, [34, 6], ⟨15, true, (1203/8000)⟩⟩, ⟨.polynomial 66, [4], ⟨135, false, (64379/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [73, 4, 94, 30, 1, 83, 78], ⟨156, true, (170117/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,3, true⟩, [74, 86, 12, 13, 74], ⟨37, false, (204519/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [75, 87, 13, 14, 95, 86], ⟨478, true, (28581/250000)⟩⟩]
def state30 : List Endpoint := [⟨478, true, (28581/250000)⟩, ⟨37, false, (204519/500000)⟩, ⟨156, true, (170117/1000000)⟩, ⟨135, false, (64379/100000)⟩, ⟨15, true, (1203/8000)⟩, ⟨38, true, (58009/500000)⟩, ⟨468, true, (71213/200000)⟩, ⟨346, true, (365801/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [76, 88, 14, 15, 4, 86, 81], ⟨157, true, (63039/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [75, 84, 49, 34, 13, 86, 0], ⟨567, true, (46659/250000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,3, false⟩, [15, 20, 95, 99, 46, 17], ⟨36, true, (7833/40000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,8, false⟩, [16, 21, 96, 100, 99, 22], ⟨68, true, (21611/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [76, 10, 0, 101, 80, 91], ⟨346, false, (530077/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [77, 11, 1, 102, 77], ⟨468, false, (487101/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [17, 4, 99, 34, 108, 15, 51], ⟨236, true, (34049/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,8, false⟩, [18, 5, 100, 35, 41, 50, 31], ⟨268, true, (21873/100000)⟩⟩]
def state31 : List Endpoint := [⟨268, true, (21873/100000)⟩, ⟨236, true, (34049/200000)⟩, ⟨468, false, (487101/1000000)⟩, ⟨346, false, (530077/1000000)⟩, ⟨68, true, (21611/125000)⟩, ⟨36, true, (7833/40000)⟩, ⟨567, true, (46659/250000)⟩, ⟨157, true, (63039/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨268, true, (21873/100000)⟩, ⟨236, true, (34049/200000)⟩, ⟨468, false, (487101/1000000)⟩, ⟨346, false, (530077/1000000)⟩, ⟨68, true, (21611/125000)⟩, ⟨36, true, (7833/40000)⟩, ⟨567, true, (46659/250000)⟩, ⟨478, true, (28581/250000)⟩, ⟨37, false, (204519/500000)⟩, ⟨156, true, (170117/1000000)⟩, ⟨135, false, (64379/100000)⟩, ⟨15, true, (1203/8000)⟩, ⟨38, true, (58009/500000)⟩, ⟨346, true, (365801/1000000)⟩, ⟨345, true, (35621/100000)⟩, ⟨235, true, (14893/31250)⟩, ⟨18, true, (241989/500000)⟩, ⟨57, true, (424951/1000000)⟩, ⟨47, true, (335143/1000000)⟩, ⟨37, true, (259157/1000000)⟩, ⟨367, true, (61829/500000)⟩, ⟨267, true, (117313/1000000)⟩, ⟨467, true, (149143/1000000)⟩, ⟨78, true, (108/625)⟩, ⟨168, true, (162267/1000000)⟩, ⟨146, true, (126323/500000)⟩, ⟨134, true, (554341/1000000)⟩, ⟨126, true, (137201/1000000)⟩, ⟨457, true, (17021/100000)⟩, ⟨149, true, (100747/1000000)⟩, ⟨56, true, (147761/1000000)⟩, ⟨568, true, (37019/100000)⟩, ⟨245, true, (392189/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 36, 43, 44, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,5, false⟩, [38, 45, 23, 17, 67, 35], ⟨257, false, (70969/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [37, 51, 28, 2, 33, 15, 49], ⟨456, true, (209741/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,5), 6, 3,8, false⟩, [1, 8, 23, 58, 61, 53, 51], ⟨368, true, (16429/125000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [38, 34, 3, 59, 69, 14, 19], ⟨16, true, (151273/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 5,8, false⟩, [39, 35, 4, 60, 39], ⟨568, false, (1319/2500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [39, 33, 57, 60, 55, 30, 14], ⟨167, true, (132139/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [9, 28, 26, 61, 75, 74, 71], ⟨27, true, (13639/100000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,8, false⟩, [9, 51, 14, 29, 70, 11], ⟨78, true, (173079/1000000)⟩⟩]
def state32 : List Endpoint := [⟨78, true, (173079/1000000)⟩, ⟨27, true, (13639/100000)⟩, ⟨167, true, (132139/1000000)⟩, ⟨568, false, (1319/2500)⟩, ⟨16, true, (151273/1000000)⟩, ⟨368, true, (16429/125000)⟩, ⟨456, true, (209741/1000000)⟩, ⟨257, false, (70969/125000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [3, 52, 53, 14, 23, 9, 67], ⟨237, true, (43557/250000)⟩⟩, ⟨.polynomial 48, [69, 29], ⟨34, true, (180877/250000)⟩⟩, ⟨.polynomial 49, [31, 54], ⟨258, true, (717163/1000000)⟩⟩, ⟨.polynomial 50, [16, 7, 61], ⟨13, true, (220049/500000)⟩⟩, ⟨.polynomial 2, [51, 4, 19], ⟨47, false, (232793/500000)⟩⟩, ⟨.polynomial 51, [43, 73, 19], ⟨57, true, (427397/1000000)⟩⟩, ⟨.polynomial 3, [52, 6, 59], ⟨57, false, (38151/62500)⟩⟩, ⟨.polynomial 52, [11, 75, 9], ⟨17, true, (94103/250000)⟩⟩]
def state33 : List Endpoint := [⟨17, true, (94103/250000)⟩, ⟨57, false, (38151/62500)⟩, ⟨57, true, (427397/1000000)⟩, ⟨47, false, (232793/500000)⟩, ⟨13, true, (220049/500000)⟩, ⟨258, true, (717163/1000000)⟩, ⟨34, true, (180877/250000)⟩, ⟨237, true, (43557/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 53, [12, 20, 40], ⟨18, true, (121607/250000)⟩⟩, ⟨.polynomial 54, [18, 44, 67], ⟨123, true, (200223/500000)⟩⟩, ⟨.polynomial 55, [76, 74, 16], ⟨245, true, (395741/1000000)⟩⟩, ⟨.polynomial 57, [25, 64, 63], ⟨568, true, (93159/250000)⟩⟩, ⟨.polynomial 6, [89, 83, 88, 32, 63], ⟨28, true, (57879/500000)⟩⟩, ⟨.polynomial 7, [11, 81, 40, 85, 8], ⟨36, true, (39257/200000)⟩⟩, ⟨.polynomial 8, [86, 14, 85, 82, 9], ⟨68, true, (173197/1000000)⟩⟩, ⟨.polynomial 67, [11, 75, 42, 76, 65], ⟨137, true, (176029/1000000)⟩⟩]
def state34 : List Endpoint := [⟨137, true, (176029/1000000)⟩, ⟨68, true, (173197/1000000)⟩, ⟨36, true, (39257/200000)⟩, ⟨28, true, (57879/500000)⟩, ⟨568, true, (93159/250000)⟩, ⟨245, true, (395741/1000000)⟩, ⟨123, true, (200223/500000)⟩, ⟨18, true, (121607/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 11, [6, 75, 83, 77, 61], ⟨138, true, (202399/1000000)⟩⟩, ⟨.polynomial 64, [39, 75, 38, 78, 58], ⟨356, true, (220349/1000000)⟩⟩, ⟨.polynomial 14, [93, 6, 88, 82, 61], ⟨56, true, (148229/1000000)⟩⟩, ⟨.polynomial 70, [15, 56, 88, 53, 67], ⟨139, true, (31837/250000)⟩⟩, ⟨.polynomial 69, [54, 74, 0, 76, 38], ⟨149, true, (104509/1000000)⟩⟩, ⟨.polynomial 16, [47, 81, 15, 84, 37], ⟨457, true, (173373/1000000)⟩⟩, ⟨.polynomial 71, [48, 79, 22, 85, 38], ⟨478, true, (2311/20000)⟩⟩, ⟨.polynomial 20, [20, 75, 31, 76, 26], ⟨278, true, (164969/1000000)⟩⟩]
def state35 : List Endpoint := [⟨278, true, (164969/1000000)⟩, ⟨478, true, (2311/20000)⟩, ⟨457, true, (173373/1000000)⟩, ⟨149, true, (104509/1000000)⟩, ⟨139, true, (31837/250000)⟩, ⟨56, true, (148229/1000000)⟩, ⟨356, true, (220349/1000000)⟩, ⟨138, true, (202399/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨278, true, (164969/1000000)⟩, ⟨478, true, (2311/20000)⟩, ⟨457, true, (173373/1000000)⟩, ⟨149, true, (104509/1000000)⟩, ⟨56, true, (148229/1000000)⟩, ⟨356, true, (220349/1000000)⟩, ⟨138, true, (202399/1000000)⟩, ⟨137, true, (176029/1000000)⟩, ⟨68, true, (173197/1000000)⟩, ⟨36, true, (39257/200000)⟩, ⟨28, true, (57879/500000)⟩, ⟨568, true, (93159/250000)⟩, ⟨245, true, (395741/1000000)⟩, ⟨18, true, (121607/250000)⟩, ⟨17, true, (94103/250000)⟩, ⟨57, false, (38151/62500)⟩, ⟨258, true, (717163/1000000)⟩, ⟨34, true, (180877/250000)⟩, ⟨237, true, (43557/250000)⟩, ⟨27, true, (13639/100000)⟩, ⟨16, true, (151273/1000000)⟩, ⟨368, true, (16429/125000)⟩, ⟨236, true, (34049/200000)⟩, ⟨468, false, (487101/1000000)⟩, ⟨346, false, (530077/1000000)⟩, ⟨567, true, (46659/250000)⟩, ⟨156, true, (170117/1000000)⟩, ⟨38, true, (58009/500000)⟩, ⟨346, true, (365801/1000000)⟩, ⟨345, true, (35621/100000)⟩, ⟨47, true, (335143/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 21, 22, 23, 25, 28, 29, 33, 34, 35, 38, 41, 44, 45, 46, 50, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 59, [55, 58, 26, 19, 54, 14, 15], ⟨126, true, (69229/500000)⟩⟩, ⟨.polynomial 22, [30, 14, 47, 28, 52, 61, 37], ⟨134, true, (560377/1000000)⟩⟩, ⟨.polynomial 27, [0, 56, 50, 14, 30, 57, 37], ⟨146, true, (63879/250000)⟩⟩, ⟨.polynomial 28, [51, 19, 24, 58, 9, 57, 38], ⟨168, true, (3259/20000)⟩⟩, ⟨.polynomial 62, [62, 56, 46, 21, 12, 57, 28], ⟨78, true, (173639/1000000)⟩⟩, ⟨.polynomial 29, [66, 12, 63, 3, 35, 53, 44], ⟨467, true, (150993/1000000)⟩⟩, ⟨.polynomial 32, [70, 48, 22, 64, 16, 31, 42], ⟨267, true, (117791/1000000)⟩⟩, ⟨.polynomial 33, [24, 49, 59, 65, 34, 1, 44], ⟨367, true, (124109/1000000)⟩⟩]
def state36 : List Endpoint := [⟨367, true, (124109/1000000)⟩, ⟨267, true, (117791/1000000)⟩, ⟨467, true, (150993/1000000)⟩, ⟨78, true, (173639/1000000)⟩, ⟨168, true, (3259/20000)⟩, ⟨146, true, (63879/250000)⟩, ⟨134, true, (560377/1000000)⟩, ⟨126, true, (69229/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 63, [25, 50, 61, 16, 38, 29, 31], ⟨37, true, (261633/1000000)⟩⟩, ⟨.polynomial 34, [70, 67, 3], ⟨47, true, (336993/1000000)⟩⟩, ⟨.polynomial 35, [47, 5, 11], ⟨47, false, (2319/5000)⟩⟩, ⟨.polynomial 36, [15, 69, 36], ⟨57, true, (85573/200000)⟩⟩, ⟨.polynomial 37, [48, 7, 55], ⟨57, false, (9529/15625)⟩⟩, ⟨.polynomial 37, [1, 8, 56], ⟨58, true, (86813/125000)⟩⟩, ⟨.polynomial 39, [34, 22, 10], ⟨18, true, (24371/50000)⟩⟩, ⟨.polynomial 40, [37, 69, 20], ⟨235, true, (241797/500000)⟩⟩]
def state37 : List Endpoint := [⟨235, true, (241797/500000)⟩, ⟨18, true, (24371/50000)⟩, ⟨58, true, (86813/125000)⟩, ⟨57, false, (9529/15625)⟩, ⟨57, true, (85573/200000)⟩, ⟨47, false, (2319/5000)⟩, ⟨47, true, (336993/1000000)⟩, ⟨37, true, (261633/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 43, [69, 66, 18], ⟨345, true, (359373/1000000)⟩⟩, ⟨.polynomial 44, [70, 9, 11], ⟨346, true, (184051/500000)⟩⟩, ⟨.polynomial 45, [12, 19, 60], ⟨468, true, (359543/1000000)⟩⟩, ⟨.polynomial 65, [36, 56], ⟨38, true, (58079/500000)⟩⟩, ⟨.polynomial 47, [34, 7], ⟨15, true, (30403/200000)⟩⟩, ⟨.polynomial 66, [4], ⟨135, false, (640627/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [63, 4, 83, 31, 1, 73, 68], ⟨156, true, (5341/31250)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,3, true⟩, [64, 76, 13, 14, 64], ⟨37, false, (101797/250000)⟩⟩]
def state38 : List Endpoint := [⟨37, false, (101797/250000)⟩, ⟨156, true, (5341/31250)⟩, ⟨135, false, (640627/1000000)⟩, ⟨15, true, (30403/200000)⟩, ⟨38, true, (58079/500000)⟩, ⟨468, true, (359543/1000000)⟩, ⟨346, true, (184051/500000)⟩, ⟨345, true, (359373/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [65, 77, 14, 15, 3, 75, 70], ⟨157, true, (31629/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [64, 73, 45, 34, 13, 75, 0], ⟨567, true, (9389/50000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,3, false⟩, [15, 20, 84, 87, 43, 17], ⟨36, true, (197537/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,8, false⟩, [16, 21, 85, 88, 87, 22], ⟨68, true, (21747/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [65, 9, 0, 89, 69, 80], ⟨346, false, (132217/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [66, 10, 1, 90, 66], ⟨468, false, (486013/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [17, 4, 88, 34, 96, 14, 48], ⟨236, true, (86153/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,8, false⟩, [18, 5, 89, 35, 41, 47, 31], ⟨268, true, (21943/100000)⟩⟩]
def state39 : List Endpoint := [⟨268, true, (21943/100000)⟩, ⟨236, true, (86153/500000)⟩, ⟨468, false, (486013/1000000)⟩, ⟨346, false, (132217/250000)⟩, ⟨68, true, (21747/125000)⟩, ⟨36, true, (197537/1000000)⟩, ⟨567, true, (9389/50000)⟩, ⟨157, true, (31629/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,5, false⟩, [68, 75, 27, 20, 96, 65], ⟨257, false, (566949/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [67, 81, 32, 2, 45, 16, 79], ⟨456, true, (211349/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,5), 6, 3,8, false⟩, [1, 8, 27, 88, 91, 83, 81], ⟨368, true, (131643/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,5, true⟩, [68, 46, 3, 89, 99, 21], ⟨56, true, (29657/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [69, 47, 4, 90, 99, 15, 21], ⟨16, true, (152131/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 5,8, false⟩, [70, 48, 5, 91, 70], ⟨568, false, (5269/10000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [70, 40, 88, 91, 86, 35, 15], ⟨167, true, (16593/125000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [10, 33, 31, 92, 105, 104, 101], ⟨27, true, (17081/125000)⟩⟩]
def state40 : List Endpoint := [⟨27, true, (17081/125000)⟩, ⟨167, true, (16593/125000)⟩, ⟨568, false, (5269/10000)⟩, ⟨16, true, (152131/1000000)⟩, ⟨56, true, (29657/200000)⟩, ⟨368, true, (131643/1000000)⟩, ⟨456, true, (211349/1000000)⟩, ⟨257, false, (566949/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨27, true, (17081/125000)⟩, ⟨167, true, (16593/125000)⟩, ⟨568, false, (5269/10000)⟩, ⟨16, true, (152131/1000000)⟩, ⟨56, true, (29657/200000)⟩, ⟨368, true, (131643/1000000)⟩, ⟨456, true, (211349/1000000)⟩, ⟨236, true, (86153/500000)⟩, ⟨468, false, (486013/1000000)⟩, ⟨68, true, (21747/125000)⟩, ⟨36, true, (197537/1000000)⟩, ⟨567, true, (9389/50000)⟩, ⟨37, false, (101797/250000)⟩, ⟨156, true, (5341/31250)⟩, ⟨135, false, (640627/1000000)⟩, ⟨38, true, (58079/500000)⟩, ⟨346, true, (184051/500000)⟩, ⟨345, true, (359373/1000000)⟩, ⟨235, true, (241797/500000)⟩, ⟨47, true, (336993/1000000)⟩, ⟨37, true, (261633/1000000)⟩, ⟨367, true, (124109/1000000)⟩, ⟨267, true, (117791/1000000)⟩, ⟨467, true, (150993/1000000)⟩, ⟨168, true, (3259/20000)⟩, ⟨134, true, (560377/1000000)⟩, ⟨126, true, (69229/500000)⟩, ⟨478, true, (2311/20000)⟩, ⟨149, true, (104509/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 9, 10, 12, 13, 14, 16, 17, 18, 20, 22, 23, 24, 30, 31, 32, 33, 34, 36, 38, 39, 41, 43, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 0,8, false⟩, [8, 40, 27, 23, 58, 9], ⟨78, true, (174161/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [3, 41, 42, 12, 19, 8, 56], ⟨237, true, (175939/1000000)⟩⟩, ⟨.polynomial 48, [58, 23], ⟨34, true, (723959/1000000)⟩⟩, ⟨.polynomial 49, [25, 43], ⟨258, true, (717641/1000000)⟩⟩, ⟨.polynomial 50, [14, 7, 50], ⟨13, true, (110667/250000)⟩⟩, ⟨.polynomial 2, [40, 4, 32], ⟨47, false, (231639/500000)⟩⟩, ⟨.polynomial 51, [10, 62, 17], ⟨57, true, (85813/200000)⟩⟩, ⟨.polynomial 3, [0, 6, 48], ⟨58, true, (348113/500000)⟩⟩]
def state41 : List Endpoint := [⟨58, true, (348113/500000)⟩, ⟨57, true, (85813/200000)⟩, ⟨47, false, (231639/500000)⟩, ⟨13, true, (110667/250000)⟩, ⟨258, true, (717641/1000000)⟩, ⟨34, true, (723959/1000000)⟩, ⟨237, true, (175939/1000000)⟩, ⟨78, true, (174161/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 3, [42, 7, 49], ⟨57, false, (304667/500000)⟩⟩, ⟨.polynomial 52, [12, 65, 10], ⟨17, true, (3023/8000)⟩⟩, ⟨.polynomial 53, [13, 19, 34], ⟨18, true, (489057/1000000)⟩⟩, ⟨.polynomial 54, [18, 37, 57], ⟨123, true, (100941/250000)⟩⟩, ⟨.polynomial 55, [66, 64, 18], ⟨245, true, (397349/1000000)⟩⟩, ⟨.polynomial 57, [24, 54, 53], ⟨568, true, (18689/50000)⟩⟩, ⟨.polynomial 6, [78, 72, 77, 29, 53], ⟨28, true, (23161/200000)⟩⟩, ⟨.polynomial 7, [12, 71, 35, 74, 9], ⟨36, true, (197851/1000000)⟩⟩]
def state42 : List Endpoint := [⟨36, true, (197851/1000000)⟩, ⟨28, true, (23161/200000)⟩, ⟨568, true, (18689/50000)⟩, ⟨245, true, (397349/1000000)⟩, ⟨123, true, (100941/250000)⟩, ⟨18, true, (489057/1000000)⟩, ⟨17, true, (3023/8000)⟩, ⟨57, false, (304667/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 8, [75, 15, 74, 72, 10], ⟨68, true, (174277/1000000)⟩⟩, ⟨.polynomial 67, [12, 65, 37, 66, 55], ⟨137, true, (177537/1000000)⟩⟩, ⟨.polynomial 11, [6, 65, 73, 67, 51], ⟨138, true, (50907/250000)⟩⟩, ⟨.polynomial 64, [36, 65, 35, 68, 48], ⟨356, true, (221833/1000000)⟩⟩, ⟨.polynomial 14, [82, 6, 12, 72, 51], ⟨56, true, (29739/200000)⟩⟩, ⟨.polynomial 70, [16, 49, 78, 46, 57], ⟨139, true, (130649/1000000)⟩⟩, ⟨.polynomial 69, [47, 64, 0, 66, 36], ⟨149, true, (106537/1000000)⟩⟩, ⟨.polynomial 16, [42, 71, 16, 74, 35], ⟨457, true, (43741/250000)⟩⟩]
def state43 : List Endpoint := [⟨457, true, (43741/250000)⟩, ⟨149, true, (106537/1000000)⟩, ⟨139, true, (130649/1000000)⟩, ⟨56, true, (29739/200000)⟩, ⟨356, true, (221833/1000000)⟩, ⟨138, true, (50907/250000)⟩, ⟨137, true, (177537/1000000)⟩, ⟨68, true, (174277/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 71, [43, 69, 23, 75, 36], ⟨478, true, (23349/200000)⟩⟩, ⟨.polynomial 19, [83, 65, 8, 0, 33], ⟨78, true, (174661/1000000)⟩⟩, ⟨.polynomial 59, [79, 82, 39, 26, 78, 16, 17], ⟨126, true, (69589/500000)⟩⟩, ⟨.polynomial 21, [79, 1, 13, 27, 23, 83, 18], ⟨268, true, (220011/1000000)⟩⟩, ⟨.polynomial 22, [45, 17, 72, 43, 77, 86, 62], ⟨134, true, (56323/100000)⟩⟩, ⟨.polynomial 27, [0, 81, 75, 16, 45, 82, 62], ⟨146, true, (256931/1000000)⟩⟩, ⟨.polynomial 28, [76, 26, 35, 83, 11, 82, 63], ⟨168, true, (163241/1000000)⟩⟩, ⟨.polynomial 29, [90, 13, 87, 2, 50, 77, 68], ⟨467, true, (37967/250000)⟩⟩]
def state44 : List Endpoint := [⟨467, true, (37967/250000)⟩, ⟨168, true, (163241/1000000)⟩, ⟨146, true, (256931/1000000)⟩, ⟨134, true, (56323/100000)⟩, ⟨268, true, (220011/1000000)⟩, ⟨126, true, (69589/500000)⟩, ⟨78, true, (174661/1000000)⟩, ⟨478, true, (23349/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨467, true, (37967/250000)⟩, ⟨168, true, (163241/1000000)⟩, ⟨146, true, (256931/1000000)⟩, ⟨134, true, (56323/100000)⟩, ⟨268, true, (220011/1000000)⟩, ⟨126, true, (69589/500000)⟩, ⟨78, true, (174661/1000000)⟩, ⟨478, true, (23349/200000)⟩, ⟨457, true, (43741/250000)⟩, ⟨149, true, (106537/1000000)⟩, ⟨56, true, (29739/200000)⟩, ⟨356, true, (221833/1000000)⟩, ⟨68, true, (174277/1000000)⟩, ⟨36, true, (197851/1000000)⟩, ⟨28, true, (23161/200000)⟩, ⟨568, true, (18689/50000)⟩, ⟨245, true, (397349/1000000)⟩, ⟨17, true, (3023/8000)⟩, ⟨258, true, (717641/1000000)⟩, ⟨34, true, (723959/1000000)⟩, ⟨237, true, (175939/1000000)⟩, ⟨16, true, (152131/1000000)⟩, ⟨368, true, (131643/1000000)⟩, ⟨236, true, (86153/500000)⟩, ⟨468, false, (486013/1000000)⟩, ⟨567, true, (9389/50000)⟩, ⟨38, true, (58079/500000)⟩, ⟨47, true, (336993/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 15, 16, 17, 18, 19, 22, 28, 29, 30, 35, 37, 39, 40, 43, 47, 51, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 32, [61, 39, 18, 55, 14, 25, 33], ⟨267, true, (59001/500000)⟩⟩, ⟨.polynomial 33, [20, 40, 50, 56, 27, 1, 35], ⟨367, true, (15541/125000)⟩⟩, ⟨.polynomial 63, [21, 41, 52, 14, 29, 24, 26], ⟨37, true, (263159/1000000)⟩⟩, ⟨.polynomial 34, [61, 58, 3], ⟨47, true, (84467/250000)⟩⟩, ⟨.polynomial 35, [38, 10, 11], ⟨47, false, (461583/1000000)⟩⟩, ⟨.polynomial 36, [15, 60, 30], ⟨57, true, (17179/40000)⟩⟩, ⟨.polynomial 37, [39, 12, 46], ⟨57, false, (304417/500000)⟩⟩, ⟨.polynomial 37, [1, 13, 47], ⟨58, true, (43571/62500)⟩⟩]
def state45 : List Endpoint := [⟨58, true, (43571/62500)⟩, ⟨57, false, (304417/500000)⟩, ⟨57, true, (17179/40000)⟩, ⟨47, false, (461583/1000000)⟩, ⟨47, true, (84467/250000)⟩, ⟨37, true, (263159/1000000)⟩, ⟨367, true, (15541/125000)⟩, ⟨267, true, (59001/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 39, [29, 20, 9], ⟨18, true, (489649/1000000)⟩⟩, ⟨.polynomial 40, [32, 60, 20], ⟨235, true, (487139/1000000)⟩⟩, ⟨.polynomial 72, [61, 40, 14], ⟨568, false, (526319/1000000)⟩⟩, ⟨.polynomial 43, [61, 58, 19], ⟨345, true, (90241/250000)⟩⟩, ⟨.polynomial 44, [62, 10, 12], ⟨346, true, (92299/250000)⟩⟩, ⟨.polynomial 45, [13, 20, 52], ⟨468, true, (361613/1000000)⟩⟩, ⟨.polynomial 65, [33, 48], ⟨38, true, (11623/100000)⟩⟩, ⟨.polynomial 47, [32, 8], ⟨15, true, (19123/125000)⟩⟩]
def state46 : List Endpoint := [⟨15, true, (19123/125000)⟩, ⟨38, true, (11623/100000)⟩, ⟨468, true, (361613/1000000)⟩, ⟨346, true, (92299/250000)⟩, ⟨345, true, (90241/250000)⟩, ⟨568, false, (526319/1000000)⟩, ⟨235, true, (487139/1000000)⟩, ⟨18, true, (489649/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 66, [4], ⟨135, false, (159759/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [55, 4, 75, 30, 1, 65, 60], ⟨156, true, (171377/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,3, true⟩, [56, 68, 14, 15, 56], ⟨37, false, (406313/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [57, 69, 15, 16, 3, 67, 62], ⟨157, true, (63367/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [56, 65, 41, 33, 14, 67, 0], ⟨567, true, (94259/500000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,3, false⟩, [16, 21, 76, 79, 40, 18], ⟨36, true, (39777/200000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,8, false⟩, [17, 22, 77, 80, 79, 28], ⟨68, true, (87509/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [57, 9, 0, 81, 61, 72], ⟨346, false, (527709/1000000)⟩⟩]
def state47 : List Endpoint := [⟨346, false, (527709/1000000)⟩, ⟨68, true, (87509/500000)⟩, ⟨36, true, (39777/200000)⟩, ⟨567, true, (94259/500000)⟩, ⟨157, true, (63367/250000)⟩, ⟨37, false, (406313/1000000)⟩, ⟨156, true, (171377/1000000)⟩, ⟨135, false, (159759/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [58, 10, 1, 82, 58], ⟨468, false, (484971/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [18, 4, 80, 35, 88, 15, 45], ⟨236, true, (173461/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,5, false⟩, [59, 66, 32, 20, 87, 56], ⟨257, false, (56597/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [58, 72, 32, 1, 43, 15, 70], ⟨456, true, (26521/125000)⟩⟩, ⟨.barycentric ⟨(2,7,5), 6, 3,8, false⟩, [1, 7, 27, 79, 82, 74, 72], ⟨368, true, (6589/50000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,5, true⟩, [59, 44, 33, 80, 90, 21], ⟨56, true, (37199/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [60, 45, 34, 81, 90, 14, 21], ⟨16, true, (152673/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [60, 39, 78, 81, 76, 33, 13], ⟨167, true, (26611/200000)⟩⟩]
def state48 : List Endpoint := [⟨167, true, (26611/200000)⟩, ⟨16, true, (152673/1000000)⟩, ⟨56, true, (37199/250000)⟩, ⟨368, true, (6589/50000)⟩, ⟨456, true, (26521/125000)⟩, ⟨257, false, (56597/100000)⟩, ⟨236, true, (173461/1000000)⟩, ⟨468, false, (484971/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [8, 32, 30, 82, 95, 94, 91], ⟨27, true, (136821/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,8, false⟩, [8, 72, 40, 33, 90, 10], ⟨78, true, (35043/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [23, 73, 74, 13, 24, 8, 88], ⟨237, true, (176861/1000000)⟩⟩, ⟨.polynomial 48, [90, 33], ⟨34, true, (362089/500000)⟩⟩, ⟨.polynomial 49, [35, 75], ⟨258, true, (179463/250000)⟩⟩, ⟨.polynomial 50, [15, 6, 82], ⟨13, true, (222279/500000)⟩⟩, ⟨.polynomial 2, [72, 4, 45], ⟨47, false, (461029/1000000)⟩⟩, ⟨.polynomial 51, [9, 94, 18], ⟨57, true, (215157/500000)⟩⟩]
def state49 : List Endpoint := [⟨57, true, (215157/500000)⟩, ⟨47, false, (461029/1000000)⟩, ⟨13, true, (222279/500000)⟩, ⟨258, true, (179463/250000)⟩, ⟨34, true, (362089/500000)⟩, ⟨237, true, (176861/1000000)⟩, ⟨78, true, (35043/200000)⟩, ⟨27, true, (136821/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨57, true, (215157/500000)⟩, ⟨47, false, (461029/1000000)⟩, ⟨13, true, (222279/500000)⟩, ⟨258, true, (179463/250000)⟩, ⟨34, true, (362089/500000)⟩, ⟨237, true, (176861/1000000)⟩, ⟨78, true, (35043/200000)⟩, ⟨27, true, (136821/1000000)⟩, ⟨167, true, (26611/200000)⟩, ⟨16, true, (152673/1000000)⟩, ⟨368, true, (6589/50000)⟩, ⟨456, true, (26521/125000)⟩, ⟨236, true, (173461/1000000)⟩, ⟨468, false, (484971/1000000)⟩, ⟨68, true, (87509/500000)⟩, ⟨567, true, (94259/500000)⟩, ⟨37, false, (406313/1000000)⟩, ⟨156, true, (171377/1000000)⟩, ⟨135, false, (159759/250000)⟩, ⟨38, true, (11623/100000)⟩, ⟨346, true, (92299/250000)⟩, ⟨345, true, (90241/250000)⟩, ⟨47, true, (84467/250000)⟩, ⟨37, true, (263159/1000000)⟩, ⟨168, true, (163241/1000000)⟩, ⟨134, true, (56323/100000)⟩, ⟨126, true, (69589/500000)⟩, ⟨149, true, (106537/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 17, 19, 21, 22, 23, 25, 27, 28, 36, 37, 41, 43, 45, 49, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 3, [0, 6, 40], ⟨58, true, (698529/1000000)⟩⟩, ⟨.polynomial 3, [34, 7, 41], ⟨57, false, (15207/25000)⟩⟩, ⟨.polynomial 52, [11, 57, 10], ⟨17, true, (47341/125000)⟩⟩, ⟨.polynomial 53, [12, 17, 27], ⟨18, true, (122733/250000)⟩⟩, ⟨.polynomial 54, [16, 30, 49], ⟨123, true, (405639/1000000)⟩⟩, ⟨.polynomial 55, [58, 56, 16], ⟨245, true, (49771/125000)⟩⟩, ⟨.polynomial 57, [21, 46, 45], ⟨568, true, (187259/500000)⟩⟩, ⟨.polynomial 6, [70, 64, 69, 26, 45], ⟨28, true, (115829/1000000)⟩⟩]
def state50 : List Endpoint := [⟨28, true, (115829/1000000)⟩, ⟨568, true, (187259/500000)⟩, ⟨245, true, (49771/125000)⟩, ⟨123, true, (405639/1000000)⟩, ⟨18, true, (122733/250000)⟩, ⟨17, true, (47341/125000)⟩, ⟨57, false, (15207/25000)⟩, ⟨58, true, (698529/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 7, [12, 63, 31, 66, 9], ⟨36, true, (3112/15625)⟩⟩, ⟨.polynomial 8, [67, 15, 66, 64, 10], ⟨68, true, (8767/50000)⟩⟩, ⟨.polynomial 67, [12, 57, 33, 58, 47], ⟨137, true, (357/2000)⟩⟩, ⟨.polynomial 11, [6, 57, 65, 59, 43], ⟨138, true, (204323/1000000)⟩⟩, ⟨.polynomial 64, [33, 57, 32, 60, 40], ⟨356, true, (55637/250000)⟩⟩, ⟨.polynomial 14, [74, 6, 12, 64, 43], ⟨56, true, (149091/1000000)⟩⟩, ⟨.polynomial 70, [16, 41, 70, 39, 49], ⟨139, true, (132461/1000000)⟩⟩, ⟨.polynomial 69, [40, 56, 0, 58, 33], ⟨149, true, (6723/62500)⟩⟩]
def state51 : List Endpoint := [⟨149, true, (6723/62500)⟩, ⟨139, true, (132461/1000000)⟩, ⟨56, true, (149091/1000000)⟩, ⟨356, true, (55637/250000)⟩, ⟨138, true, (204323/1000000)⟩, ⟨137, true, (357/2000)⟩, ⟨68, true, (8767/50000)⟩, ⟨36, true, (3112/15625)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 16, [38, 63, 16, 66, 32], ⟨457, true, (175827/1000000)⟩⟩, ⟨.polynomial 71, [39, 61, 23, 67, 33], ⟨478, true, (58719/500000)⟩⟩, ⟨.polynomial 19, [75, 57, 8, 0, 31], ⟨78, true, (175543/1000000)⟩⟩, ⟨.polynomial 59, [71, 74, 36, 26, 70, 16, 17], ⟨126, true, (69851/500000)⟩⟩, ⟨.polynomial 21, [71, 1, 13, 27, 23, 75, 18], ⟨268, true, (220831/1000000)⟩⟩, ⟨.polynomial 22, [42, 17, 64, 40, 69, 78, 54], ⟨134, true, (5649/10000)⟩⟩, ⟨.polynomial 27, [0, 73, 67, 16, 42, 74, 54], ⟨146, true, (257649/1000000)⟩⟩, ⟨.polynomial 28, [68, 26, 33, 75, 11, 74, 55], ⟨168, true, (40851/250000)⟩⟩]
def state52 : List Endpoint := [⟨168, true, (40851/250000)⟩, ⟨146, true, (257649/1000000)⟩, ⟨134, true, (5649/10000)⟩, ⟨268, true, (220831/1000000)⟩, ⟨126, true, (69851/500000)⟩, ⟨78, true, (175543/1000000)⟩, ⟨478, true, (58719/500000)⟩, ⟨457, true, (175827/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 29, [82, 13, 79, 2, 46, 69, 60], ⟨467, true, (76181/500000)⟩⟩, ⟨.polynomial 32, [86, 64, 28, 80, 17, 40, 58], ⟨267, true, (118127/1000000)⟩⟩, ⟨.polynomial 33, [30, 65, 75, 81, 45, 1, 60], ⟨367, true, (62223/500000)⟩⟩, ⟨.polynomial 63, [31, 66, 77, 17, 49, 37, 40], ⟨37, true, (264303/1000000)⟩⟩, ⟨.polynomial 34, [86, 83, 3], ⟨47, true, (169181/500000)⟩⟩, ⟨.polynomial 35, [63, 10, 11], ⟨47, false, (57501/125000)⟩⟩, ⟨.polynomial 36, [16, 85, 45], ⟨57, true, (430609/1000000)⟩⟩, ⟨.polynomial 37, [64, 12, 71], ⟨57, false, (37997/62500)⟩⟩]
def state53 : List Endpoint := [⟨57, false, (37997/62500)⟩, ⟨57, true, (430609/1000000)⟩, ⟨47, false, (57501/125000)⟩, ⟨47, true, (169181/500000)⟩, ⟨37, true, (264303/1000000)⟩, ⟨367, true, (62223/500000)⟩, ⟨267, true, (118127/1000000)⟩, ⟨467, true, (76181/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨57, false, (37997/62500)⟩, ⟨57, true, (430609/1000000)⟩, ⟨47, false, (57501/125000)⟩, ⟨47, true, (169181/500000)⟩, ⟨37, true, (264303/1000000)⟩, ⟨367, true, (62223/500000)⟩, ⟨267, true, (118127/1000000)⟩, ⟨467, true, (76181/500000)⟩, ⟨168, true, (40851/250000)⟩, ⟨146, true, (257649/1000000)⟩, ⟨134, true, (5649/10000)⟩, ⟨268, true, (220831/1000000)⟩, ⟨126, true, (69851/500000)⟩, ⟨78, true, (175543/1000000)⟩, ⟨478, true, (58719/500000)⟩, ⟨457, true, (175827/1000000)⟩, ⟨149, true, (6723/62500)⟩, ⟨56, true, (149091/1000000)⟩, ⟨356, true, (55637/250000)⟩, ⟨68, true, (8767/50000)⟩, ⟨36, true, (3112/15625)⟩, ⟨568, true, (187259/500000)⟩, ⟨245, true, (49771/125000)⟩, ⟨17, true, (47341/125000)⟩, ⟨34, true, (362089/500000)⟩, ⟨237, true, (176861/1000000)⟩, ⟨16, true, (152673/1000000)⟩, ⟨236, true, (173461/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 22, 23, 25, 26, 29, 36, 37, 41, 44, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 37, [1, 13, 40], ⟨58, true, (43697/62500)⟩⟩, ⟨.polynomial 39, [27, 20, 9], ⟨18, true, (491417/1000000)⟩⟩, ⟨.polynomial 40, [29, 53, 20], ⟨235, true, (489009/1000000)⟩⟩, ⟨.polynomial 72, [54, 33, 14], ⟨568, false, (525499/1000000)⟩⟩, ⟨.polynomial 43, [54, 51, 19], ⟨345, true, (361827/1000000)⟩⟩, ⟨.polynomial 44, [55, 10, 12], ⟨346, true, (23113/62500)⟩⟩, ⟨.polynomial 45, [13, 20, 45], ⟨468, true, (907/2500)⟩⟩, ⟨.polynomial 65, [31, 41], ⟨38, true, (23253/200000)⟩⟩]
def state54 : List Endpoint := [⟨38, true, (23253/200000)⟩, ⟨468, true, (907/2500)⟩, ⟨346, true, (23113/62500)⟩, ⟨345, true, (361827/1000000)⟩, ⟨568, false, (525499/1000000)⟩, ⟨235, true, (489009/1000000)⟩, ⟨18, true, (491417/1000000)⟩, ⟨58, true, (43697/62500)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 47, [31, 8], ⟨15, true, (19207/125000)⟩⟩, ⟨.polynomial 66, [4], ⟨135, false, (638173/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [48, 4, 68, 30, 1, 58, 53], ⟨156, true, (34339/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,3, true⟩, [49, 61, 14, 15, 49], ⟨37, false, (405819/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [50, 62, 15, 16, 3, 60, 55], ⟨157, true, (7929/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [49, 58, 39, 33, 14, 60, 0], ⟨567, true, (47269/250000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,3, false⟩, [16, 21, 69, 72, 38, 18], ⟨36, true, (199841/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,8, false⟩, [17, 22, 70, 73, 72, 28], ⟨68, true, (35159/200000)⟩⟩]
def state55 : List Endpoint := [⟨68, true, (35159/200000)⟩, ⟨36, true, (199841/1000000)⟩, ⟨567, true, (47269/250000)⟩, ⟨157, true, (7929/31250)⟩, ⟨37, false, (405819/1000000)⟩, ⟨156, true, (34339/200000)⟩, ⟨135, false, (638173/1000000)⟩, ⟨15, true, (19207/125000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [50, 9, 0, 74, 54, 65], ⟨346, false, (105369/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [51, 10, 1, 75, 51], ⟨468, false, (242097/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [18, 4, 73, 35, 81, 15, 43], ⟨236, true, (2721/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,5, false⟩, [52, 59, 32, 20, 80, 49], ⟨257, false, (282563/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [51, 65, 32, 1, 42, 15, 63], ⟨456, true, (42531/200000)⟩⟩, ⟨.barycentric ⟨(2,7,5), 6, 3,8, false⟩, [1, 7, 27, 72, 75, 67, 65], ⟨368, true, (131879/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,5, true⟩, [52, 43, 33, 73, 83, 21], ⟨56, true, (3729/25000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [53, 44, 34, 74, 83, 14, 21], ⟨16, true, (9569/62500)⟩⟩]
def state56 : List Endpoint := [⟨16, true, (9569/62500)⟩, ⟨56, true, (3729/25000)⟩, ⟨368, true, (131879/1000000)⟩, ⟨456, true, (42531/200000)⟩, ⟨257, false, (282563/500000)⟩, ⟨236, true, (2721/15625)⟩, ⟨468, false, (242097/500000)⟩, ⟨346, false, (105369/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [53, 39, 71, 74, 69, 33, 13], ⟨167, true, (66613/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [8, 32, 30, 75, 88, 87, 84], ⟨27, true, (27387/200000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,8, false⟩, [8, 65, 40, 33, 83, 10], ⟨78, true, (35187/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [23, 66, 67, 13, 24, 8, 81], ⟨237, true, (177443/1000000)⟩⟩, ⟨.polynomial 48, [83, 33], ⟨34, true, (90537/125000)⟩⟩, ⟨.polynomial 49, [35, 68], ⟨258, true, (717977/1000000)⟩⟩, ⟨.polynomial 50, [15, 6, 75], ⟨13, true, (89189/200000)⟩⟩, ⟨.polynomial 2, [65, 4, 45], ⟨47, false, (14363/31250)⟩⟩]
def state57 : List Endpoint := [⟨47, false, (14363/31250)⟩, ⟨13, true, (89189/200000)⟩, ⟨258, true, (717977/1000000)⟩, ⟨34, true, (90537/125000)⟩, ⟨237, true, (177443/1000000)⟩, ⟨78, true, (35187/200000)⟩, ⟨27, true, (27387/200000)⟩, ⟨167, true, (66613/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨47, false, (14363/31250)⟩, ⟨13, true, (89189/200000)⟩, ⟨258, true, (717977/1000000)⟩, ⟨34, true, (90537/125000)⟩, ⟨237, true, (177443/1000000)⟩, ⟨78, true, (35187/200000)⟩, ⟨27, true, (27387/200000)⟩, ⟨167, true, (66613/500000)⟩, ⟨16, true, (9569/62500)⟩, ⟨56, true, (3729/25000)⟩, ⟨368, true, (131879/1000000)⟩, ⟨456, true, (42531/200000)⟩, ⟨236, true, (2721/15625)⟩, ⟨468, false, (242097/500000)⟩, ⟨68, true, (35159/200000)⟩, ⟨567, true, (47269/250000)⟩, ⟨37, false, (405819/1000000)⟩, ⟨156, true, (34339/200000)⟩, ⟨135, false, (638173/1000000)⟩, ⟨38, true, (23253/200000)⟩, ⟨346, true, (23113/62500)⟩, ⟨345, true, (361827/1000000)⟩, ⟨47, true, (169181/500000)⟩, ⟨37, true, (264303/1000000)⟩, ⟨168, true, (40851/250000)⟩, ⟨134, true, (5649/10000)⟩, ⟨126, true, (69851/500000)⟩, ⟨149, true, (6723/62500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 18, 20, 21, 22, 24, 26, 27, 35, 36, 40, 42, 44, 48, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 51, [9, 55, 15], ⟨57, true, (107809/250000)⟩⟩, ⟨.polynomial 3, [0, 6, 41], ⟨58, true, (700171/1000000)⟩⟩, ⟨.polynomial 3, [35, 7, 42], ⟨57, false, (15189/25000)⟩⟩, ⟨.polynomial 52, [11, 58, 10], ⟨17, true, (37933/100000)⟩⟩, ⟨.polynomial 53, [12, 18, 28], ⟨18, true, (492303/1000000)⟩⟩, ⟨.polynomial 54, [17, 31, 50], ⟨123, true, (203423/500000)⟩⟩, ⟨.polynomial 55, [59, 57, 17], ⟨245, true, (79731/200000)⟩⟩, ⟨.polynomial 57, [22, 47, 46], ⟨568, true, (93769/250000)⟩⟩]
def state58 : List Endpoint := [⟨568, true, (93769/250000)⟩, ⟨245, true, (79731/200000)⟩, ⟨123, true, (203423/500000)⟩, ⟨18, true, (492303/1000000)⟩, ⟨17, true, (37933/100000)⟩, ⟨57, false, (15189/25000)⟩, ⟨58, true, (700171/1000000)⟩, ⟨57, true, (107809/250000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 6, [71, 65, 70, 27, 46], ⟨28, true, (115841/1000000)⟩⟩, ⟨.polynomial 7, [12, 64, 32, 67, 9], ⟨36, true, (40007/200000)⟩⟩, ⟨.polynomial 8, [68, 15, 67, 65, 10], ⟨68, true, (7041/40000)⟩⟩, ⟨.polynomial 67, [12, 58, 34, 59, 48], ⟨137, true, (89609/500000)⟩⟩, ⟨.polynomial 11, [6, 58, 66, 60, 44], ⟨138, true, (20477/100000)⟩⟩, ⟨.polynomial 64, [34, 58, 33, 61, 41], ⟨356, true, (44589/200000)⟩⟩, ⟨.polynomial 14, [75, 6, 12, 65, 44], ⟨56, true, (7469/50000)⟩⟩, ⟨.polynomial 70, [16, 42, 71, 40, 50], ⟨139, true, (5339/40000)⟩⟩]
def state59 : List Endpoint := [⟨139, true, (5339/40000)⟩, ⟨56, true, (7469/50000)⟩, ⟨356, true, (44589/200000)⟩, ⟨138, true, (20477/100000)⟩, ⟨137, true, (89609/500000)⟩, ⟨68, true, (7041/40000)⟩, ⟨36, true, (40007/200000)⟩, ⟨28, true, (115841/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 69, [41, 57, 0, 59, 34], ⟨149, true, (108153/1000000)⟩⟩, ⟨.polynomial 16, [39, 64, 16, 67, 33], ⟨457, true, (35273/200000)⟩⟩, ⟨.polynomial 71, [40, 62, 23, 68, 34], ⟨478, true, (117859/1000000)⟩⟩, ⟨.polynomial 19, [76, 58, 8, 0, 32], ⟨78, true, (11009/62500)⟩⟩, ⟨.polynomial 59, [72, 75, 37, 26, 71, 16, 17], ⟨126, true, (4377/31250)⟩⟩, ⟨.polynomial 21, [72, 1, 13, 27, 23, 76, 18], ⟨268, true, (1107/5000)⟩⟩, ⟨.polynomial 22, [43, 17, 65, 41, 70, 79, 55], ⟨134, true, (282977/500000)⟩⟩, ⟨.polynomial 27, [0, 74, 68, 16, 43, 75, 55], ⟨146, true, (25807/100000)⟩⟩]
def state60 : List Endpoint := [⟨146, true, (25807/100000)⟩, ⟨134, true, (282977/500000)⟩, ⟨268, true, (1107/5000)⟩, ⟨126, true, (4377/31250)⟩, ⟨78, true, (11009/62500)⟩, ⟨478, true, (117859/1000000)⟩, ⟨457, true, (35273/200000)⟩, ⟨149, true, (108153/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 28, [69, 26, 34, 76, 11, 75, 56], ⟨168, true, (20439/125000)⟩⟩, ⟨.polynomial 29, [83, 13, 80, 2, 47, 70, 61], ⟨467, true, (76341/500000)⟩⟩, ⟨.polynomial 32, [87, 65, 28, 81, 17, 41, 59], ⟨267, true, (118217/1000000)⟩⟩, ⟨.polynomial 33, [30, 66, 76, 82, 46, 1, 61], ⟨367, true, (124517/1000000)⟩⟩, ⟨.polynomial 63, [31, 67, 78, 17, 50, 38, 41], ⟨37, true, (53017/200000)⟩⟩, ⟨.polynomial 34, [87, 84, 3], ⟨47, true, (169341/500000)⟩⟩, ⟨.polynomial 35, [64, 10, 11], ⟨47, false, (229493/500000)⟩⟩, ⟨.polynomial 36, [16, 86, 46], ⟨57, true, (13483/31250)⟩⟩]
def state61 : List Endpoint := [⟨57, true, (13483/31250)⟩, ⟨47, false, (229493/500000)⟩, ⟨47, true, (169341/500000)⟩, ⟨37, true, (53017/200000)⟩, ⟨367, true, (124517/1000000)⟩, ⟨267, true, (118217/1000000)⟩, ⟨467, true, (76341/500000)⟩, ⟨168, true, (20439/125000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨57, true, (13483/31250)⟩, ⟨47, false, (229493/500000)⟩, ⟨47, true, (169341/500000)⟩, ⟨37, true, (53017/200000)⟩, ⟨367, true, (124517/1000000)⟩, ⟨267, true, (118217/1000000)⟩, ⟨467, true, (76341/500000)⟩, ⟨168, true, (20439/125000)⟩, ⟨146, true, (25807/100000)⟩, ⟨134, true, (282977/500000)⟩, ⟨268, true, (1107/5000)⟩, ⟨126, true, (4377/31250)⟩, ⟨78, true, (11009/62500)⟩, ⟨478, true, (117859/1000000)⟩, ⟨457, true, (35273/200000)⟩, ⟨149, true, (108153/1000000)⟩, ⟨56, true, (7469/50000)⟩, ⟨356, true, (44589/200000)⟩, ⟨68, true, (7041/40000)⟩, ⟨36, true, (40007/200000)⟩, ⟨568, true, (93769/250000)⟩, ⟨245, true, (79731/200000)⟩, ⟨17, true, (37933/100000)⟩, ⟨34, true, (90537/125000)⟩, ⟨237, true, (177443/1000000)⟩, ⟨16, true, (9569/62500)⟩, ⟨236, true, (2721/15625)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 21, 22, 24, 25, 28, 35, 36, 40, 44, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 37, [32, 12, 39], ⟨57, false, (607351/1000000)⟩⟩, ⟨.polynomial 37, [1, 13, 40], ⟨58, true, (3503/5000)⟩⟩, ⟨.polynomial 39, [27, 20, 9], ⟨18, true, (492641/1000000)⟩⟩, ⟨.polynomial 40, [29, 53, 20], ⟨235, true, (490089/1000000)⟩⟩, ⟨.polynomial 72, [54, 33, 14], ⟨568, false, (52493/100000)⟩⟩, ⟨.polynomial 43, [54, 51, 19], ⟨345, true, (72473/200000)⟩⟩, ⟨.polynomial 44, [55, 10, 12], ⟨346, true, (370199/1000000)⟩⟩, ⟨.polynomial 45, [13, 20, 45], ⟨468, true, (363541/1000000)⟩⟩]
def state62 : List Endpoint := [⟨468, true, (363541/1000000)⟩, ⟨346, true, (370199/1000000)⟩, ⟨345, true, (72473/200000)⟩, ⟨568, false, (52493/100000)⟩, ⟨235, true, (490089/1000000)⟩, ⟨18, true, (492641/1000000)⟩, ⟨58, true, (3503/5000)⟩, ⟨57, false, (607351/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 65, [31, 41], ⟨38, true, (29071/250000)⟩⟩, ⟨.polynomial 47, [31, 8], ⟨15, true, (154123/1000000)⟩⟩, ⟨.polynomial 73, [19], ⟨145, false, (217023/500000)⟩⟩, ⟨.polynomial 66, [5], ⟨135, false, (127527/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [49, 5, 69, 31, 2, 59, 54], ⟨156, true, (42979/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,3, true⟩, [50, 62, 15, 16, 50], ⟨37, false, (405499/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [51, 63, 16, 17, 4, 61, 56], ⟨157, true, (2539/10000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [50, 59, 40, 34, 15, 61, 0], ⟨567, true, (189459/1000000)⟩⟩]
def state63 : List Endpoint := [⟨567, true, (189459/1000000)⟩, ⟨157, true, (2539/10000)⟩, ⟨37, false, (405499/1000000)⟩, ⟨156, true, (42979/250000)⟩, ⟨135, false, (127527/200000)⟩, ⟨145, false, (217023/500000)⟩, ⟨15, true, (154123/1000000)⟩, ⟨38, true, (29071/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,7,4), 6, 0,3, false⟩, [17, 22, 70, 73, 39, 19], ⟨36, true, (50117/250000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,8, false⟩, [18, 23, 71, 74, 73, 29], ⟨68, true, (176309/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [51, 10, 0, 75, 55, 66], ⟨346, false, (263137/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [52, 11, 1, 76, 52], ⟨468, false, (3023/6250)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [19, 4, 74, 36, 82, 16, 44], ⟨236, true, (43643/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,5, false⟩, [53, 60, 33, 21, 81, 50], ⟨257, false, (11291/20000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [52, 66, 33, 1, 43, 16, 64], ⟨456, true, (26621/125000)⟩⟩, ⟨.barycentric ⟨(2,7,5), 6, 3,8, false⟩, [1, 7, 28, 73, 76, 68, 66], ⟨368, true, (32987/250000)⟩⟩]
def state64 : List Endpoint := [⟨368, true, (32987/250000)⟩, ⟨456, true, (26621/125000)⟩, ⟨257, false, (11291/20000)⟩, ⟨236, true, (43643/250000)⟩, ⟨468, false, (3023/6250)⟩, ⟨346, false, (263137/500000)⟩, ⟨68, true, (176309/1000000)⟩, ⟨36, true, (50117/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 0,5, true⟩, [53, 44, 34, 74, 84, 22], ⟨56, true, (37357/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [54, 45, 35, 75, 84, 15, 22], ⟨16, true, (38351/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [54, 40, 72, 75, 70, 34, 13], ⟨167, true, (133333/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [8, 33, 31, 76, 89, 88, 85], ⟨27, true, (137007/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,8, false⟩, [8, 66, 41, 34, 84, 10], ⟨78, true, (441/2500)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [24, 67, 68, 13, 25, 8, 82], ⟨237, true, (88901/500000)⟩⟩, ⟨.polynomial 48, [84, 34], ⟨34, true, (724367/1000000)⟩⟩, ⟨.polynomial 49, [36, 69], ⟨258, true, (718067/1000000)⟩⟩]
def state65 : List Endpoint := [⟨258, true, (718067/1000000)⟩, ⟨34, true, (724367/1000000)⟩, ⟨237, true, (88901/500000)⟩, ⟨78, true, (441/2500)⟩, ⟨27, true, (137007/1000000)⟩, ⟨167, true, (133333/1000000)⟩, ⟨16, true, (38351/250000)⟩, ⟨56, true, (37357/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 50, [15, 6, 76], ⟨13, true, (55859/125000)⟩⟩, ⟨.polynomial 2, [66, 4, 46], ⟨47, false, (45873/100000)⟩⟩, ⟨.polynomial 51, [9, 88, 18], ⟨57, true, (431887/1000000)⟩⟩, ⟨.polynomial 3, [67, 6, 74], ⟨57, false, (121419/200000)⟩⟩, ⟨.polynomial 52, [10, 90, 9], ⟨17, true, (379737/1000000)⟩⟩, ⟨.polynomial 53, [11, 19, 44], ⟨18, true, (19729/40000)⟩⟩, ⟨.polynomial 54, [17, 49, 82], ⟨123, true, (101909/250000)⟩⟩, ⟨.polynomial 55, [91, 89, 16], ⟨245, true, (49871/125000)⟩⟩]
def state66 : List Endpoint := [⟨245, true, (49871/125000)⟩, ⟨123, true, (101909/250000)⟩, ⟨18, true, (19729/40000)⟩, ⟨17, true, (379737/1000000)⟩, ⟨57, false, (121419/200000)⟩, ⟨57, true, (431887/1000000)⟩, ⟨47, false, (45873/100000)⟩, ⟨13, true, (55859/125000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨245, true, (49871/125000)⟩, ⟨123, true, (101909/250000)⟩, ⟨18, true, (19729/40000)⟩, ⟨17, true, (379737/1000000)⟩, ⟨57, false, (121419/200000)⟩, ⟨57, true, (431887/1000000)⟩, ⟨47, false, (45873/100000)⟩, ⟨13, true, (55859/125000)⟩, ⟨258, true, (718067/1000000)⟩, ⟨34, true, (724367/1000000)⟩, ⟨237, true, (88901/500000)⟩, ⟨78, true, (441/2500)⟩, ⟨27, true, (137007/1000000)⟩, ⟨16, true, (38351/250000)⟩, ⟨368, true, (32987/250000)⟩, ⟨456, true, (26621/125000)⟩, ⟨236, true, (43643/250000)⟩, ⟨468, false, (3023/6250)⟩, ⟨567, true, (189459/1000000)⟩, ⟨37, false, (405499/1000000)⟩, ⟨156, true, (42979/250000)⟩, ⟨135, false, (127527/200000)⟩, ⟨145, false, (217023/500000)⟩, ⟨38, true, (29071/250000)⟩, ⟨346, true, (370199/1000000)⟩, ⟨345, true, (72473/200000)⟩, ⟨47, true, (169341/500000)⟩, ⟨37, true, (53017/200000)⟩, ⟨134, true, (282977/500000)⟩, ⟨149, true, (108153/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 19, 20, 24, 26, 27, 28, 29, 31, 33, 34, 42, 43, 49, 55, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 57, [18, 42, 41], ⟨568, true, (375459/1000000)⟩⟩, ⟨.polynomial 6, [66, 60, 65, 24, 41], ⟨28, true, (115847/1000000)⟩⟩, ⟨.polynomial 7, [11, 59, 29, 62, 8], ⟨36, true, (40119/200000)⟩⟩, ⟨.polynomial 8, [63, 14, 62, 60, 9], ⟨68, true, (176459/1000000)⟩⟩, ⟨.polynomial 67, [11, 53, 31, 54, 43], ⟨137, true, (89853/500000)⟩⟩, ⟨.polynomial 11, [6, 53, 61, 55, 39], ⟨138, true, (205063/1000000)⟩⟩, ⟨.polynomial 64, [31, 53, 30, 56, 36], ⟨356, true, (223197/1000000)⟩⟩, ⟨.polynomial 74, [32, 50, 57, 51, 29], ⟨359, true, (171363/1000000)⟩⟩]
def state67 : List Endpoint := [⟨359, true, (171363/1000000)⟩, ⟨356, true, (223197/1000000)⟩, ⟨138, true, (205063/1000000)⟩, ⟨137, true, (89853/500000)⟩, ⟨68, true, (176459/1000000)⟩, ⟨36, true, (40119/200000)⟩, ⟨28, true, (115847/1000000)⟩, ⟨568, true, (375459/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 70, [15, 37, 66, 36, 45], ⟨139, true, (33521/250000)⟩⟩, ⟨.polynomial 69, [37, 52, 0, 54, 30], ⟨149, true, (27129/250000)⟩⟩, ⟨.polynomial 75, [70, 9, 6, 25, 27], ⟨56, true, (149887/1000000)⟩⟩, ⟨.polynomial 16, [37, 60, 16, 63, 30], ⟨457, true, (176727/1000000)⟩⟩, ⟨.polynomial 71, [38, 58, 23, 64, 31], ⟨478, true, (29533/250000)⟩⟩, ⟨.polynomial 19, [72, 54, 9, 0, 30], ⟨78, true, (176537/1000000)⟩⟩, ⟨.polynomial 59, [68, 71, 34, 26, 67, 17, 18], ⟨126, true, (8769/62500)⟩⟩, ⟨.polynomial 21, [68, 1, 14, 27, 23, 72, 19], ⟨268, true, (8871/40000)⟩⟩]
def state68 : List Endpoint := [⟨268, true, (8871/40000)⟩, ⟨126, true, (8769/62500)⟩, ⟨78, true, (176537/1000000)⟩, ⟨478, true, (29533/250000)⟩, ⟨457, true, (176727/1000000)⟩, ⟨56, true, (149887/1000000)⟩, ⟨149, true, (27129/250000)⟩, ⟨139, true, (33521/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 22, [41, 18, 61, 39, 66, 75, 51], ⟨134, true, (7083/12500)⟩⟩, ⟨.polynomial 27, [0, 70, 64, 17, 41, 71, 51], ⟨146, true, (12917/50000)⟩⟩, ⟨.polynomial 28, [65, 26, 32, 72, 12, 71, 52], ⟨168, true, (32717/200000)⟩⟩, ⟨.polynomial 29, [79, 14, 76, 2, 45, 66, 57], ⟨467, true, (38223/250000)⟩⟩, ⟨.polynomial 32, [83, 61, 28, 77, 18, 38, 55], ⟨267, true, (118279/1000000)⟩⟩, ⟨.polynomial 33, [30, 62, 72, 78, 44, 1, 57], ⟨367, true, (62281/500000)⟩⟩, ⟨.polynomial 63, [31, 63, 74, 18, 48, 36, 39], ⟨37, true, (265599/1000000)⟩⟩, ⟨.polynomial 34, [83, 80, 3], ⟨47, true, (84723/250000)⟩⟩]
def state69 : List Endpoint := [⟨47, true, (84723/250000)⟩, ⟨37, true, (265599/1000000)⟩, ⟨367, true, (62281/500000)⟩, ⟨267, true, (118279/1000000)⟩, ⟨467, true, (38223/250000)⟩, ⟨168, true, (32717/200000)⟩, ⟨146, true, (12917/50000)⟩, ⟨134, true, (7083/12500)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 35, [60, 10, 11], ⟨47, false, (5729/12500)⟩⟩, ⟨.polynomial 36, [14, 82, 43], ⟨57, true, (216173/500000)⟩⟩, ⟨.polynomial 37, [61, 12, 68], ⟨57, false, (303479/500000)⟩⟩, ⟨.polynomial 39, [40, 23, 8], ⟨18, true, (61681/125000)⟩⟩, ⟨.polynomial 40, [44, 81, 21], ⟨235, true, (490769/1000000)⟩⟩, ⟨.polynomial 72, [82, 61, 13], ⟨568, false, (104911/200000)⟩⟩, ⟨.polynomial 43, [82, 79, 18], ⟨345, true, (362727/1000000)⟩⟩, ⟨.polynomial 44, [83, 9, 11], ⟨346, true, (185227/500000)⟩⟩]
def state70 : List Endpoint := [⟨346, true, (185227/500000)⟩, ⟨345, true, (362727/1000000)⟩, ⟨568, false, (104911/200000)⟩, ⟨235, true, (490769/1000000)⟩, ⟨18, true, (61681/125000)⟩, ⟨57, false, (303479/500000)⟩, ⟨57, true, (216173/500000)⟩, ⟨47, false, (5729/12500)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 45, [12, 19, 73], ⟨468, true, (45503/125000)⟩⟩, ⟨.polynomial 65, [42, 69], ⟨38, true, (23259/200000)⟩⟩, ⟨.polynomial 47, [37, 7], ⟨15, true, (77217/500000)⟩⟩, ⟨.polynomial 73, [18], ⟨145, false, (5417/12500)⟩⟩, ⟨.polynomial 66, [5], ⟨135, false, (637273/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [77, 5, 97, 34, 2, 87, 82], ⟨156, true, (172063/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,3, true⟩, [78, 90, 14, 15, 78], ⟨37, false, (405289/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [79, 91, 15, 16, 4, 89, 84], ⟨157, true, (254013/1000000)⟩⟩]
def state71 : List Endpoint := [⟨157, true, (254013/1000000)⟩, ⟨37, false, (405289/1000000)⟩, ⟨156, true, (172063/1000000)⟩, ⟨135, false, (637273/1000000)⟩, ⟨145, false, (5417/12500)⟩, ⟨15, true, (77217/500000)⟩, ⟨38, true, (23259/200000)⟩, ⟨468, true, (45503/125000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [78, 87, 53, 37, 14, 89, 0], ⟨567, true, (37951/200000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,3, false⟩, [16, 21, 98, 101, 50, 18], ⟨36, true, (100439/500000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,8, false⟩, [17, 22, 99, 102, 101, 28], ⟨68, true, (35329/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [79, 10, 0, 103, 83, 94], ⟨346, false, (5259/10000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [80, 11, 1, 104, 80], ⟨468, false, (30209/62500)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [18, 4, 102, 34, 110, 16, 55], ⟨236, true, (174889/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,5, false⟩, [81, 88, 32, 20, 109, 78], ⟨257, false, (282087/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [80, 94, 32, 1, 47, 16, 92], ⟨456, true, (26647/125000)⟩⟩]
def state72 : List Endpoint := [⟨456, true, (26647/125000)⟩, ⟨257, false, (282087/500000)⟩, ⟨236, true, (174889/1000000)⟩, ⟨468, false, (30209/62500)⟩, ⟨346, false, (5259/10000)⟩, ⟨68, true, (35329/200000)⟩, ⟨36, true, (100439/500000)⟩, ⟨567, true, (37951/200000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨456, true, (26647/125000)⟩, ⟨257, false, (282087/500000)⟩, ⟨236, true, (174889/1000000)⟩, ⟨468, false, (30209/62500)⟩, ⟨346, false, (5259/10000)⟩, ⟨68, true, (35329/200000)⟩, ⟨36, true, (100439/500000)⟩, ⟨567, true, (37951/200000)⟩, ⟨37, false, (405289/1000000)⟩, ⟨156, true, (172063/1000000)⟩, ⟨135, false, (637273/1000000)⟩, ⟨145, false, (5417/12500)⟩, ⟨15, true, (77217/500000)⟩, ⟨38, true, (23259/200000)⟩, ⟨346, true, (185227/500000)⟩, ⟨345, true, (362727/1000000)⟩, ⟨568, false, (104911/200000)⟩, ⟨235, true, (490769/1000000)⟩, ⟨18, true, (61681/125000)⟩, ⟨47, true, (84723/250000)⟩, ⟨37, true, (265599/1000000)⟩, ⟨367, true, (62281/500000)⟩, ⟨267, true, (118279/1000000)⟩, ⟨467, true, (38223/250000)⟩, ⟨168, true, (32717/200000)⟩, ⟨146, true, (12917/50000)⟩, ⟨134, true, (7083/12500)⟩, ⟨268, true, (8871/40000)⟩, ⟨126, true, (8769/62500)⟩, ⟨478, true, (29533/250000)⟩, ⟨457, true, (176727/1000000)⟩, ⟨56, true, (149887/1000000)⟩, ⟨149, true, (27129/250000)⟩, ⟨359, true, (171363/1000000)⟩, ⟨356, true, (223197/1000000)⟩, ⟨568, true, (375459/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨347, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 40, 41, 47, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(2,7,5), 6, 3,8, false⟩, [1, 7, 22, 57, 60, 53, 51], ⟨368, true, (65997/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [39, 36, 28, 58, 67, 13, 19], ⟨16, true, (153603/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [39, 32, 56, 58, 54, 27, 11], ⟨167, true, (66701/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [7, 26, 24, 59, 72, 71, 68], ⟨27, true, (27411/200000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,8, false⟩, [7, 50, 33, 27, 67, 9], ⟨78, true, (35341/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [21, 51, 52, 12, 22, 7, 65], ⟨237, true, (4451/25000)⟩⟩, ⟨.polynomial 48, [67, 27], ⟨34, true, (181103/250000)⟩⟩, ⟨.polynomial 49, [29, 53], ⟨258, true, (718129/1000000)⟩⟩]
def state73 : List Endpoint := [⟨258, true, (718129/1000000)⟩, ⟨34, true, (181103/250000)⟩, ⟨237, true, (4451/25000)⟩, ⟨78, true, (35341/200000)⟩, ⟨27, true, (27411/200000)⟩, ⟨167, true, (66701/500000)⟩, ⟨16, true, (153603/1000000)⟩, ⟨368, true, (65997/500000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 50, [14, 6, 60], ⟨13, true, (447481/1000000)⟩⟩, ⟨.polynomial 2, [50, 4, 38], ⟨47, false, (57269/125000)⟩⟩, ⟨.polynomial 51, [41, 71, 17], ⟨57, true, (216321/500000)⟩⟩, ⟨.polynomial 3, [0, 6, 58], ⟨58, true, (702347/1000000)⟩⟩, ⟨.polynomial 3, [52, 7, 59], ⟨57, false, (60679/100000)⟩⟩, ⟨.polynomial 52, [11, 74, 10], ⟨17, true, (76001/200000)⟩⟩, ⟨.polynomial 53, [12, 19, 38], ⟨18, true, (493833/1000000)⟩⟩, ⟨.polynomial 76, [17, 72, 49], ⟨235, true, (245543/500000)⟩⟩]
def state74 : List Endpoint := [⟨235, true, (245543/500000)⟩, ⟨18, true, (493833/1000000)⟩, ⟨17, true, (76001/200000)⟩, ⟨57, false, (60679/100000)⟩, ⟨58, true, (702347/1000000)⟩, ⟨57, true, (216321/500000)⟩, ⟨47, false, (57269/125000)⟩, ⟨13, true, (447481/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 54, [18, 44, 68], ⟨123, true, (408193/1000000)⟩⟩, ⟨.polynomial 55, [76, 74, 17], ⟨245, true, (49897/125000)⟩⟩, ⟨.polynomial 57, [25, 65, 64], ⟨568, true, (75151/200000)⟩⟩, ⟨.polynomial 6, [88, 82, 87, 32, 64], ⟨28, true, (115851/1000000)⟩⟩, ⟨.polynomial 7, [13, 81, 40, 84, 10], ⟨36, true, (200961/1000000)⟩⟩, ⟨.polynomial 8, [85, 16, 84, 82, 11], ⟨68, true, (176743/1000000)⟩⟩, ⟨.polynomial 67, [13, 76, 42, 77, 66], ⟨137, true, (180027/1000000)⟩⟩, ⟨.polynomial 11, [6, 76, 83, 78, 62], ⟨138, true, (205269/1000000)⟩⟩]
def state75 : List Endpoint := [⟨138, true, (205269/1000000)⟩, ⟨137, true, (180027/1000000)⟩, ⟨68, true, (176743/1000000)⟩, ⟨36, true, (200961/1000000)⟩, ⟨28, true, (115851/1000000)⟩, ⟨568, true, (75151/200000)⟩, ⟨245, true, (49897/125000)⟩, ⟨123, true, (408193/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 64, [39, 76, 38, 79, 60], ⟨356, true, (223363/1000000)⟩⟩, ⟨.polynomial 77, [9, 73, 83, 58, 35], ⟨259, true, (29547/200000)⟩⟩, ⟨.polynomial 74, [41, 74, 81, 75, 37], ⟨359, true, (2683/15625)⟩⟩, ⟨.polynomial 70, [18, 59, 89, 53, 69], ⟨139, true, (16809/125000)⟩⟩, ⟨.polynomial 69, [54, 76, 0, 78, 38], ⟨149, true, (108753/1000000)⟩⟩, ⟨.polynomial 75, [93, 10, 7, 29, 32], ⟨56, true, (601/4000)⟩⟩, ⟨.polynomial 16, [49, 84, 19, 86, 38], ⟨457, true, (2213/12500)⟩⟩, ⟨.polynomial 71, [50, 82, 26, 87, 39], ⟨478, true, (118311/1000000)⟩⟩]
def state76 : List Endpoint := [⟨478, true, (118311/1000000)⟩, ⟨457, true, (2213/12500)⟩, ⟨56, true, (601/4000)⟩, ⟨149, true, (108753/1000000)⟩, ⟨139, true, (16809/125000)⟩, ⟨359, true, (2683/15625)⟩, ⟨259, true, (29547/200000)⟩, ⟨356, true, (223363/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨478, true, (118311/1000000)⟩, ⟨457, true, (2213/12500)⟩, ⟨56, true, (601/4000)⟩, ⟨149, true, (108753/1000000)⟩, ⟨359, true, (2683/15625)⟩, ⟨259, true, (29547/200000)⟩, ⟨356, true, (223363/1000000)⟩, ⟨138, true, (205269/1000000)⟩, ⟨137, true, (180027/1000000)⟩, ⟨68, true, (176743/1000000)⟩, ⟨36, true, (200961/1000000)⟩, ⟨28, true, (115851/1000000)⟩, ⟨568, true, (75151/200000)⟩, ⟨245, true, (49897/125000)⟩, ⟨18, true, (493833/1000000)⟩, ⟨17, true, (76001/200000)⟩, ⟨57, false, (60679/100000)⟩, ⟨58, true, (702347/1000000)⟩, ⟨13, true, (447481/1000000)⟩, ⟨258, true, (718129/1000000)⟩, ⟨34, true, (181103/250000)⟩, ⟨237, true, (4451/25000)⟩, ⟨27, true, (27411/200000)⟩, ⟨16, true, (153603/1000000)⟩, ⟨368, true, (65997/500000)⟩, ⟨236, true, (174889/1000000)⟩, ⟨468, false, (30209/62500)⟩, ⟨567, true, (37951/200000)⟩, ⟨15, true, (77217/500000)⟩, ⟨345, true, (362727/1000000)⟩, ⟨47, true, (84723/250000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨347, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 23, 24, 25, 26, 28, 30, 31, 34, 35, 39, 44, 47, 51, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 82, 84, 85, 86, 87, 88, 89, 90, 92, 93, 95, 96, 98, 99, 101] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 58, [11, 43, 17, 49, 31], ⟨38, true, (116331/1000000)⟩⟩, ⟨.polynomial 19, [52, 39, 10, 1, 27], ⟨78, true, (88397/500000)⟩⟩, ⟨.polynomial 21, [49, 0, 14, 24, 21, 52, 18], ⟨268, true, (13877/62500)⟩⟩, ⟨.polynomial 22, [32, 17, 44, 2, 48, 54, 36], ⟨134, true, (283551/500000)⟩⟩, ⟨.polynomial 28, [46, 23, 28, 52, 11, 51, 36], ⟨168, true, (32727/200000)⟩⟩, ⟨.polynomial 29, [57, 13, 55, 1, 35, 47, 40], ⟨467, true, (19129/125000)⟩⟩, ⟨.polynomial 78, [51, 36, 34, 52, 24, 7, 42], ⟨147, true, (34487/125000)⟩⟩, ⟨.polynomial 32, [61, 45, 26, 57, 18, 34, 40], ⟨267, true, (4733/40000)⟩⟩]
def state77 : List Endpoint := [⟨267, true, (4733/40000)⟩, ⟨147, true, (34487/125000)⟩, ⟨467, true, (19129/125000)⟩, ⟨168, true, (32727/200000)⟩, ⟨134, true, (283551/500000)⟩, ⟨268, true, (13877/62500)⟩, ⟨78, true, (88397/500000)⟩, ⟨38, true, (116331/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 63, [28, 46, 54, 17, 38, 32, 34], ⟨37, true, (265937/1000000)⟩⟩, ⟨.polynomial 79, [19, 32, 51], ⟨13, true, (111891/250000)⟩⟩, ⟨.polynomial 34, [62, 60, 4], ⟨47, true, (42379/125000)⟩⟩, ⟨.polynomial 35, [45, 9, 11], ⟨47, false, (114471/250000)⟩⟩, ⟨.polynomial 35, [1, 46, 12], ⟨78, false, (147823/500000)⟩⟩, ⟨.polynomial 36, [15, 63, 40], ⟨57, true, (86601/200000)⟩⟩, ⟨.polynomial 37, [47, 12, 53], ⟨57, false, (606701/1000000)⟩⟩, ⟨.polynomial 39, [38, 24, 10], ⟨18, true, (493981/1000000)⟩⟩]
def state78 : List Endpoint := [⟨18, true, (493981/1000000)⟩, ⟨57, false, (606701/1000000)⟩, ⟨57, true, (86601/200000)⟩, ⟨78, false, (147823/500000)⟩, ⟨47, false, (114471/250000)⟩, ⟨47, true, (42379/125000)⟩, ⟨13, true, (111891/250000)⟩, ⟨37, true, (265937/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 40, [41, 63, 22], ⟨235, true, (122813/250000)⟩⟩, ⟨.polynomial 80, [64, 9, 44], ⟨257, true, (10027/25000)⟩⟩, ⟨.polynomial 72, [65, 49, 15], ⟨568, false, (262149/500000)⟩⟩, ⟨.polynomial 43, [65, 63, 20], ⟨345, true, (2269/6250)⟩⟩, ⟨.polynomial 45, [14, 20, 58], ⟨468, true, (364343/1000000)⟩⟩, ⟨.polynomial 47, [36, 6], ⟨15, true, (154639/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [59, 68, 11, 13, 0, 67, 63], ⟨157, true, (31761/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [58, 65, 46, 33, 9, 67, 0], ⟨567, true, (4749/25000)⟩⟩]
def state79 : List Endpoint := [⟨567, true, (4749/25000)⟩, ⟨157, true, (31761/125000)⟩, ⟨15, true, (154639/1000000)⟩, ⟨468, true, (364343/1000000)⟩, ⟨345, true, (2269/6250)⟩, ⟨568, false, (262149/500000)⟩, ⟨257, true, (10027/25000)⟩, ⟨235, true, (122813/250000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨567, true, (4749/25000)⟩, ⟨15, true, (154639/1000000)⟩, ⟨468, true, (364343/1000000)⟩, ⟨345, true, (2269/6250)⟩, ⟨568, false, (262149/500000)⟩, ⟨257, true, (10027/25000)⟩, ⟨235, true, (122813/250000)⟩, ⟨18, true, (493981/1000000)⟩, ⟨57, false, (606701/1000000)⟩, ⟨78, false, (147823/500000)⟩, ⟨47, false, (114471/250000)⟩, ⟨47, true, (42379/125000)⟩, ⟨13, true, (111891/250000)⟩, ⟨37, true, (265937/1000000)⟩, ⟨147, true, (34487/125000)⟩, ⟨467, true, (19129/125000)⟩, ⟨168, true, (32727/200000)⟩, ⟨268, true, (13877/62500)⟩, ⟨78, true, (88397/500000)⟩, ⟨478, true, (118311/1000000)⟩, ⟨457, true, (2213/12500)⟩, ⟨56, true, (601/4000)⟩, ⟨149, true, (108753/1000000)⟩, ⟨359, true, (2683/15625)⟩, ⟨259, true, (29547/200000)⟩, ⟨568, true, (75151/200000)⟩, ⟨245, true, (49897/125000)⟩, ⟨17, true, (76001/200000)⟩, ⟨258, true, (718129/1000000)⟩, ⟨34, true, (181103/250000)⟩, ⟨237, true, (4451/25000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 24, 25, 26, 27, 28, 29, 36, 37, 39, 43, 44, 45, 55, 58, 62, 63, 64, 66, 67, 68, 71, 73, 74, 75, 76, 77, 79] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(0,7,4), 6, 0,3, false⟩, [10, 15, 41, 43, 29, 13], ⟨36, true, (50287/250000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,8, false⟩, [11, 16, 42, 44, 43, 19], ⟨68, true, (35373/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [34, 4, 0, 45, 34], ⟨468, false, (120781/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [11, 3, 44, 24, 48, 9, 33], ⟨236, true, (175107/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [35, 29, 21, 43, 48, 5, 11], ⟨16, true, (30747/200000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,8, false⟩, [2, 38, 24, 20, 47, 3], ⟨78, true, (35381/200000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 4,8, false⟩, [3, 39, 25, 21, 3], ⟨478, false, (59273/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [11, 40, 41, 7, 13, 3, 47], ⟨237, true, (89103/500000)⟩⟩]
def state80 : List Endpoint := [⟨237, true, (89103/500000)⟩, ⟨478, false, (59273/250000)⟩, ⟨78, true, (35381/200000)⟩, ⟨16, true, (30747/200000)⟩, ⟨236, true, (175107/1000000)⟩, ⟨468, false, (120781/250000)⟩, ⟨68, true, (35373/200000)⟩, ⟨36, true, (50287/250000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-181103/250000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-111891/250000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-718129/1000000),[])]
def factor5 : Polynomial := [((75103/125000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-29547/200000),[])]
def factor7 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-279/1000),[])]
def factor8 : Polynomial := [((3981/6250),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor9 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-2683/15625),[])]
def factor10 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-108753/1000000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-175107/1000000),[])]
def factor13 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-364343/1000000),[])]
def factor14 : Polynomial := [(-1,[6, 11]), (1,[3, 6]), (1,[11]), (1,[7, 10]), (-1,[7]), (-1,[3, 10]), ((120781/250000),[])]
def factor15 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-30747/200000),[])]
def factor16 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-35373/200000),[])]
def factor18 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-50287/250000),[])]
def factor19 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-89103/500000),[])]
def factor20 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-118311/1000000),[])]
def factor21 : Polynomial := [(-1,[8, 11]), (1,[3, 8]), (1,[11]), (1,[9, 10]), (-1,[9]), (-1,[3, 10]), ((59273/250000),[])]
def factor22 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((10287/12500),[]), (1,[3, 8])]
def factor23 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-76001/200000),[])]
def factor24 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-34487/125000),[])]
def factor25 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-35381/200000),[])]
def factor26 : Polynomial := [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10]), ((147823/500000),[])]
def factor27 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-265937/1000000),[])]
def factor31 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-10027/25000),[])]
def factor32 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10]), ((-32727/200000),[])]
def factor33 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-42379/125000),[])]
def factor34 : Polynomial := [(1,[5]),(-1,[3])]
def factor35 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state80, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨34, true, (181103/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((181103/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (111891/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((111891/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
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
  · have he := hb (⟨258, true, (718129/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((718129/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, true, (49897/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((49897/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (29547/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((29547/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (2269/6250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((2269/6250):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (2683/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((2683/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (108753/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((108753/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨236, true, (175107/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((175107/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (364343/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((364343/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, false, (120781/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,6,8)) ≤ (((120781/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (30747/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((30747/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (35373/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((35373/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (50287/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((50287/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (89103/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((89103/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (118311/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((118311/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, false, (59273/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,7,8)) ≤ (((59273/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (2213/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((2213/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (76001/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((76001/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (34487/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((34487/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (35381/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((35381/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, false, (147823/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,7,8)) ≤ (((147823/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨578, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (265937/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((265937/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (10027/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((10027/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (32727/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)
    change (((32727/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (42379/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((42379/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((140123/1000000),(73173/200000)), ((31/251),(52357/200000)), ((158277/250000),(98401/125000)), ((163501/200000),(819177/1000000)), ((158277/250000),(31891/50000)), ((163501/200000),(819177/1000000)), ((77681/250000),(420143/1000000)), ((31311/100000),(45771/100000)), ((12321/20000),(417/500)), ((303957/1000000),(226349/500000)), ((884479/1000000),1), ((140123/1000000),(36499/200000)), ((31/251),(128217/1000000)), ((850789/1000000),1)]

def box0 : Box := [((31/251),(73173/200000)), ((31/251),(91723/250000)), ((594383/1000000),(220/251)), ((163501/200000),(220/251)), ((23343/55000),(220/251)), ((126827/200000),(220/251)), ((31/251),(110777/200000)), ((43301/200000),(161721/250000)), ((370523/1000000),(220/251)), ((147967/1000000),(184509/250000)), ((884479/1000000),1), ((31/251),(36499/200000)), ((31/251),(31657/55000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(149567/200000)⟩, ⟨1,0,false,(73173/200000)⟩, ⟨1,2,true,(594383/1000000)⟩, ⟨1,5,true,(126827/200000)⟩, ⟨2,3,true,(163501/200000)⟩, ⟨2,10,true,(884479/1000000)⟩, ⟨2,11,false,(36499/200000)⟩, ⟨3,1,false,(91723/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsR.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(73173/200000)), ((31/251),(52357/200000)), ((158277/250000),(98401/125000)), ((163501/200000),(220/251)), ((23343/55000),(31891/50000)), ((126827/200000),(220/251)), ((31/251),(110777/200000)), ((43301/200000),(161721/250000)), ((370523/1000000),(220/251)), ((147967/1000000),(184509/250000)), ((884479/1000000),1), ((31/251),(36499/200000)), ((31/251),(510619/1000000)), ((153107/200000),1)]
def cutGroup1 : List Cut := [⟨3,2,true,(158277/250000)⟩, ⟨4,1,false,(52357/200000)⟩, ⟨5,4,false,(353689/500000)⟩, ⟨6,12,false,(559643/1000000)⟩, ⟨7,2,false,(98401/125000)⟩, ⟨8,4,false,(31891/50000)⟩, ⟨9,12,false,(510619/1000000)⟩, ⟨10,13,true,(153107/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(73173/200000)), ((31/251),(52357/200000)), ((158277/250000),(98401/125000)), ((163501/200000),(220/251)), ((23343/55000),(31891/50000)), ((126827/200000),(819177/1000000)), ((55247/250000),(420143/1000000)), ((263833/1000000),(161721/250000)), ((370523/1000000),(220/251)), ((147967/1000000),(184509/250000)), ((884479/1000000),1), ((31/251),(36499/200000)), ((31/251),(95907/250000)), ((850789/1000000),1)]
def cutGroup2 : List Cut := [⟨11,5,false,(819177/1000000)⟩, ⟨11,12,false,(95907/250000)⟩, ⟨11,13,true,(850789/1000000)⟩, ⟨12,7,true,(263833/1000000)⟩, ⟨13,6,false,(258069/500000)⟩, ⟨14,6,true,(69231/500000)⟩, ⟨15,6,true,(55247/250000)⟩, ⟨16,6,false,(420143/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(73173/200000)), ((31/251),(52357/200000)), ((158277/250000),(98401/125000)), ((163501/200000),(220/251)), ((23343/55000),(31891/50000)), ((126827/200000),(819177/1000000)), ((55247/250000),(420143/1000000)), ((31311/100000),(117769/250000)), ((273121/500000),(421439/500000)), ((268503/1000000),(83807/125000)), ((884479/1000000),1), ((31/251),(36499/200000)), ((31/251),(95907/250000)), ((850789/1000000),1)]
def cutGroup3 : List Cut := [⟨16,7,false,(117769/250000)⟩, ⟨17,7,true,(30037/100000)⟩, ⟨18,7,true,(31311/100000)⟩, ⟨19,9,true,(268503/1000000)⟩, ⟨20,8,false,(421439/500000)⟩, ⟨21,8,true,(263379/500000)⟩, ⟨22,9,false,(83807/125000)⟩, ⟨23,8,true,(273121/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(73173/200000)), ((31/251),(52357/200000)), ((158277/250000),(98401/125000)), ((163501/200000),(220/251)), ((23343/55000),(31891/50000)), ((126827/200000),(819177/1000000)), ((77681/250000),(420143/1000000)), ((31311/100000),(117769/250000)), ((12321/20000),(417/500)), ((303957/1000000),(586879/1000000)), ((884479/1000000),1), ((31/251),(36499/200000)), ((31/251),(95907/250000)), ((850789/1000000),1)]
def cutGroup4 : List Cut := [⟨24,9,false,(591593/1000000)⟩, ⟨25,9,true,(30041/100000)⟩, ⟨26,9,false,(586879/1000000)⟩, ⟨27,6,true,(77681/250000)⟩, ⟨28,8,true,(37727/62500)⟩, ⟨29,8,false,(417/500)⟩, ⟨30,9,true,(303957/1000000)⟩, ⟨31,8,true,(12321/20000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨32,7,false,(45771/100000)⟩, ⟨33,9,false,(226349/500000)⟩, ⟨34,3,false,(819177/1000000)⟩, ⟨34,5,true,(163501/200000)⟩, ⟨35,0,true,(140123/1000000)⟩, ⟨36,11,true,(140123/1000000)⟩, ⟨37,4,true,(158277/250000)⟩, ⟨37,12,false,(128217/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state80, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state80, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor38.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor38 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hBFP hCFQ hFQR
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
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  exact coordinate_false p hbox hs hstate80


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  exact Stage0.excluded p hc hbox hAFP hAEP hBFP hCFQ hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmmmmp
