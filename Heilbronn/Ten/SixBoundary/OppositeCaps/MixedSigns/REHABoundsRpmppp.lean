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

/-! The scalar contradiction of the HA/RE route BoundsRpmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRpmppp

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

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,0) true, Bracket.fact (5,7,0) false, Bracket.fact (6,4,2) false, Bracket.fact (6,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,8,5) true, Bracket.fact (7,2,1) false, Bracket.fact (3,7,5) false, Bracket.fact (7,0,3) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, base_holds p hc⟩⟩⟩⟩⟩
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
  let tb11 := (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: (Bracket.fact (2,6,8) false) :: tb3
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩]) ht3 (by rfl)
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,7,0) false) :: (Bracket.fact (6,4,2) false) :: (Bracket.fact (6,4,0) false) :: tb11
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .hull 5, .central true, .hull 4, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb19 := (Bracket.fact (9,2,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨589, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨246, false, (581082018142303/866263750000000)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (558181/1000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (10257793639/63001000000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (43898356731/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((43898356731/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,6) true (581082018142303/866263750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 6 true
              [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3])] ((581082018142303/866263750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (558181/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((558181/1000000))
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
    cap_seed hs (0,3,4) true (52743206361/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52743206361/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((5983173/13805000))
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
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (81401818937/379637500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-81401818937/379637500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10257793639/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10257793639/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (5180129643639/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-5180129643639/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(-1,[35, 16]), (-1,[13, 56]), (1,[36, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 0 4 2 5 7 9
def clause : Clause := [[(-1,[257, 49]), (1,[579, 24]), (-1,[279, 45]), (-1,[259, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 9 3 4 1 6
def clause : Clause := [[(-1,[134, 69]), (1,[146, 39]), (-1,[136, 49]), (-1,[346, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 2 5 0 3 1 7
def clause : Clause := [[(-1,[13, 257]), (-1,[137, 25]), (-1,[17, 235]), (1,[37, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (1,[147, 25]), (-1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (1,[469, 13]), (-1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.supportPent (1,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.supportPent (0,7,4,5,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.supportPent (4,8,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (2,5,6) 7
def clause : Clause := [[(1,[256]), (-1,[257]), (-1,[567]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (-1,[125, 47]), (1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 5 0 4 7 9
def clause : Clause := [[(-1,[47, 259]), (1,[479, 25]), (-1,[79, 245]), (-1,[49, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,7,4,5,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    signed_clause hs C32.terms (by simpa [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 59, 57], ⟨156, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [68, 58, 67, 60, 9], ⟨36, true, (13209/125000)⟩⟩, ⟨.polynomial 2, [76, 36, 69, 51, 15], ⟨235, true, (23489/250000)⟩⟩, ⟨.polynomial 3, [70, 30, 61, 44, 14], ⟨359, true, (113411/1000000)⟩⟩, ⟨.polynomial 4, [41, 24, 37, 28, 3], ⟨139, true, (104071/1000000)⟩⟩, ⟨.polynomial 5, [50, 65, 47, 70, 49, 67, 23], ⟨579, true, (97153/1000000)⟩⟩, ⟨.polynomial 6, [46, 59, 39, 66, 45, 61, 18], ⟨146, true, (55147/500000)⟩⟩, ⟨.polynomial 7, [44, 60, 40, 65, 43, 62, 19], ⟨156, true, (55147/500000)⟩⟩]
def state0 : List Endpoint := [⟨156, true, (55147/500000)⟩, ⟨146, true, (55147/500000)⟩, ⟨579, true, (97153/1000000)⟩, ⟨139, true, (104071/1000000)⟩, ⟨359, true, (113411/1000000)⟩, ⟨235, true, (23489/250000)⟩, ⟨36, true, (13209/125000)⟩, ⟨156, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [74, 53, 40, 80, 64, 5, 11], ⟨37, true, (93059/1000000)⟩⟩, ⟨.polynomial 9, [73, 54, 65, 57, 71, 55, 26], ⟨147, true, (140699/1000000)⟩⟩, ⟨.polynomial 10, [73, 5, 63, 50, 70, 43, 24], ⟨469, true, (3613/31250)⟩⟩, ⟨.polynomial 11, [70, 6, 64, 48, 69, 44, 25], ⟨569, true, (3613/31250)⟩⟩, ⟨.polynomial 12, [75, 69, 5], ⟨14, true, (148147/500000)⟩⟩, ⟨.polynomial 13, [76, 66, 2], ⟨49, true, (18851/62500)⟩⟩, ⟨.polynomial 14, [73, 71, 6], ⟨15, true, (148147/500000)⟩⟩, ⟨.polynomial 15, [74, 68, 3], ⟨59, true, (18851/62500)⟩⟩]
def state1 : List Endpoint := [⟨59, true, (18851/62500)⟩, ⟨15, true, (148147/500000)⟩, ⟨49, true, (18851/62500)⟩, ⟨14, true, (148147/500000)⟩, ⟨569, true, (3613/31250)⟩, ⟨469, true, (3613/31250)⟩, ⟨147, true, (140699/1000000)⟩, ⟨37, true, (93059/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [61, 58, 10], ⟨259, true, (283153/1000000)⟩⟩, ⟨.polynomial 17, [73, 33], ⟨127, true, (80399/500000)⟩⟩, ⟨.polynomial 18, [74, 26], ⟨57, true, (49501/500000)⟩⟩, ⟨.polynomial 19, [44, 23], ⟨248, true, (12007/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [38, 67, 82, 90, 4, 3, 47], ⟨579, true, (146747/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,1, false⟩, [38, 66, 2, 91, 37, 29], ⟨17, false, (134631/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [39, 67, 3, 92, 90, 72, 63], ⟨347, true, (24541/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [40, 68, 4, 93, 84, 3, 51], ⟨478, true, (29627/250000)⟩⟩]
def state2 : List Endpoint := [⟨478, true, (29627/250000)⟩, ⟨347, true, (24541/200000)⟩, ⟨17, false, (134631/250000)⟩, ⟨579, true, (146747/1000000)⟩, ⟨248, true, (12007/125000)⟩, ⟨57, true, (49501/500000)⟩, ⟨127, true, (80399/500000)⟩, ⟨259, true, (283153/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [39, 1, 86, 15, 9, 61, 54], ⟨157, true, (91851/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [39, 58, 82, 23, 90, 66, 55], ⟨456, true, (25809/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [40, 59, 83, 24, 12, 64, 52], ⟨469, true, (27901/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [41, 60, 84, 25, 11, 23, 51], ⟨569, true, (15659/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,8, false⟩, [38, 21, 85, 91, 37, 29], ⟨468, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,6, false⟩, [38, 5, 81, 91, 88, 3, 52], ⟨567, true, (15053/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [38, 22, 87, 89, 92, 59, 20], ⟨467, true, (99721/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,5, true⟩, [37, 3, 84, 90, 48, 33], ⟨256, false, (39683/62500)⟩⟩]
def state3 : List Endpoint := [⟨256, false, (39683/62500)⟩, ⟨467, true, (99721/1000000)⟩, ⟨567, true, (15053/125000)⟩, ⟨468, false, (659989/1000000)⟩, ⟨569, true, (15659/125000)⟩, ⟨469, true, (27901/200000)⟩, ⟨456, true, (25809/200000)⟩, ⟨157, true, (91851/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨256, false, (39683/62500)⟩, ⟨467, true, (99721/1000000)⟩, ⟨567, true, (15053/125000)⟩, ⟨468, false, (659989/1000000)⟩, ⟨569, true, (15659/125000)⟩, ⟨469, true, (27901/200000)⟩, ⟨456, true, (25809/200000)⟩, ⟨157, true, (91851/500000)⟩, ⟨17, false, (134631/250000)⟩, ⟨579, true, (146747/1000000)⟩, ⟨248, true, (12007/125000)⟩, ⟨127, true, (80399/500000)⟩, ⟨59, true, (18851/62500)⟩, ⟨14, true, (148147/500000)⟩, ⟨589, false, (43898356731/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨246, false, (581082018142303/866263750000000)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 14, 16, 19, 32, 34, 35, 36, 37, 38, 39, 40, 44, 48, 49, 50, 51, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 65, 67, 69, 72, 73, 74, 75, 77, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 91, 94, 95, 101, 103, 105] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 5,8, false⟩, [19, 4, 50, 55, 20, 14], ⟨568, false, (45479/62500)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [9, 28, 52, 55, 13, 30, 10], ⟨569, true, (34577/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [18, 9, 13, 46, 49, 43, 42], ⟨347, true, (68503/500000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [3, 5, 46, 47, 13, 36, 33], ⟨478, true, (120823/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [7, 30, 0, 5, 64, 63, 62], ⟨27, true, (119209/1000000)⟩⟩, ⟨.polynomial 20, [0, 61, 50], ⟨24, true, (305209/1000000)⟩⟩, ⟨.polynomial 21, [63, 56, 11], ⟨49, true, (65101/200000)⟩⟩, ⟨.polynomial 22, [62, 57, 5], ⟨59, true, (81077/250000)⟩⟩]
def state4 : List Endpoint := [⟨59, true, (81077/250000)⟩, ⟨49, true, (65101/200000)⟩, ⟨24, true, (305209/1000000)⟩, ⟨27, true, (119209/1000000)⟩, ⟨478, true, (120823/1000000)⟩, ⟨347, true, (68503/500000)⟩, ⟨569, true, (34577/250000)⟩, ⟨568, false, (45479/62500)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 23, [52, 19, 15], ⟨125, true, (7/16)⟩⟩, ⟨.polynomial 24, [53, 52, 11], ⟨256, true, (38303/125000)⟩⟩, ⟨.polynomial 25, [54, 52, 19], ⟨259, true, (332747/1000000)⟩⟩, ⟨.polynomial 26, [8, 47, 12], ⟨346, true, (329727/1000000)⟩⟩, ⟨.polynomial 27, [50, 48, 14], ⟨356, true, (38303/125000)⟩⟩, ⟨.polynomial 28, [14, 9, 39], ⟨468, true, (39193/125000)⟩⟩, ⟨.polynomial 29, [60, 67, 49, 9, 5, 70, 32], ⟨57, true, (114361/1000000)⟩⟩, ⟨.polynomial 6, [55, 65, 52, 8, 3, 67, 37], ⟨146, true, (30267/250000)⟩⟩]
def state5 : List Endpoint := [⟨146, true, (30267/250000)⟩, ⟨57, true, (114361/1000000)⟩, ⟨468, true, (39193/125000)⟩, ⟨356, true, (38303/125000)⟩, ⟨346, true, (329727/1000000)⟩, ⟨259, true, (332747/1000000)⟩, ⟨256, true, (38303/125000)⟩, ⟨125, true, (7/16)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 7, [55, 66, 53, 8, 3, 68, 38], ⟨156, true, (118353/1000000)⟩⟩, ⟨.polynomial 9, [30, 61, 70, 63, 73, 8, 41], ⟨147, true, (163869/1000000)⟩⟩, ⟨.polynomial 30, [74, 7, 66, 64, 11, 62, 42], ⟨479, true, (153687/1000000)⟩⟩, ⟨.polynomial 12, [76, 73, 3], ⟨14, true, (76767/250000)⟩⟩, ⟨.polynomial 14, [75, 74, 3], ⟨15, true, (304353/1000000)⟩⟩, ⟨.polynomial 19, [7, 38], ⟨248, true, (2159/20000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [47, 67, 78, 17, 1, 13, 57], ⟨157, true, (190201/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [48, 68, 79, 18, 78, 13, 29], ⟨567, true, (127993/1000000)⟩⟩]
def state6 : List Endpoint := [⟨567, true, (127993/1000000)⟩, ⟨157, true, (190201/1000000)⟩, ⟨248, true, (2159/20000)⟩, ⟨15, true, (304353/1000000)⟩, ⟨14, true, (76767/250000)⟩, ⟨479, true, (153687/1000000)⟩, ⟨147, true, (163869/1000000)⟩, ⟨156, true, (118353/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [49, 69, 80, 19, 16, 13, 56], ⟨579, true, (15649/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,1, false⟩, [49, 69, 10, 20, 48, 46], ⟨17, false, (533481/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [47, 9, 80, 81, 82, 60, 8], ⟨467, true, (51493/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,5, true⟩, [46, 25, 77, 82, 51, 42], ⟨256, false, (158421/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,9, false⟩, [2, 55, 79, 82, 21, 59, 9], ⟨469, true, (144111/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [3, 56, 80, 83, 21, 58, 4], ⟨569, true, (144391/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [2, 6, 73, 74, 8, 63, 16], ⟨478, true, (64193/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [34, 57, 0, 4, 25, 90, 89], ⟨27, true, (61451/500000)⟩⟩]
def state7 : List Endpoint := [⟨27, true, (61451/500000)⟩, ⟨478, true, (64193/500000)⟩, ⟨569, true, (144391/1000000)⟩, ⟨469, true, (144111/1000000)⟩, ⟨256, false, (158421/250000)⟩, ⟨467, true, (51493/500000)⟩, ⟨17, false, (533481/1000000)⟩, ⟨579, true, (15649/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨27, true, (61451/500000)⟩, ⟨478, true, (64193/500000)⟩, ⟨569, true, (144391/1000000)⟩, ⟨469, true, (144111/1000000)⟩, ⟨467, true, (51493/500000)⟩, ⟨579, true, (15649/100000)⟩, ⟨567, true, (127993/1000000)⟩, ⟨157, true, (190201/1000000)⟩, ⟨14, true, (76767/250000)⟩, ⟨347, true, (68503/500000)⟩, ⟨568, false, (45479/62500)⟩, ⟨456, true, (25809/200000)⟩, ⟨127, true, (80399/500000)⟩, ⟨259, false, (189/251)⟩, ⟨246, false, (581082018142303/866263750000000)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 5, 7, 8, 9, 12, 29, 31, 38, 43, 47, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 21, [50, 43, 3], ⟨49, true, (330111/1000000)⟩⟩, ⟨.polynomial 22, [49, 44, 3], ⟨59, true, (330391/1000000)⟩⟩, ⟨.polynomial 23, [40, 14, 9], ⟨125, true, (443999/1000000)⟩⟩, ⟨.polynomial 24, [41, 40, 9], ⟨256, true, (313993/1000000)⟩⟩, ⟨.polynomial 25, [42, 40, 9], ⟨259, true, (34249/100000)⟩⟩, ⟨.polynomial 26, [14, 36, 9], ⟨346, true, (5203/15625)⟩⟩, ⟨.polynomial 27, [39, 37, 12], ⟨356, true, (313993/1000000)⟩⟩, ⟨.polynomial 28, [11, 8, 29], ⟨468, true, (81093/250000)⟩⟩]
def state8 : List Endpoint := [⟨468, true, (81093/250000)⟩, ⟨356, true, (313993/1000000)⟩, ⟨346, true, (5203/15625)⟩, ⟨259, true, (34249/100000)⟩, ⟨256, true, (313993/1000000)⟩, ⟨125, true, (443999/1000000)⟩, ⟨59, true, (330391/1000000)⟩, ⟨49, true, (330111/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 29, [48, 54, 38, 8, 5, 57, 23], ⟨57, true, (115571/1000000)⟩⟩, ⟨.polynomial 6, [44, 52, 41, 8, 3, 54, 27], ⟨146, true, (6097/50000)⟩⟩, ⟨.polynomial 7, [44, 53, 42, 8, 3, 55, 28], ⟨156, true, (59933/500000)⟩⟩, ⟨.polynomial 9, [19, 49, 57, 51, 60, 8, 31], ⟨147, true, (166197/1000000)⟩⟩, ⟨.polynomial 30, [61, 7, 53, 52, 11, 50, 32], ⟨479, true, (155621/1000000)⟩⟩, ⟨.polynomial 31, [13, 4, 51], ⟨25, true, (331473/1000000)⟩⟩, ⟨.polynomial 12, [64, 61, 4], ⟨14, true, (15397/50000)⟩⟩, ⟨.polynomial 14, [63, 62, 4], ⟨15, true, (152933/500000)⟩⟩]
def state9 : List Endpoint := [⟨15, true, (152933/500000)⟩, ⟨14, true, (15397/50000)⟩, ⟨25, true, (331473/1000000)⟩, ⟨479, true, (155621/1000000)⟩, ⟨147, true, (166197/1000000)⟩, ⟨156, true, (59933/500000)⟩, ⟨146, true, (6097/50000)⟩, ⟨57, true, (115571/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 19, [8, 30], ⟨248, true, (55839/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [38, 56, 66, 17, 1, 14, 47], ⟨157, true, (191281/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [39, 57, 67, 18, 66, 14, 29], ⟨567, true, (64603/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [40, 58, 68, 19, 17, 14, 46], ⟨579, true, (158623/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,1, false⟩, [40, 58, 11, 20, 39, 37], ⟨17, false, (133271/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [38, 10, 68, 69, 70, 50, 9], ⟨467, true, (51657/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,5, true⟩, [38, 24, 65, 70, 42, 35], ⟨256, false, (39569/62500)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,9, false⟩, [2, 46, 67, 70, 22, 49, 10], ⟨469, true, (14529/100000)⟩⟩]
def state10 : List Endpoint := [⟨469, true, (14529/100000)⟩, ⟨256, false, (39569/62500)⟩, ⟨467, true, (51657/500000)⟩, ⟨17, false, (133271/250000)⟩, ⟨579, true, (158623/1000000)⟩, ⟨567, true, (64603/500000)⟩, ⟨157, true, (191281/1000000)⟩, ⟨248, true, (55839/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [3, 47, 68, 71, 22, 49, 4], ⟨569, true, (72931/500000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [2, 6, 62, 63, 8, 53, 17], ⟨478, true, (130799/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [36, 48, 50, 7, 12, 78, 77], ⟨27, true, (61739/500000)⟩⟩, ⟨.polynomial 21, [77, 70, 3], ⟨49, true, (33129/100000)⟩⟩, ⟨.polynomial 22, [76, 71, 3], ⟨59, true, (165931/500000)⟩⟩, ⟨.polynomial 23, [67, 41, 11], ⟨125, true, (445079/1000000)⟩⟩, ⟨.polynomial 24, [68, 67, 11], ⟨256, true, (157603/500000)⟩⟩, ⟨.polynomial 25, [69, 67, 11], ⟨259, true, (344623/1000000)⟩⟩]
def state11 : List Endpoint := [⟨259, true, (344623/1000000)⟩, ⟨256, true, (157603/500000)⟩, ⟨125, true, (445079/1000000)⟩, ⟨59, true, (165931/500000)⟩, ⟨49, true, (33129/100000)⟩, ⟨27, true, (61739/500000)⟩, ⟨478, true, (130799/1000000)⟩, ⟨569, true, (72931/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 26, [41, 63, 10], ⟨346, true, (8333/25000)⟩⟩, ⟨.polynomial 27, [66, 64, 14], ⟨356, true, (157603/500000)⟩⟩, ⟨.polynomial 28, [12, 8, 56], ⟨468, true, (327113/1000000)⟩⟩, ⟨.polynomial 29, [75, 81, 65, 8, 5, 84, 50], ⟨57, true, (115767/1000000)⟩⟩, ⟨.polynomial 6, [71, 79, 68, 8, 3, 81, 54], ⟨146, true, (122107/1000000)⟩⟩, ⟨.polynomial 7, [71, 80, 69, 8, 3, 82, 55], ⟨156, true, (120163/1000000)⟩⟩, ⟨.polynomial 9, [23, 76, 84, 78, 87, 8, 58], ⟨147, true, (8323/50000)⟩⟩, ⟨.polynomial 30, [88, 7, 80, 79, 11, 77, 59], ⟨479, true, (39017/250000)⟩⟩]
def state12 : List Endpoint := [⟨479, true, (39017/250000)⟩, ⟨147, true, (8323/50000)⟩, ⟨156, true, (120163/1000000)⟩, ⟨146, true, (122107/1000000)⟩, ⟨57, true, (115767/1000000)⟩, ⟨468, true, (327113/1000000)⟩, ⟨356, true, (157603/500000)⟩, ⟨346, true, (8333/25000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨479, true, (39017/250000)⟩, ⟨147, true, (8323/50000)⟩, ⟨156, true, (120163/1000000)⟩, ⟨146, true, (122107/1000000)⟩, ⟨57, true, (115767/1000000)⟩, ⟨468, true, (327113/1000000)⟩, ⟨259, true, (344623/1000000)⟩, ⟨256, true, (157603/500000)⟩, ⟨125, true, (445079/1000000)⟩, ⟨59, true, (165931/500000)⟩, ⟨49, true, (33129/100000)⟩, ⟨27, true, (61739/500000)⟩, ⟨569, true, (72931/500000)⟩, ⟨347, true, (68503/500000)⟩, ⟨568, false, (45479/62500)⟩, ⟨456, true, (25809/200000)⟩, ⟨127, true, (80399/500000)⟩, ⟨259, false, (189/251)⟩, ⟨246, false, (581082018142303/866263750000000)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 15, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 31, [11, 4, 42], ⟨25, true, (66449/200000)⟩⟩, ⟨.polynomial 12, [55, 52, 4], ⟨14, true, (308107/1000000)⟩⟩, ⟨.polynomial 14, [54, 53, 4], ⟨15, true, (306163/1000000)⟩⟩, ⟨.polynomial 19, [8, 21], ⟨248, true, (112621/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [29, 47, 57, 15, 1, 12, 38], ⟨157, true, (191467/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [30, 48, 58, 16, 57, 12, 20], ⟨567, true, (129399/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [31, 49, 59, 17, 15, 12, 37], ⟨579, true, (39777/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,1, false⟩, [31, 49, 11, 18, 30, 28], ⟨17, false, (533019/1000000)⟩⟩]
def state13 : List Endpoint := [⟨17, false, (533019/1000000)⟩, ⟨579, true, (39777/250000)⟩, ⟨567, true, (129399/1000000)⟩, ⟨157, true, (191467/1000000)⟩, ⟨248, true, (112621/1000000)⟩, ⟨15, true, (306163/1000000)⟩, ⟨14, true, (308107/1000000)⟩, ⟨25, true, (66449/200000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [29, 10, 59, 60, 61, 41, 9], ⟨467, true, (103351/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,5, true⟩, [29, 21, 56, 61, 33, 26], ⟨256, false, (632963/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,9, false⟩, [2, 37, 58, 61, 20, 40, 10], ⟨469, true, (7279/50000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [3, 38, 59, 62, 20, 40, 4], ⟨569, true, (14621/100000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [2, 6, 53, 54, 8, 44, 17], ⟨478, true, (8213/62500)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [27, 39, 41, 7, 12, 69, 68], ⟨27, true, (123577/1000000)⟩⟩, ⟨.polynomial 21, [68, 61, 3], ⟨49, true, (16579/50000)⟩⟩, ⟨.polynomial 22, [67, 62, 3], ⟨59, true, (33221/100000)⟩⟩]
def state14 : List Endpoint := [⟨59, true, (33221/100000)⟩, ⟨49, true, (16579/50000)⟩, ⟨27, true, (123577/1000000)⟩, ⟨478, true, (8213/62500)⟩, ⟨569, true, (14621/100000)⟩, ⟨469, true, (7279/50000)⟩, ⟨256, false, (632963/1000000)⟩, ⟨467, true, (103351/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 23, [58, 32, 11], ⟨125, true, (89053/200000)⟩⟩, ⟨.polynomial 24, [59, 58, 11], ⟨256, true, (315399/1000000)⟩⟩, ⟨.polynomial 25, [60, 58, 11], ⟨259, true, (86277/250000)⟩⟩, ⟨.polynomial 26, [32, 54, 10], ⟨346, true, (333357/1000000)⟩⟩, ⟨.polynomial 27, [57, 55, 14], ⟨356, true, (315399/1000000)⟩⟩, ⟨.polynomial 28, [12, 8, 47], ⟨468, true, (327759/1000000)⟩⟩, ⟨.polynomial 29, [66, 72, 56, 8, 5, 75, 41], ⟨57, true, (115801/1000000)⟩⟩, ⟨.polynomial 6, [62, 70, 59, 8, 3, 72, 45], ⟨146, true, (122143/1000000)⟩⟩]
def state15 : List Endpoint := [⟨146, true, (122143/1000000)⟩, ⟨57, true, (115801/1000000)⟩, ⟨468, true, (327759/1000000)⟩, ⟨356, true, (315399/1000000)⟩, ⟨346, true, (333357/1000000)⟩, ⟨259, true, (86277/250000)⟩, ⟨256, true, (315399/1000000)⟩, ⟨125, true, (89053/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 7, [62, 71, 60, 8, 3, 73, 46], ⟨156, true, (120223/1000000)⟩⟩, ⟨.polynomial 9, [23, 67, 75, 69, 78, 8, 49], ⟨147, true, (41627/250000)⟩⟩, ⟨.polynomial 30, [79, 7, 71, 70, 11, 68, 50], ⟨479, true, (39043/250000)⟩⟩, ⟨.polynomial 31, [13, 4, 69], ⟨25, true, (166189/500000)⟩⟩, ⟨.polynomial 12, [82, 79, 4], ⟨14, true, (308143/1000000)⟩⟩, ⟨.polynomial 14, [81, 80, 4], ⟨15, true, (306223/1000000)⟩⟩, ⟨.polynomial 19, [8, 48], ⟨248, true, (28211/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [56, 74, 84, 17, 1, 14, 65], ⟨157, true, (383/2000)⟩⟩]
def state16 : List Endpoint := [⟨157, true, (383/2000)⟩, ⟨248, true, (28211/250000)⟩, ⟨15, true, (306223/1000000)⟩, ⟨14, true, (308143/1000000)⟩, ⟨25, true, (166189/500000)⟩, ⟨479, true, (39043/250000)⟩, ⟨147, true, (41627/250000)⟩, ⟨156, true, (120223/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [57, 75, 85, 18, 84, 14, 47], ⟨567, true, (129431/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [58, 76, 86, 19, 17, 14, 64], ⟨579, true, (159221/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,1, false⟩, [58, 76, 11, 20, 57, 55], ⟨17, false, (33313/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [56, 10, 86, 87, 88, 68, 9], ⟨467, true, (51679/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,5, true⟩, [56, 24, 83, 88, 60, 53], ⟨256, false, (63293/100000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,9, false⟩, [2, 64, 85, 88, 22, 67, 10], ⟨469, true, (2913/20000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [3, 65, 86, 89, 22, 67, 4], ⟨569, true, (36573/250000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [2, 6, 80, 81, 8, 71, 17], ⟨478, true, (4111/31250)⟩⟩]
def state17 : List Endpoint := [⟨478, true, (4111/31250)⟩, ⟨569, true, (36573/250000)⟩, ⟨469, true, (2913/20000)⟩, ⟨256, false, (63293/100000)⟩, ⟨467, true, (51679/500000)⟩, ⟨17, false, (33313/62500)⟩, ⟨579, true, (159221/1000000)⟩, ⟨567, true, (129431/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨478, true, (4111/31250)⟩, ⟨569, true, (36573/250000)⟩, ⟨469, true, (2913/20000)⟩, ⟨467, true, (51679/500000)⟩, ⟨579, true, (159221/1000000)⟩, ⟨567, true, (129431/1000000)⟩, ⟨157, true, (383/2000)⟩, ⟨14, true, (308143/1000000)⟩, ⟨25, true, (166189/500000)⟩, ⟨347, true, (68503/500000)⟩, ⟨568, false, (45479/62500)⟩, ⟨456, true, (25809/200000)⟩, ⟨127, true, (80399/500000)⟩, ⟨259, false, (189/251)⟩, ⟨246, false, (581082018142303/866263750000000)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 4, 6, 7, 8, 11, 12, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [10, 22, 24, 5, 8, 52, 51], ⟨27, true, (61797/500000)⟩⟩, ⟨.polynomial 21, [51, 44, 3], ⟨49, true, (6633/20000)⟩⟩, ⟨.polynomial 22, [50, 45, 3], ⟨59, true, (83073/250000)⟩⟩, ⟨.polynomial 23, [41, 15, 9], ⟨125, true, (222649/500000)⟩⟩, ⟨.polynomial 24, [42, 41, 9], ⟨256, true, (315431/1000000)⟩⟩, ⟨.polynomial 25, [43, 41, 9], ⟨259, true, (345221/1000000)⟩⟩, ⟨.polynomial 27, [39, 37, 11], ⟨356, true, (315431/1000000)⟩⟩, ⟨.polynomial 28, [10, 7, 29], ⟨468, true, (32791/100000)⟩⟩]
def state18 : List Endpoint := [⟨468, true, (32791/100000)⟩, ⟨356, true, (315431/1000000)⟩, ⟨259, true, (345221/1000000)⟩, ⟨256, true, (315431/1000000)⟩, ⟨125, true, (222649/500000)⟩, ⟨59, true, (83073/250000)⟩, ⟨49, true, (6633/20000)⟩, ⟨27, true, (61797/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 29, [48, 54, 38, 7, 4, 57, 23], ⟨57, true, (115807/1000000)⟩⟩, ⟨.polynomial 7, [43, 52, 41, 6, 2, 54, 27], ⟨156, true, (30059/250000)⟩⟩, ⟨.polynomial 9, [17, 48, 56, 50, 59, 6, 30], ⟨147, true, (166517/1000000)⟩⟩, ⟨.polynomial 30, [60, 5, 52, 51, 9, 49, 31], ⟨479, true, (156197/1000000)⟩⟩, ⟨.polynomial 31, [11, 3, 50], ⟨25, true, (332401/1000000)⟩⟩, ⟨.polynomial 14, [61, 60, 3], ⟨15, true, (76559/250000)⟩⟩, ⟨.polynomial 19, [6, 28], ⟨248, true, (1764/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [36, 54, 64, 14, 1, 11, 45], ⟨157, true, (95753/500000)⟩⟩]
def state19 : List Endpoint := [⟨157, true, (95753/500000)⟩, ⟨248, true, (1764/15625)⟩, ⟨15, true, (76559/250000)⟩, ⟨25, true, (332401/1000000)⟩, ⟨479, true, (156197/1000000)⟩, ⟨147, true, (166517/1000000)⟩, ⟨156, true, (30059/250000)⟩, ⟨57, true, (115807/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [37, 55, 65, 15, 64, 11, 27], ⟨567, true, (32359/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [38, 56, 66, 16, 14, 11, 44], ⟨579, true, (159247/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,1, false⟩, [38, 56, 9, 17, 37, 35], ⟨17, false, (266503/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [36, 9, 66, 67, 68, 48, 8], ⟨467, true, (103359/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,5, true⟩, [36, 21, 63, 68, 40, 33], ⟨256, false, (316461/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,9, false⟩, [2, 44, 65, 68, 19, 47, 9], ⟨469, true, (72833/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [3, 45, 66, 69, 19, 47, 4], ⟨569, true, (146311/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [2, 6, 60, 61, 8, 51, 15], ⟨478, true, (26317/200000)⟩⟩]
def state20 : List Endpoint := [⟨478, true, (26317/200000)⟩, ⟨569, true, (146311/1000000)⟩, ⟨469, true, (72833/500000)⟩, ⟨256, false, (316461/500000)⟩, ⟨467, true, (103359/1000000)⟩, ⟨17, false, (266503/500000)⟩, ⟨579, true, (159247/1000000)⟩, ⟨567, true, (32359/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [34, 46, 48, 7, 11, 76, 75], ⟨27, true, (30899/250000)⟩⟩, ⟨.polynomial 21, [75, 68, 3], ⟨49, true, (165833/500000)⟩⟩, ⟨.polynomial 22, [74, 69, 3], ⟨59, true, (332311/1000000)⟩⟩, ⟨.polynomial 23, [65, 39, 11], ⟨125, true, (55663/125000)⟩⟩, ⟨.polynomial 24, [66, 65, 11], ⟨256, true, (78859/250000)⟩⟩, ⟨.polynomial 25, [67, 65, 11], ⟨259, true, (345247/1000000)⟩⟩, ⟨.polynomial 26, [39, 61, 10], ⟨346, true, (66673/200000)⟩⟩, ⟨.polynomial 27, [64, 62, 14], ⟨356, true, (78859/250000)⟩⟩]
def state21 : List Endpoint := [⟨356, true, (78859/250000)⟩, ⟨346, true, (66673/200000)⟩, ⟨259, true, (345247/1000000)⟩, ⟨256, true, (78859/250000)⟩, ⟨125, true, (55663/125000)⟩, ⟨59, true, (332311/1000000)⟩, ⟨49, true, (165833/500000)⟩, ⟨27, true, (30899/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨356, true, (78859/250000)⟩, ⟨346, true, (66673/200000)⟩, ⟨259, true, (345247/1000000)⟩, ⟨256, true, (78859/250000)⟩, ⟨125, true, (55663/125000)⟩, ⟨59, true, (332311/1000000)⟩, ⟨49, true, (165833/500000)⟩, ⟨27, true, (30899/250000)⟩, ⟨478, true, (26317/200000)⟩, ⟨569, true, (146311/1000000)⟩, ⟨467, true, (103359/1000000)⟩, ⟨17, false, (266503/500000)⟩, ⟨568, false, (45479/62500)⟩, ⟨456, true, (25809/200000)⟩, ⟨127, true, (80399/500000)⟩, ⟨259, false, (189/251)⟩, ⟨246, false, (581082018142303/866263750000000)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 42, 43, 44, 45, 46, 47, 48, 50, 52, 53, 54, 55, 56, 57, 59, 60, 62, 64, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 28, [10, 8, 22], ⟨468, true, (40993/125000)⟩⟩, ⟨.polynomial 29, [37, 42, 29, 8, 5, 45, 18], ⟨57, true, (3619/31250)⟩⟩, ⟨.polynomial 6, [33, 40, 31, 8, 3, 42, 21], ⟨146, true, (61077/500000)⟩⟩, ⟨.polynomial 7, [33, 41, 32, 8, 3, 43, 22], ⟨156, true, (120239/1000000)⟩⟩, ⟨.polynomial 31, [11, 2, 38], ⟨25, true, (83101/250000)⟩⟩, ⟨.polynomial 12, [50, 47, 2], ⟨14, true, (154077/500000)⟩⟩, ⟨.polynomial 14, [49, 48, 2], ⟨15, true, (306239/1000000)⟩⟩, ⟨.polynomial 19, [6, 23], ⟨248, true, (112907/1000000)⟩⟩]
def state22 : List Endpoint := [⟨248, true, (112907/1000000)⟩, ⟨15, true, (306239/1000000)⟩, ⟨14, true, (154077/500000)⟩, ⟨25, true, (83101/250000)⟩, ⟨156, true, (120239/1000000)⟩, ⟨146, true, (61077/500000)⟩, ⟨57, true, (3619/31250)⟩, ⟨468, true, (40993/125000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 32, [1], ⟨13, true, (306239/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [30, 44, 53, 16, 2, 13, 37], ⟨157, true, (191507/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [31, 45, 54, 17, 53, 13, 23], ⟨567, true, (129437/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [32, 46, 55, 18, 16, 13, 37], ⟨579, true, (159253/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,5, true⟩, [30, 21, 50, 55, 32, 27], ⟨256, false, (15823/25000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [24, 36, 52, 55, 18, 38, 1], ⟨569, true, (29263/200000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [1, 3, 47, 48, 6, 41, 13], ⟨478, true, (131593/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [27, 37, 39, 4, 10, 62, 61], ⟨27, true, (123597/1000000)⟩⟩]
def state23 : List Endpoint := [⟨27, true, (123597/1000000)⟩, ⟨478, true, (131593/1000000)⟩, ⟨569, true, (29263/200000)⟩, ⟨256, false, (15823/25000)⟩, ⟨579, true, (159253/1000000)⟩, ⟨567, true, (129437/1000000)⟩, ⟨157, true, (191507/1000000)⟩, ⟨13, true, (306239/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 22, [59, 54, 2], ⟨59, true, (66463/200000)⟩⟩, ⟨.polynomial 23, [51, 31, 7], ⟨125, true, (89061/200000)⟩⟩, ⟨.polynomial 25, [52, 50, 6], ⟨259, true, (345253/1000000)⟩⟩, ⟨.polynomial 28, [29, 4, 41], ⟨468, true, (20497/62500)⟩⟩, ⟨.polynomial 19, [0, 36], ⟨248, true, (11291/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [42, 56, 65, 5, 14, 3, 49], ⟨157, true, (47877/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [43, 57, 66, 6, 5, 3, 48], ⟨579, true, (79627/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [34, 46, 62, 65, 6, 48, 0], ⟨569, true, (36579/250000)⟩⟩]
def state24 : List Endpoint := [⟨569, true, (36579/250000)⟩, ⟨579, true, (79627/500000)⟩, ⟨157, true, (47877/250000)⟩, ⟨248, true, (11291/100000)⟩, ⟨468, true, (20497/62500)⟩, ⟨259, true, (345253/1000000)⟩, ⟨125, true, (89061/200000)⟩, ⟨59, true, (66463/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨569, true, (36579/250000)⟩, ⟨157, true, (47877/250000)⟩, ⟨248, true, (11291/100000)⟩, ⟨468, true, (20497/62500)⟩, ⟨256, false, (15823/25000)⟩, ⟨567, true, (129437/1000000)⟩, ⟨13, true, (306239/1000000)⟩, ⟨14, true, (154077/500000)⟩, ⟨467, true, (103359/1000000)⟩, ⟨127, true, (80399/500000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 2, 3, 4, 11, 13, 15, 18, 34, 38, 44, 46, 49, 51, 57, 58, 60, 61, 62, 63, 65, 67, 68] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [4, 5, 14, 15, 2, 13, 3], ⟨478, true, (26319/200000)⟩⟩, ⟨.polynomial 33, [23, 18, 0], ⟨48, true, (63519/200000)⟩⟩, ⟨.polynomial 22, [23, 20, 2], ⟨59, true, (83079/250000)⟩⟩, ⟨.polynomial 23, [18, 12, 4], ⟨125, true, (222653/500000)⟩⟩, ⟨.polynomial 28, [12, 3, 15], ⟨468, true, (163977/500000)⟩⟩, ⟨.polynomial 9, [12, 20, 25, 21, 27, 1, 15], ⟨147, true, (4163/25000)⟩⟩]
def state25 : List Endpoint := [⟨147, true, (4163/25000)⟩, ⟨468, true, (163977/500000)⟩, ⟨125, true, (222653/500000)⟩, ⟨59, true, (83079/250000)⟩, ⟨48, true, (63519/200000)⟩, ⟨478, true, (26319/200000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-306239/1000000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-83079/250000),[])]
def factor2 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-163977/500000),[])]
def factor3 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-26319/200000),[])]
def factor4 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-4163/25000),[])]
def factor5 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
namespace CoordinateRelation10
def rel : Relation := Relation.quad (0,5,9,1) [6] false
end CoordinateRelation10
def factor10 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
def factor11 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-63519/200000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-103359/1000000),[])]
def factor15 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state25, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (306239/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((306239/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (83079/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((83079/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (163977/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((163977/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (26319/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((26319/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (4163/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((4163/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation10.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation10.rel.index facts true).getD [] = (CoordinateRelation10.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation10.rel.terms) hs (by decide +kernel) hr
    unfold factor10
    norm_num [CoordinateRelation10.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨48, true, (63519/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((63519/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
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
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (103359/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((103359/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(232729/500000)), ((31/251),(31657/55000)), ((529671/1000000),(220/251)), ((430763/1000000),(220/251)), ((529671/1000000),(220/251)), ((22613/40000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(678861/1000000)), ((146349/500000),(16307/25000)), ((702049/1000000),1), ((31/251),(502329/1000000)), ((31/251),(62169/125000)), ((732679/1000000),1)]

def box0 : Box := [((31/251),(8236/15625)), ((31/251),(31657/55000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((62831/125000),(220/251)), ((529671/1000000),(220/251)), ((31/251),(110777/200000)), ((112851/500000),(161721/250000)), ((370523/1000000),(218303/250000)), ((19697/125000),(28399/40000)), ((702049/1000000),1), ((31/251),(502329/1000000)), ((31/251),(62169/125000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(8236/15625)⟩, ⟨1,4,true,(62831/125000)⟩, ⟨1,12,false,(62169/125000)⟩, ⟨2,11,false,(502329/1000000)⟩, ⟨3,8,false,(218303/250000)⟩, ⟨4,9,false,(28399/40000)⟩, ⟨5,9,true,(19697/125000)⟩, ⟨6,7,true,(112851/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsR.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(232729/500000)), ((31/251),(31657/55000)), ((529671/1000000),(220/251)), ((430763/1000000),(220/251)), ((529671/1000000),(220/251)), ((22613/40000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(348111/500000)), ((19697/125000),(28399/40000)), ((702049/1000000),1), ((31/251),(502329/1000000)), ((31/251),(62169/125000)), ((732679/1000000),1)]
def cutGroup1 : List Cut := [⟨7,0,false,(232729/500000)⟩, ⟨7,6,false,(208637/500000)⟩, ⟨7,7,true,(88279/250000)⟩, ⟨8,8,false,(348111/500000)⟩, ⟨9,5,true,(22613/40000)⟩, ⟨10,4,true,(529671/1000000)⟩, ⟨11,3,true,(430763/1000000)⟩, ⟨12,13,true,(732679/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨5,9,true,(43301/200000)⟩, ⟨13,9,true,(286567/1000000)⟩, ⟨14,9,false,(42437/62500)⟩, ⟨15,9,false,(658631/1000000)⟩, ⟨8,8,false,(170193/250000)⟩, ⟨13,9,true,(146349/500000)⟩, ⟨15,9,false,(16307/25000)⟩, ⟨8,8,false,(678861/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state25, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBFQ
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
  exact coordinate_bounds p hbox hs hstate25


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (5,7,0) false, Bracket.fact (6,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (3,7,5) false, Bracket.fact (7,9,4) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-2640493264017/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((9355824702193/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-81929881/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,6) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((77730306457/6902500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-7118937394019/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-112397/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((423388742873/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-14519696605981/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((222213014773/3137500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,7,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (5,7,0) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (7,9,4) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 4, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 5, .central true, .hull 4, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht9 (by rfl)
  let tb18 := (Bracket.fact (6,9,8) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht17 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb19 := (Bracket.fact (9,2,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨589, false, (43660024701/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨246, false, (581082018142303/866263750000000)⟩, ⟨17, false, (128304729/251000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (6533736989/7875125000)⟩, ⟨38, false, (62470789/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (7963307283303/31375000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (22458587/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (43660024701/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((43660024701/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,6) true (581082018142303/866263750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 true
              [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3])] ((581082018142303/866263750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (128304729/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((128304729/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (6533736989/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((6533736989/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (62470789/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((62470789/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (26010864349/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((26010864349/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((5983173/13805000))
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
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (7963307283303/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-7963307283303/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (22458587/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-22458587/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3545337031073/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3545337031073/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (5489635651/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-5489635651/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(-1,[35, 16]), (-1,[13, 56]), (1,[36, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.six 0 4 2 5 7 9
def clause : Clause := [[(-1,[257, 49]), (1,[579, 24]), (-1,[279, 45]), (-1,[259, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (-1,[135, 47]), (1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 9 3 4 1 6
def clause : Clause := [[(-1,[134, 69]), (1,[146, 39]), (-1,[136, 49]), (-1,[346, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 5 0 3 1 7
def clause : Clause := [[(-1,[13, 257]), (-1,[137, 25]), (-1,[17, 235]), (1,[37, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (1,[147, 25]), (-1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (1,[469, 13]), (-1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.supportPent (1,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.supportPent (4,8,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (2,5,6) 7
def clause : Clause := [[(1,[256]), (-1,[257]), (-1,[567]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 8 0 3 5 6
def clause : Clause := [[(-1,[35, 678]), (1,[356, 78]), (-1,[56, 378]), (-1,[36, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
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
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 62, 60], ⟨156, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [73, 61, 72, 63, 11], ⟨36, true, (2279/20000)⟩⟩, ⟨.polynomial 2, [80, 39, 74, 55, 16], ⟨235, true, (58167/500000)⟩⟩, ⟨.polynomial 3, [43, 25, 39, 29, 2], ⟨139, true, (30543/250000)⟩⟩, ⟨.polynomial 4, [53, 67, 50, 72, 52, 69, 24], ⟨579, true, (98697/1000000)⟩⟩, ⟨.polynomial 5, [41, 66, 27, 77, 1, 67, 15], ⟨369, true, (65583/500000)⟩⟩, ⟨.polynomial 6, [51, 65, 38, 76, 46, 71, 9], ⟨57, true, (54309/500000)⟩⟩, ⟨.polynomial 7, [51, 63, 43, 70, 50, 65, 20], ⟨146, true, (14087/125000)⟩⟩]
def state0 : List Endpoint := [⟨146, true, (14087/125000)⟩, ⟨57, true, (54309/500000)⟩, ⟨369, true, (65583/500000)⟩, ⟨579, true, (98697/1000000)⟩, ⟨139, true, (30543/250000)⟩, ⟨235, true, (58167/500000)⟩, ⟨36, true, (2279/20000)⟩, ⟨156, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [48, 64, 44, 69, 47, 66, 21], ⟨156, true, (381/3125)⟩⟩, ⟨.polynomial 9, [80, 58, 44, 85, 68, 6, 14], ⟨37, true, (50249/500000)⟩⟩, ⟨.polynomial 10, [77, 59, 69, 62, 75, 60, 29], ⟨147, true, (30033/200000)⟩⟩, ⟨.polynomial 11, [77, 7, 67, 55, 74, 47, 26], ⟨469, true, (11957/100000)⟩⟩, ⟨.polynomial 12, [74, 8, 68, 52, 73, 48, 27], ⟨569, true, (65583/500000)⟩⟩, ⟨.polynomial 13, [3, 78, 55], ⟨34, true, (143249/500000)⟩⟩, ⟨.polynomial 14, [12, 70, 8], ⟨39, true, (84529/250000)⟩⟩, ⟨.polynomial 15, [81, 75, 7], ⟨14, true, (37337/125000)⟩⟩]
def state1 : List Endpoint := [⟨14, true, (37337/125000)⟩, ⟨39, true, (84529/250000)⟩, ⟨34, true, (143249/500000)⟩, ⟨569, true, (65583/500000)⟩, ⟨469, true, (11957/100000)⟩, ⟨147, true, (30033/200000)⟩, ⟨37, true, (50249/500000)⟩, ⟨156, true, (381/3125)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [82, 72, 4], ⟨49, true, (30557/100000)⟩⟩, ⟨.polynomial 17, [79, 77, 8], ⟨15, true, (3849/12500)⟩⟩, ⟨.polynomial 18, [80, 74, 5], ⟨59, true, (158583/500000)⟩⟩, ⟨.polynomial 19, [68, 65, 14], ⟨259, true, (284697/1000000)⟩⟩, ⟨.polynomial 20, [79, 38], ⟨127, true, (80399/500000)⟩⟩, ⟨.polynomial 21, [48, 27], ⟨248, true, (12007/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [42, 73, 87, 96, 3, 2, 51], ⟨579, true, (149051/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [42, 72, 16, 97, 9, 77, 68], ⟨347, true, (123191/1000000)⟩⟩]
def state2 : List Endpoint := [⟨347, true, (123191/1000000)⟩, ⟨579, true, (149051/1000000)⟩, ⟨248, true, (12007/125000)⟩, ⟨127, true, (80399/500000)⟩, ⟨259, true, (284697/1000000)⟩, ⟨59, true, (158583/500000)⟩, ⟨15, true, (3849/12500)⟩, ⟨49, true, (30557/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [43, 73, 17, 98, 88, 2, 54], ⟨478, true, (2371/20000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [42, 1, 90, 15, 7, 65, 57], ⟨157, true, (49191/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [41, 62, 86, 24, 94, 71, 58], ⟨456, true, (130659/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [42, 63, 87, 25, 10, 68, 55], ⟨469, true, (145613/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,8, false⟩, [40, 20, 88, 94, 39, 29], ⟨468, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,6, false⟩, [40, 4, 84, 94, 91, 2, 54], ⟨567, true, (120623/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [40, 21, 90, 92, 95, 61, 19], ⟨467, true, (20211/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [39, 18, 87, 93, 103, 16], ⟨36, true, (122281/1000000)⟩⟩]
def state3 : List Endpoint := [⟨36, true, (122281/1000000)⟩, ⟨467, true, (20211/200000)⟩, ⟨567, true, (120623/1000000)⟩, ⟨468, false, (659989/1000000)⟩, ⟨469, true, (145613/1000000)⟩, ⟨456, true, (130659/1000000)⟩, ⟨157, true, (49191/250000)⟩, ⟨478, true, (2371/20000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨36, true, (122281/1000000)⟩, ⟨467, true, (20211/200000)⟩, ⟨567, true, (120623/1000000)⟩, ⟨468, false, (659989/1000000)⟩, ⟨469, true, (145613/1000000)⟩, ⟨456, true, (130659/1000000)⟩, ⟨157, true, (49191/250000)⟩, ⟨579, true, (149051/1000000)⟩, ⟨248, true, (12007/125000)⟩, ⟨127, true, (80399/500000)⟩, ⟨59, true, (158583/500000)⟩, ⟨14, true, (37337/125000)⟩, ⟨569, true, (65583/500000)⟩, ⟨369, true, (65583/500000)⟩, ⟨589, false, (43660024701/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨246, false, (581082018142303/866263750000000)⟩, ⟨17, false, (128304729/251000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (6533736989/7875125000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (7963307283303/31375000000000)⟩, ⟨134, true, (22458587/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 13, 16, 19, 26, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 45, 47, 48, 49, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 70, 72, 73, 76, 77, 78, 79, 81, 83, 84, 86, 88, 89, 90, 91, 92, 94, 97, 98, 101, 104, 105, 107, 109] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 2,5, true⟩, [21, 12, 55, 60, 28, 17], ⟨256, false, (317183/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 3,5, true⟩, [22, 13, 56, 61, 27, 16], ⟨356, false, (735583/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 5,1, true⟩, [23, 14, 57, 62, 25, 36], ⟨156, false, (92177/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 5,8, false⟩, [24, 15, 58, 63, 25, 17], ⟨568, false, (727131/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [24, 36, 60, 63, 14, 38, 11], ⟨569, true, (143981/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [23, 11, 14, 56, 59, 53, 52], ⟨347, true, (13811/100000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [5, 8, 56, 57, 14, 44, 41], ⟨478, true, (120849/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [10, 37, 0, 8, 74, 73, 72], ⟨27, true, (119209/1000000)⟩⟩]
def state4 : List Endpoint := [⟨27, true, (119209/1000000)⟩, ⟨478, true, (120849/1000000)⟩, ⟨347, true, (13811/100000)⟩, ⟨569, true, (143981/1000000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨256, false, (317183/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [4, 38, 41, 10, 72, 8, 71], ⟨37, true, (30519/200000)⟩⟩, ⟨.polynomial 22, [9, 64, 22], ⟨39, true, (346447/1000000)⟩⟩, ⟨.polynomial 23, [72, 65, 14], ⟨49, true, (331613/1000000)⟩⟩, ⟨.polynomial 24, [71, 66, 6], ⟨59, true, (329981/1000000)⟩⟩, ⟨.polynomial 25, [63, 21, 18], ⟨125, true, (225281/500000)⟩⟩, ⟨.polynomial 26, [64, 63, 15], ⟨256, true, (306623/1000000)⟩⟩, ⟨.polynomial 27, [65, 63, 21], ⟨259, true, (335051/1000000)⟩⟩, ⟨.polynomial 28, [9, 57, 16], ⟨346, true, (66433/200000)⟩⟩]
def state5 : List Endpoint := [⟨346, true, (66433/200000)⟩, ⟨259, true, (335051/1000000)⟩, ⟨256, true, (306623/1000000)⟩, ⟨125, true, (225281/500000)⟩, ⟨59, true, (329981/1000000)⟩, ⟨49, true, (331613/1000000)⟩, ⟨39, true, (346447/1000000)⟩, ⟨37, true, (30519/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 29, [60, 58, 18], ⟨356, true, (306623/1000000)⟩⟩, ⟨.polynomial 30, [18, 10, 47], ⟨468, true, (39363/125000)⟩⟩, ⟨.polynomial 31, [82, 73, 8, 78, 39], ⟨36, true, (61727/500000)⟩⟩, ⟨.polynomial 3, [64, 50, 62, 53, 16], ⟨139, true, (62823/500000)⟩⟩, ⟨.polynomial 5, [63, 8, 51, 84, 0, 80, 43], ⟨369, true, (138839/1000000)⟩⟩, ⟨.polynomial 6, [69, 79, 61, 12, 66, 82, 37], ⟨57, true, (14627/125000)⟩⟩, ⟨.polynomial 7, [69, 77, 65, 11, 6, 79, 46], ⟨146, true, (124553/1000000)⟩⟩, ⟨.polynomial 8, [68, 78, 66, 11, 6, 80, 47], ⟨156, true, (130731/1000000)⟩⟩]
def state6 : List Endpoint := [⟨156, true, (130731/1000000)⟩, ⟨146, true, (124553/1000000)⟩, ⟨57, true, (14627/125000)⟩, ⟨369, true, (138839/1000000)⟩, ⟨139, true, (62823/500000)⟩, ⟨36, true, (61727/500000)⟩, ⟨468, true, (39363/125000)⟩, ⟨356, true, (306623/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 10, [35, 75, 82, 77, 85, 11, 52], ⟨147, true, (165953/1000000)⟩⟩, ⟨.polynomial 32, [17, 3, 76], ⟨25, true, (13169/40000)⟩⟩, ⟨.polynomial 14, [7, 81, 5], ⟨39, true, (355293/1000000)⟩⟩, ⟨.polynomial 15, [89, 86, 4], ⟨14, true, (310553/1000000)⟩⟩, ⟨.polynomial 17, [88, 87, 4], ⟨15, true, (316731/1000000)⟩⟩, ⟨.polynomial 21, [11, 48], ⟨248, true, (54209/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [59, 82, 91, 22, 90, 16, 35], ⟨567, true, (64149/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [60, 83, 92, 23, 19, 16, 68], ⟨579, true, (31513/200000)⟩⟩]
def state7 : List Endpoint := [⟨579, true, (31513/200000)⟩, ⟨567, true, (64149/500000)⟩, ⟨248, true, (54209/500000)⟩, ⟨15, true, (316731/1000000)⟩, ⟨14, true, (310553/1000000)⟩, ⟨39, true, (355293/1000000)⟩, ⟨25, true, (13169/40000)⟩, ⟨147, true, (165953/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨579, true, (31513/200000)⟩, ⟨567, true, (64149/500000)⟩, ⟨248, true, (54209/500000)⟩, ⟨15, true, (316731/1000000)⟩, ⟨14, true, (310553/1000000)⟩, ⟨39, true, (355293/1000000)⟩, ⟨25, true, (13169/40000)⟩, ⟨147, true, (165953/1000000)⟩, ⟨156, true, (130731/1000000)⟩, ⟨369, true, (138839/1000000)⟩, ⟨139, true, (62823/500000)⟩, ⟨36, true, (61727/500000)⟩, ⟨468, true, (39363/125000)⟩, ⟨59, true, (329981/1000000)⟩, ⟨49, true, (331613/1000000)⟩, ⟨37, true, (30519/200000)⟩, ⟨347, true, (13811/100000)⟩, ⟨569, true, (143981/1000000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨456, true, (130659/1000000)⟩, ⟨127, true, (80399/500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨246, false, (581082018142303/866263750000000)⟩, ⟨17, false, (128304729/251000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (6533736989/7875125000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (7963307283303/31375000000000)⟩, ⟨134, true, (22458587/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 20, 21, 23, 26, 27, 28, 30, 37, 41, 48, 49, 51, 52, 53, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [30, 16, 62, 15, 3, 47, 42], ⟨157, true, (201569/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [30, 46, 61, 12, 15, 49, 39], ⟨469, true, (149283/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [29, 10, 62, 63, 64, 43, 9], ⟨467, true, (103279/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [29, 20, 59, 64, 68, 8], ⟨36, true, (124701/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,5, true⟩, [30, 21, 60, 65, 35, 27], ⟨256, false, (633143/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [30, 40, 62, 65, 18, 42, 5], ⟨569, true, (147861/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [1, 7, 58, 59, 8, 46, 18], ⟨478, true, (64359/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [25, 40, 43, 8, 13, 74, 73], ⟨27, true, (123213/1000000)⟩⟩]
def state8 : List Endpoint := [⟨27, true, (123213/1000000)⟩, ⟨478, true, (64359/500000)⟩, ⟨569, true, (147861/1000000)⟩, ⟨256, false, (633143/1000000)⟩, ⟨36, true, (124701/1000000)⟩, ⟨467, true, (103279/1000000)⟩, ⟨469, true, (149283/1000000)⟩, ⟨157, true, (201569/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [26, 41, 44, 9, 73, 4, 72], ⟨37, true, (19113/125000)⟩⟩, ⟨.polynomial 22, [5, 65, 18], ⟨39, true, (17827/50000)⟩⟩, ⟨.polynomial 23, [73, 66, 8], ⟨49, true, (335283/1000000)⟩⟩, ⟨.polynomial 24, [72, 67, 5], ⟨59, true, (333861/1000000)⟩⟩, ⟨.polynomial 25, [65, 33, 11], ⟨125, true, (455367/1000000)⟩⟩, ⟨.polynomial 26, [66, 65, 14], ⟨256, true, (157149/500000)⟩⟩, ⟨.polynomial 27, [67, 65, 14], ⟨259, true, (68713/200000)⟩⟩, ⟨.polynomial 28, [31, 59, 12], ⟨346, true, (334389/1000000)⟩⟩]
def state9 : List Endpoint := [⟨346, true, (334389/1000000)⟩, ⟨259, true, (68713/200000)⟩, ⟨256, true, (157149/500000)⟩, ⟨125, true, (455367/1000000)⟩, ⟨59, true, (333861/1000000)⟩, ⟨49, true, (335283/1000000)⟩, ⟨39, true, (17827/50000)⟩, ⟨37, true, (19113/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 29, [62, 60, 17], ⟨356, true, (157149/500000)⟩⟩, ⟨.polynomial 30, [14, 10, 50], ⟨468, true, (324997/1000000)⟩⟩, ⟨.polynomial 31, [83, 74, 8, 79, 44], ⟨36, true, (124877/1000000)⟩⟩, ⟨.polynomial 5, [64, 7, 53, 84, 29, 80, 46], ⟨369, true, (69693/500000)⟩⟩, ⟨.polynomial 6, [70, 79, 62, 11, 67, 82, 42], ⟨57, true, (117059/1000000)⟩⟩, ⟨.polynomial 7, [70, 77, 66, 10, 5, 79, 49], ⟨146, true, (62607/500000)⟩⟩, ⟨.polynomial 8, [69, 78, 67, 10, 5, 80, 50], ⟨156, true, (66013/500000)⟩⟩, ⟨.polynomial 10, [27, 76, 82, 78, 85, 10, 54], ⟨147, true, (168199/1000000)⟩⟩]
def state10 : List Endpoint := [⟨147, true, (168199/1000000)⟩, ⟨156, true, (66013/500000)⟩, ⟨146, true, (62607/500000)⟩, ⟨57, true, (117059/1000000)⟩, ⟨369, true, (69693/500000)⟩, ⟨36, true, (124877/1000000)⟩, ⟨468, true, (324997/1000000)⟩, ⟨356, true, (157149/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 32, [16, 3, 77], ⟨25, true, (41659/125000)⟩⟩, ⟨.polynomial 14, [6, 81, 5], ⟨39, true, (357263/1000000)⟩⟩, ⟨.polynomial 15, [89, 86, 4], ⟨14, true, (155607/500000)⟩⟩, ⟨.polynomial 17, [88, 87, 4], ⟨15, true, (159013/500000)⟩⟩, ⟨.polynomial 21, [10, 52], ⟨248, true, (111893/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [61, 83, 91, 21, 90, 15, 49], ⟨567, true, (129551/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [62, 84, 92, 22, 18, 15, 69], ⟨579, true, (31847/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [61, 47, 93, 22, 3, 78, 73], ⟨157, true, (100893/500000)⟩⟩]
def state11 : List Endpoint := [⟨157, true, (100893/500000)⟩, ⟨579, true, (31847/200000)⟩, ⟨567, true, (129551/1000000)⟩, ⟨248, true, (111893/1000000)⟩, ⟨15, true, (159013/500000)⟩, ⟨14, true, (155607/500000)⟩, ⟨39, true, (357263/1000000)⟩, ⟨25, true, (41659/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨157, true, (100893/500000)⟩, ⟨579, true, (31847/200000)⟩, ⟨567, true, (129551/1000000)⟩, ⟨248, true, (111893/1000000)⟩, ⟨14, true, (155607/500000)⟩, ⟨39, true, (357263/1000000)⟩, ⟨25, true, (41659/125000)⟩, ⟨147, true, (168199/1000000)⟩, ⟨156, true, (66013/500000)⟩, ⟨369, true, (69693/500000)⟩, ⟨36, true, (124877/1000000)⟩, ⟨468, true, (324997/1000000)⟩, ⟨59, true, (333861/1000000)⟩, ⟨49, true, (335283/1000000)⟩, ⟨569, true, (147861/1000000)⟩, ⟨139, true, (62823/500000)⟩, ⟨347, true, (13811/100000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨456, true, (130659/1000000)⟩, ⟨127, true, (80399/500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨246, false, (581082018142303/866263750000000)⟩, ⟨17, false, (128304729/251000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (6533736989/7875125000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (7963307283303/31375000000000)⟩, ⟨134, true, (22458587/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 5, 6, 7, 8, 9, 12, 13, 14, 20, 21, 26, 42, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [28, 44, 59, 10, 13, 47, 37], ⟨469, true, (749/5000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [27, 9, 60, 61, 62, 41, 8], ⟨467, true, (25899/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [27, 16, 57, 62, 66, 7], ⟨36, true, (124979/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,5, true⟩, [28, 17, 58, 63, 33, 25], ⟨256, false, (158193/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [28, 38, 60, 63, 16, 40, 5], ⟨569, true, (148871/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [1, 7, 56, 57, 8, 44, 16], ⟨478, true, (26193/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [23, 38, 41, 8, 12, 72, 71], ⟨27, true, (12373/100000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [24, 39, 42, 9, 71, 4, 70], ⟨37, true, (7647/50000)⟩⟩]
def state12 : List Endpoint := [⟨37, true, (7647/50000)⟩, ⟨27, true, (12373/100000)⟩, ⟨478, true, (26193/200000)⟩, ⟨569, true, (148871/1000000)⟩, ⟨256, false, (158193/250000)⟩, ⟨36, true, (124979/1000000)⟩, ⟨467, true, (25899/250000)⟩, ⟨469, true, (749/5000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 22, [5, 63, 17], ⟨39, true, (71473/200000)⟩⟩, ⟨.polynomial 23, [71, 64, 8], ⟨49, true, (1679/5000)⟩⟩, ⟨.polynomial 24, [70, 65, 5], ⟨59, true, (334871/1000000)⟩⟩, ⟨.polynomial 25, [63, 31, 11], ⟨125, true, (14237/31250)⟩⟩, ⟨.polynomial 26, [64, 63, 14], ⟨256, true, (315551/1000000)⟩⟩, ⟨.polynomial 27, [65, 63, 14], ⟨259, true, (69047/200000)⟩⟩, ⟨.polynomial 28, [30, 57, 12], ⟨346, true, (167353/500000)⟩⟩, ⟨.polynomial 29, [60, 58, 17], ⟨356, true, (315551/1000000)⟩⟩]
def state13 : List Endpoint := [⟨356, true, (315551/1000000)⟩, ⟨346, true, (167353/500000)⟩, ⟨259, true, (69047/200000)⟩, ⟨256, true, (315551/1000000)⟩, ⟨125, true, (14237/31250)⟩, ⟨59, true, (334871/1000000)⟩, ⟨49, true, (1679/5000)⟩, ⟨39, true, (71473/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 30, [14, 10, 48], ⟨468, true, (327561/1000000)⟩⟩, ⟨.polynomial 31, [81, 72, 8, 77, 42], ⟨36, true, (124993/1000000)⟩⟩, ⟨.polynomial 5, [62, 7, 51, 82, 33, 78, 44], ⟨369, true, (17441/125000)⟩⟩, ⟨.polynomial 6, [68, 77, 60, 11, 65, 80, 40], ⟨57, true, (14633/125000)⟩⟩, ⟨.polynomial 7, [68, 75, 64, 10, 5, 77, 47], ⟨146, true, (125307/1000000)⟩⟩, ⟨.polynomial 8, [67, 76, 65, 10, 5, 78, 48], ⟨156, true, (3307/25000)⟩⟩, ⟨.polynomial 10, [26, 74, 80, 76, 83, 10, 52], ⟨147, true, (168317/1000000)⟩⟩, ⟨.polynomial 32, [16, 3, 75], ⟨25, true, (166897/500000)⟩⟩]
def state14 : List Endpoint := [⟨25, true, (166897/500000)⟩, ⟨147, true, (168317/1000000)⟩, ⟨156, true, (3307/25000)⟩, ⟨146, true, (125307/1000000)⟩, ⟨57, true, (14633/125000)⟩, ⟨369, true, (17441/125000)⟩, ⟨36, true, (124993/1000000)⟩, ⟨468, true, (327561/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 14, [6, 79, 5], ⟨39, true, (357521/1000000)⟩⟩, ⟨.polynomial 15, [87, 84, 4], ⟨14, true, (311307/1000000)⟩⟩, ⟨.polynomial 17, [86, 85, 4], ⟨15, true, (7957/25000)⟩⟩, ⟨.polynomial 21, [10, 50], ⟨248, true, (14097/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [59, 81, 89, 21, 88, 15, 47], ⟨567, true, (32437/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [60, 82, 90, 22, 18, 15, 67], ⟨579, true, (39899/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [59, 46, 91, 22, 3, 76, 71], ⟨157, true, (201829/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [59, 75, 90, 13, 21, 78, 68], ⟨469, true, (149873/1000000)⟩⟩]
def state15 : List Endpoint := [⟨469, true, (149873/1000000)⟩, ⟨157, true, (201829/1000000)⟩, ⟨579, true, (39899/250000)⟩, ⟨567, true, (32437/250000)⟩, ⟨248, true, (14097/125000)⟩, ⟨15, true, (7957/25000)⟩, ⟨14, true, (311307/1000000)⟩, ⟨39, true, (357521/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨469, true, (149873/1000000)⟩, ⟨157, true, (201829/1000000)⟩, ⟨579, true, (39899/250000)⟩, ⟨567, true, (32437/250000)⟩, ⟨248, true, (14097/125000)⟩, ⟨14, true, (311307/1000000)⟩, ⟨39, true, (357521/1000000)⟩, ⟨25, true, (166897/500000)⟩, ⟨147, true, (168317/1000000)⟩, ⟨156, true, (3307/25000)⟩, ⟨369, true, (17441/125000)⟩, ⟨468, true, (327561/1000000)⟩, ⟨59, true, (334871/1000000)⟩, ⟨569, true, (148871/1000000)⟩, ⟨139, true, (62823/500000)⟩, ⟨347, true, (13811/100000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨456, true, (130659/1000000)⟩, ⟨127, true, (80399/500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨246, false, (581082018142303/866263750000000)⟩, ⟨17, false, (128304729/251000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (6533736989/7875125000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (7963307283303/31375000000000)⟩, ⟨134, true, (22458587/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 13, 15, 21, 27, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [25, 9, 58, 59, 60, 39, 8], ⟨467, true, (103613/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [25, 14, 55, 60, 64, 7], ⟨36, true, (25003/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,5, true⟩, [26, 15, 56, 61, 31, 23], ⟨256, false, (158169/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [26, 36, 58, 61, 15, 38, 5], ⟨569, true, (466/3125)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [1, 7, 54, 55, 8, 42, 15], ⟨478, true, (65767/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [21, 36, 39, 8, 12, 70, 69], ⟨27, true, (123797/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [22, 37, 40, 9, 69, 4, 68], ⟨37, true, (9559/62500)⟩⟩, ⟨.polynomial 22, [5, 61, 17], ⟨39, true, (357543/1000000)⟩⟩]
def state16 : List Endpoint := [⟨39, true, (357543/1000000)⟩, ⟨37, true, (9559/62500)⟩, ⟨27, true, (123797/1000000)⟩, ⟨478, true, (65767/500000)⟩, ⟨569, true, (466/3125)⟩, ⟨256, false, (158169/250000)⟩, ⟨36, true, (25003/200000)⟩, ⟨467, true, (103613/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 23, [69, 62, 8], ⟨49, true, (335873/1000000)⟩⟩, ⟨.polynomial 24, [68, 63, 5], ⟨59, true, (4189/12500)⟩⟩, ⟨.polynomial 25, [61, 29, 11], ⟨125, true, (455627/1000000)⟩⟩, ⟨.polynomial 26, [62, 61, 14], ⟨256, true, (78937/250000)⟩⟩, ⟨.polynomial 27, [63, 61, 14], ⟨259, true, (86399/250000)⟩⟩, ⟨.polynomial 29, [57, 55, 16], ⟨356, true, (78937/250000)⟩⟩, ⟨.polynomial 30, [13, 9, 45], ⟨468, true, (328147/1000000)⟩⟩, ⟨.polynomial 31, [78, 69, 7, 74, 39], ⟨36, true, (62509/500000)⟩⟩]
def state17 : List Endpoint := [⟨36, true, (62509/500000)⟩, ⟨468, true, (328147/1000000)⟩, ⟨356, true, (78937/250000)⟩, ⟨259, true, (86399/250000)⟩, ⟨256, true, (78937/250000)⟩, ⟨125, true, (455627/1000000)⟩, ⟨59, true, (4189/12500)⟩, ⟨49, true, (335873/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 5, [59, 6, 48, 79, 30, 75, 41], ⟨369, true, (139563/1000000)⟩⟩, ⟨.polynomial 6, [65, 74, 57, 10, 62, 77, 37], ⟨57, true, (23413/200000)⟩⟩, ⟨.polynomial 8, [63, 72, 61, 8, 4, 74, 44], ⟨156, true, (13233/100000)⟩⟩, ⟨.polynomial 10, [24, 70, 76, 72, 79, 8, 48], ⟨147, true, (10521/62500)⟩⟩, ⟨.polynomial 32, [14, 2, 71], ⟨25, true, (166931/500000)⟩⟩, ⟨.polynomial 14, [5, 75, 4], ⟨39, true, (357581/1000000)⟩⟩, ⟨.polynomial 21, [7, 44], ⟨248, true, (112977/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [53, 75, 83, 17, 82, 11, 41], ⟨567, true, (129779/1000000)⟩⟩]
def state18 : List Endpoint := [⟨567, true, (129779/1000000)⟩, ⟨248, true, (112977/1000000)⟩, ⟨39, true, (357581/1000000)⟩, ⟨25, true, (166931/500000)⟩, ⟨147, true, (10521/62500)⟩, ⟨156, true, (13233/100000)⟩, ⟨57, true, (23413/200000)⟩, ⟨369, true, (139563/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [54, 76, 84, 18, 14, 11, 61], ⟨579, true, (159679/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [52, 68, 83, 9, 16, 71, 61], ⟨469, true, (149883/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [51, 7, 84, 85, 86, 65, 6], ⟨467, true, (20723/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [51, 23, 81, 86, 90, 5], ⟨36, true, (125023/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,5, true⟩, [52, 24, 82, 87, 57, 49], ⟨256, false, (158163/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [52, 62, 84, 87, 19, 64, 4], ⟨569, true, (149181/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [1, 6, 80, 81, 7, 68, 15], ⟨478, true, (8229/62500)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [47, 62, 65, 7, 10, 96, 95], ⟨27, true, (61903/500000)⟩⟩]
def state19 : List Endpoint := [⟨27, true, (61903/500000)⟩, ⟨478, true, (8229/62500)⟩, ⟨569, true, (149181/1000000)⟩, ⟨256, false, (158163/250000)⟩, ⟨36, true, (125023/1000000)⟩, ⟨467, true, (20723/200000)⟩, ⟨469, true, (149883/1000000)⟩, ⟨579, true, (159679/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨27, true, (61903/500000)⟩, ⟨478, true, (8229/62500)⟩, ⟨569, true, (149181/1000000)⟩, ⟨36, true, (125023/1000000)⟩, ⟨467, true, (20723/200000)⟩, ⟨469, true, (149883/1000000)⟩, ⟨579, true, (159679/1000000)⟩, ⟨567, true, (129779/1000000)⟩, ⟨57, true, (23413/200000)⟩, ⟨369, true, (139563/1000000)⟩, ⟨347, true, (13811/100000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨456, true, (130659/1000000)⟩, ⟨127, true, (80399/500000)⟩, ⟨259, false, (189/251)⟩, ⟨246, false, (581082018142303/866263750000000)⟩, ⟨17, false, (128304729/251000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (6533736989/7875125000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (7963307283303/31375000000000)⟩, ⟨134, true, (22458587/50200000)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 4, 5, 6, 7, 8, 14, 15, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [11, 25, 27, 7, 55, 3, 54], ⟨37, true, (30589/200000)⟩⟩, ⟨.polynomial 33, [1, 9, 44], ⟨25, true, (333871/1000000)⟩⟩, ⟨.polynomial 22, [5, 48, 11], ⟨39, true, (178793/500000)⟩⟩, ⟨.polynomial 23, [56, 49, 8], ⟨49, true, (335883/1000000)⟩⟩, ⟨.polynomial 24, [55, 50, 6], ⟨59, true, (335181/1000000)⟩⟩, ⟨.polynomial 26, [48, 47, 12], ⟨256, true, (315779/1000000)⟩⟩, ⟨.polynomial 27, [49, 47, 12], ⟨259, true, (345679/1000000)⟩⟩, ⟨.polynomial 28, [17, 42, 11], ⟨346, true, (13389/40000)⟩⟩]
def state20 : List Endpoint := [⟨346, true, (13389/40000)⟩, ⟨259, true, (345679/1000000)⟩, ⟨256, true, (315779/1000000)⟩, ⟨59, true, (335181/1000000)⟩, ⟨49, true, (335883/1000000)⟩, ⟨39, true, (178793/500000)⟩, ⟨25, true, (333871/1000000)⟩, ⟨37, true, (30589/200000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 29, [45, 43, 15], ⟨356, true, (315779/1000000)⟩⟩, ⟨.polynomial 30, [13, 10, 34], ⟨468, true, (328279/1000000)⟩⟩, ⟨.polynomial 31, [65, 56, 7, 61, 28], ⟨36, true, (3907/31250)⟩⟩, ⟨.polynomial 8, [49, 57, 47, 6, 2, 59, 31], ⟨156, true, (6617/50000)⟩⟩, ⟨.polynomial 34, [67, 37, 63, 46, 1, 39, 24], ⟨78, true, (94531/1000000)⟩⟩, ⟨.polynomial 17, [64, 63, 1], ⟨15, true, (15917/50000)⟩⟩, ⟨.polynomial 21, [4, 30], ⟨248, true, (113023/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [39, 59, 67, 15, 66, 9, 28], ⟨567, true, (129783/1000000)⟩⟩]
def state21 : List Endpoint := [⟨567, true, (129783/1000000)⟩, ⟨248, true, (113023/1000000)⟩, ⟨15, true, (15917/50000)⟩, ⟨78, true, (94531/1000000)⟩, ⟨156, true, (6617/50000)⟩, ⟨36, true, (3907/31250)⟩, ⟨468, true, (328279/1000000)⟩, ⟨356, true, (315779/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [40, 60, 68, 16, 11, 9, 46], ⟨579, true, (79849/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [39, 27, 69, 16, 3, 55, 50], ⟨157, true, (201839/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [39, 54, 68, 7, 14, 57, 47], ⟨469, true, (37471/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,5, true⟩, [37, 21, 65, 70, 42, 34], ⟨256, false, (316323/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [37, 46, 67, 70, 15, 48, 3], ⟨569, true, (29839/200000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [1, 5, 63, 64, 6, 52, 11], ⟨478, true, (131693/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [33, 47, 49, 6, 20, 79, 78], ⟨27, true, (123807/1000000)⟩⟩, ⟨.polynomial 23, [76, 69, 4], ⟨49, true, (83971/250000)⟩⟩]
def state22 : List Endpoint := [⟨49, true, (83971/250000)⟩, ⟨27, true, (123807/1000000)⟩, ⟨478, true, (131693/1000000)⟩, ⟨569, true, (29839/200000)⟩, ⟨256, false, (316323/500000)⟩, ⟨469, true, (37471/250000)⟩, ⟨157, true, (201839/1000000)⟩, ⟨579, true, (79849/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨49, true, (83971/250000)⟩, ⟨27, true, (123807/1000000)⟩, ⟨478, true, (131693/1000000)⟩, ⟨569, true, (29839/200000)⟩, ⟨157, true, (201839/1000000)⟩, ⟨579, true, (79849/500000)⟩, ⟨567, true, (129783/1000000)⟩, ⟨78, true, (94531/1000000)⟩, ⟨346, true, (13389/40000)⟩, ⟨467, true, (20723/200000)⟩, ⟨456, true, (130659/1000000)⟩, ⟨127, true, (80399/500000)⟩, ⟨259, false, (189/251)⟩, ⟨246, false, (581082018142303/866263750000000)⟩, ⟨17, false, (128304729/251000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (6533736989/7875125000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨134, true, (22458587/50200000)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 6, 7, 8, 11, 16, 28, 37, 38, 39, 40, 41, 42, 43, 44, 47, 48, 49, 50, 52, 54, 55, 56, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 24, [41, 36, 3], ⟨59, true, (67039/200000)⟩⟩, ⟨.polynomial 25, [34, 12, 5], ⟨125, true, (455637/1000000)⟩⟩, ⟨.polynomial 26, [35, 34, 8], ⟨256, true, (315783/1000000)⟩⟩, ⟨.polynomial 27, [36, 34, 8], ⟨259, true, (172849/500000)⟩⟩, ⟨.polynomial 30, [13, 6, 24], ⟨468, true, (82077/250000)⟩⟩, ⟨.polynomial 7, [35, 41, 32, 5, 13, 43, 22], ⟨146, true, (125319/1000000)⟩⟩, ⟨.polynomial 15, [49, 46, 0], ⟨14, true, (311319/1000000)⟩⟩, ⟨.polynomial 21, [2, 20], ⟨248, true, (113033/1000000)⟩⟩]
def state23 : List Endpoint := [⟨248, true, (113033/1000000)⟩, ⟨14, true, (311319/1000000)⟩, ⟨146, true, (125319/1000000)⟩, ⟨468, true, (82077/250000)⟩, ⟨259, true, (172849/500000)⟩, ⟨256, true, (315783/1000000)⟩, ⟨125, true, (455637/1000000)⟩, ⟨59, true, (67039/200000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [27, 42, 50, 9, 49, 5, 18], ⟨567, true, (16223/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [28, 43, 51, 10, 8, 5, 32], ⟨579, true, (79851/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,5, true⟩, [25, 13, 46, 51, 28, 22], ⟨256, false, (126529/200000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [25, 32, 48, 51, 10, 33, 1], ⟨569, true, (74599/500000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [1, 3, 44, 45, 4, 36, 7], ⟨478, true, (1317/10000)⟩⟩, ⟨.polynomial 24, [54, 49, 1], ⟨59, true, (167599/500000)⟩⟩, ⟨.polynomial 27, [47, 45, 4], ⟨259, true, (172851/500000)⟩⟩, ⟨.polynomial 29, [43, 41, 6], ⟨356, true, (39473/125000)⟩⟩]
def state24 : List Endpoint := [⟨356, true, (39473/125000)⟩, ⟨259, true, (172851/500000)⟩, ⟨59, true, (167599/500000)⟩, ⟨478, true, (1317/10000)⟩, ⟨569, true, (74599/500000)⟩, ⟨256, false, (126529/200000)⟩, ⟨579, true, (79851/500000)⟩, ⟨567, true, (16223/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 30, [25, 3, 36], ⟨468, true, (65663/200000)⟩⟩, ⟨.polynomial 8, [46, 53, 44, 3, 1, 55, 34], ⟨156, true, (132343/1000000)⟩⟩, ⟨.polynomial 10, [11, 51, 57, 53, 60, 16, 36], ⟨147, true, (168339/1000000)⟩⟩, ⟨.polynomial 21, [2, 32], ⟨248, true, (22607/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [39, 54, 62, 21, 6, 5, 43], ⟨579, true, (159703/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [37, 3, 61, 62, 63, 46, 2], ⟨467, true, (1619/15625)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [36, 43, 59, 62, 8, 44, 1], ⟨569, true, (149199/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [12, 14, 55, 56, 3, 47, 6], ⟨478, true, (131701/1000000)⟩⟩]
def state25 : List Endpoint := [⟨478, true, (131701/1000000)⟩, ⟨569, true, (149199/1000000)⟩, ⟨467, true, (1619/15625)⟩, ⟨579, true, (159703/1000000)⟩, ⟨248, true, (22607/200000)⟩, ⟨147, true, (168339/1000000)⟩, ⟨156, true, (132343/1000000)⟩, ⟨468, true, (65663/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨478, true, (131701/1000000)⟩, ⟨569, true, (149199/1000000)⟩, ⟨467, true, (1619/15625)⟩, ⟨256, false, (126529/200000)⟩, ⟨567, true, (16223/125000)⟩, ⟨78, true, (94531/1000000)⟩, ⟨246, false, (581082018142303/866263750000000)⟩, ⟨678, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 13, 15, 31, 37, 44, 48, 56, 57, 60, 63, 65, 66] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 24, [13, 11, 1], ⟨59, true, (335199/1000000)⟩⟩, ⟨.polynomial 30, [3, 1, 8], ⟨468, true, (328317/1000000)⟩⟩, ⟨.polynomial 21, [0, 8], ⟨248, true, (28259/250000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [6, 7, 12, 13, 0, 11, 1], ⟨478, true, (65851/500000)⟩⟩, ⟨.polynomial 35, [18, 9, 0], ⟨48, true, (319233/1000000)⟩⟩, ⟨.polynomial 30, [7, 1, 12], ⟨468, true, (164159/500000)⟩⟩]
def state26 : List Endpoint := [⟨468, true, (164159/500000)⟩, ⟨48, true, (319233/1000000)⟩, ⟨478, true, (65851/500000)⟩, ⟨248, true, (28259/250000)⟩, ⟨468, true, (328317/1000000)⟩, ⟨59, true, (335199/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-319233/1000000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-335199/1000000),[])]
def factor2 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-164159/500000),[])]
def factor3 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-279/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state26, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (319233/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((319233/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (335199/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((335199/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (164159/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((164159/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(232673/500000)), ((31/251),(31657/55000)), ((529671/1000000),(220/251)), ((216567/500000),(220/251)), ((529671/1000000),(220/251)), ((22613/40000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(678587/1000000)), ((146783/500000),(325673/500000)), ((702049/1000000),1), ((31/251),(250957/500000)), ((31/251),(494063/1000000)), ((732679/1000000),1)]

def box0 : Box := [((31/251),(465369/1000000)), ((31/251),(31657/55000)), ((529671/1000000),(220/251)), ((54137/125000),(220/251)), ((529671/1000000),(220/251)), ((22613/40000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(5429/8000)), ((293551/1000000),(130299/200000)), ((702049/1000000),1), ((31/251),(250957/500000)), ((31/251),(494063/1000000)), ((732679/1000000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(54137/125000)⟩, ⟨1,12,false,(494063/1000000)⟩, ⟨2,11,false,(250957/500000)⟩, ⟨3,9,true,(293457/1000000)⟩, ⟨4,9,false,(130299/200000)⟩, ⟨5,8,false,(5429/8000)⟩, ⟨6,0,false,(465369/1000000)⟩, ⟨3,9,true,(293551/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨4,9,false,(651369/1000000)⟩, ⟨5,8,false,(678587/1000000)⟩, ⟨0,3,true,(216567/500000)⟩, ⟨6,0,false,(232673/500000)⟩, ⟨3,9,true,(146783/500000)⟩, ⟨4,9,false,(325673/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state26, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBFQ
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
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  exact coordinate_bounds p hbox hs hstate26


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsR.bounds_hold p hc
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBFQ
  exact Stage1.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRpmppp
