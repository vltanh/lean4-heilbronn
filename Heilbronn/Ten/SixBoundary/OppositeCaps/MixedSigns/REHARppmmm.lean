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

/-! The scalar contradiction of the HA/RE route Rppmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rppmmm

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,4,2) false, Bracket.fact (6,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,2,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,0,3) true, Bracket.fact (3,6,9) false, Bracket.fact (7,0,5) false, Bracket.fact (2,7,4) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) false, Bracket.fact (2,6,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) true, Bracket.fact (0,6,9) false, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,9) false :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) false hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, base_holds p hc⟩⟩⟩⟩⟩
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
  let tb11 := (Bracket.fact (7,0,3) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,5) false) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,9) false) :: (Bracket.fact (2,6,5) false) :: (Bracket.fact (2,6,8) false) :: tb3
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 3, .central false, .hull 2, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨5, .central true, .hull 3, .hull 4, false, false⟩, ⟨6, .hull 4, .central false, .hull 2, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩]) ht3 (by rfl)
  let tb19 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,4,2) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,8,9) true) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 5, .central false, .hull 2, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨149, false, (321200918117/605000000000)⟩, ⟨148, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨46, false, (84237837781/173252750000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (279/1000)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (321200918117/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((321200918117/605000000000))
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
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (52743206361/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((52743206361/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((5983173/13805000))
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
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,6) true (84237837781/173252750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 4 6 true
              [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((84237837781/173252750000))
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
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (81401818937/379637500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-81401818937/379637500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [[(-1,[24, 19]), (-1,[12, 49]), (1,[29, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,0,1,6,7⟩
def clause : Clause := [[(-1,[14, 467]), (1,[46, 147]), (-1,[47, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,0,3,4,6⟩
def clause : Clause := [[(1,[13, 146]), (-1,[14, 136]), (-1,[16, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 9 2 1 6 7
def clause : Clause := [[(-1,[126, 79]), (-1,[167, 29]), (1,[267, 19]), (-1,[127, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 2 1 0 3 4 6
def clause : Clause := [[(-1,[34, 126]), (-1,[346, 12]), (-1,[46, 123]), (1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.affine (0,4,1,9)
def clause : Clause := [[(-1,[14]), (1,[19]), (1,[49]), (-1,[149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.supportPent (4,8,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.supportPent (2,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.supportPent (2,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C17

namespace C18
def terms : SignedPoly := earSupportTerms (0,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C18

namespace C19
def terms : SignedPoly := earSupportTerms (0,1,9,5,4) false (5215327031/3937562500)
def clause : Clause := [(terms.index facts).getD []]
end C19

namespace C20
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (0,4,6) 7
def clause : Clause := [[(1,[46]), (-1,[47]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨4,0,5,1,9⟩
def clause : Clause := [[(-1,[45, 149]), (-1,[14, 459]), (1,[49, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨1,0,4,6,7⟩
def clause : Clause := [[(-1,[14, 167]), (-1,[16, 147]), (1,[17, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,2,4,1)
def clause : Clause := [[(-1,[24]), (-1,[14]), (1,[12]), (1,[124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(1,[346]), (-1,[367]), (-1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (-1,[124, 69]), (1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C17.terms (by
      have hO := p.occupied_ear 6 0 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C17.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 0 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_gap_clause hs 0 1 9 5 4 false (66/125) (38/125) (38/125) (1071347/31500500) (5215327031/3937562500) (by decide +kernel) (by norm_num)
      (square_floor hs (0,1,9) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,5,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by norm_num) (by
        intro _
        have hg0 := cost_seed p.domain hs (0,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])
        change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,4)) at hg0
        rw [← signed_areaVars_index (0,1,4) false hs (by decide) (by decide +kernel)] at hg0
        have hg1 := cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
                have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 5 1 true
                        [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
                        (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
                        (by decide +kernel) (by decide +kernel) hbox
                norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
                exact hh)
        change areaVars W (areaIndex (0,1,5)) ≤ (((41580/63001):ℚ):ℝ) at hg1
        rw [← signed_areaVars_index (0,1,5) false hs (by decide) (by decide +kernel)] at hg1
        norm_num at hg0 hg1 ⊢
        linarith only [hg0,hg1]) (by decide +kernel),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [55, 42, 53, 45, 12], ⟨29, true, (9399/100000)⟩⟩, ⟨.polynomial 1, [39, 36, 38, 37, 4], ⟨234, true, (108087/1000000)⟩⟩, ⟨.polynomial 2, [50, 23, 48, 24, 13], ⟨147, true, (37633/250000)⟩⟩, ⟨.polynomial 3, [51, 30, 47, 34, 17], ⟨146, true, (159429/1000000)⟩⟩, ⟨.polynomial 4, [52, 22, 46, 29, 13], ⟨149, true, (75001/500000)⟩⟩, ⟨.polynomial 5, [43, 52, 32, 60, 38, 54, 17], ⟨236, true, (158159/1000000)⟩⟩, ⟨.polynomial 6, [39, 45, 23, 5, 38, 46, 14], ⟨267, true, (99991/1000000)⟩⟩, ⟨.polynomial 7, [56, 40, 37, 60, 54, 45, 13], ⟨36, true, (37107/250000)⟩⟩]
def state0 : List Endpoint := [⟨36, true, (37107/250000)⟩, ⟨267, true, (99991/1000000)⟩, ⟨236, true, (158159/1000000)⟩, ⟨149, true, (75001/500000)⟩, ⟨146, true, (159429/1000000)⟩, ⟨147, true, (37633/250000)⟩, ⟨234, true, (108087/1000000)⟩, ⟨29, true, (9399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [62, 5, 42, 56, 59, 33, 14], ⟨57, true, (22867/200000)⟩⟩, ⟨.polynomial 9, [55, 0, 33], ⟨45, true, (60067/200000)⟩⟩, ⟨.polynomial 10, [58, 18, 5], ⟨49, true, (82119/200000)⟩⟩, ⟨.polynomial 11, [5, 44, 38], ⟨123, true, (344159/1000000)⟩⟩, ⟨.polynomial 12, [18, 45, 8], ⟨246, false, (312033/500000)⟩⟩, ⟨.polynomial 13, [46, 6, 30], ⟨127, true, (285991/1000000)⟩⟩, ⟨.polynomial 14, [34, 1], ⟨248, true, (68/625)⟩⟩, ⟨.polynomial 15, [51, 17], ⟨249, true, (303527/1000000)⟩⟩]
def state1 : List Endpoint := [⟨249, true, (303527/1000000)⟩, ⟨248, true, (68/625)⟩, ⟨127, true, (285991/1000000)⟩, ⟨246, false, (312033/500000)⟩, ⟨123, true, (344159/1000000)⟩, ⟨49, true, (82119/200000)⟩, ⟨45, true, (60067/200000)⟩, ⟨57, true, (22867/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [2, 18], ⟨279, true, (3127/25000)⟩⟩, ⟨.polynomial 17, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [32, 45, 62, 10, 7, 46, 13], ⟨469, true, (195799/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [31, 15, 63, 66, 75, 17, 7], ⟨236, true, (187923/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [32, 17, 63, 66, 75, 56], ⟨247, true, (58917/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [33, 18, 64, 67, 70, 52], ⟨347, true, (110577/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,1, false⟩, [33, 43, 63, 68, 70, 18], ⟨147, true, (81619/500000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,9, false⟩, [34, 44, 64, 69, 12, 4], ⟨479, true, (115987/1000000)⟩⟩]
def state2 : List Endpoint := [⟨479, true, (115987/1000000)⟩, ⟨147, true, (81619/500000)⟩, ⟨347, true, (110577/1000000)⟩, ⟨247, true, (58917/500000)⟩, ⟨236, true, (187923/1000000)⟩, ⟨469, true, (195799/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨279, true, (3127/25000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,9,1), 6, 2,4, false⟩, [32, 40, 64, 68, 79, 60, 8], ⟨246, true, (61153/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [33, 41, 65, 69, 76, 11, 8], ⟨267, true, (28259/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 0,4, true⟩, [33, 53, 59, 6, 81, 75, 38], ⟨46, false, (478277/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [34, 54, 60, 7, 25, 33], ⟨246, false, (76781/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,8, false⟩, [34, 24, 61, 3, 33, 29], ⟨468, false, (656177/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,6, true⟩, [33, 5, 12, 8, 81, 76, 69], ⟨67, true, (119543/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [1, 45, 49, 51, 85, 82, 80], ⟨27, true, (10259/100000)⟩⟩, ⟨.polynomial 18, [79, 39], ⟨49, true, (460923/1000000)⟩⟩]
def state3 : List Endpoint := [⟨49, true, (460923/1000000)⟩, ⟨27, true, (10259/100000)⟩, ⟨67, true, (119543/1000000)⟩, ⟨468, false, (656177/1000000)⟩, ⟨246, false, (76781/125000)⟩, ⟨46, false, (478277/1000000)⟩, ⟨267, true, (28259/200000)⟩, ⟨246, true, (61153/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 19, [80, 45], ⟨15, true, (332461/1000000)⟩⟩, ⟨.polynomial 20, [45, 79, 10], ⟨17, false, (496751/1000000)⟩⟩, ⟨.polynomial 21, [80, 4, 55], ⟨46, true, (305543/1000000)⟩⟩, ⟨.polynomial 22, [79, 5, 52], ⟨17, true, (305543/1000000)⟩⟩, ⟨.polynomial 23, [16, 69, 63], ⟨123, true, (373923/1000000)⟩⟩, ⟨.polynomial 24, [70, 11, 54], ⟨127, true, (65459/200000)⟩⟩, ⟨.polynomial 25, [16, 64, 59], ⟨346, true, (296577/1000000)⟩⟩, ⟨.polynomial 1, [2, 24, 76, 75, 42], ⟨234, true, (125689/1000000)⟩⟩]
def state4 : List Endpoint := [⟨234, true, (125689/1000000)⟩, ⟨346, true, (296577/1000000)⟩, ⟨127, true, (65459/200000)⟩, ⟨123, true, (373923/1000000)⟩, ⟨17, true, (305543/1000000)⟩, ⟨46, true, (305543/1000000)⟩, ⟨17, false, (496751/1000000)⟩, ⟨15, true, (332461/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨234, true, (125689/1000000)⟩, ⟨346, true, (296577/1000000)⟩, ⟨127, true, (65459/200000)⟩, ⟨123, true, (373923/1000000)⟩, ⟨17, true, (305543/1000000)⟩, ⟨46, true, (305543/1000000)⟩, ⟨17, false, (496751/1000000)⟩, ⟨15, true, (332461/1000000)⟩, ⟨49, true, (460923/1000000)⟩, ⟨27, true, (10259/100000)⟩, ⟨67, true, (119543/1000000)⟩, ⟨246, false, (76781/125000)⟩, ⟨46, false, (478277/1000000)⟩, ⟨267, true, (28259/200000)⟩, ⟨147, true, (81619/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨45, true, (60067/200000)⟩, ⟨149, true, (75001/500000)⟩, ⟨146, true, (159429/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨148, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 17, 22, 30, 35, 36, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 66, 67, 68, 69, 71, 73, 74, 76, 77, 80, 82, 84, 86, 88, 89, 90, 92, 93, 94, 95, 96] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 26, [60, 14, 53, 48, 30], ⟨247, true, (24109/200000)⟩⟩, ⟨.polynomial 27, [17, 18, 55, 40, 30], ⟨145, true, (130571/1000000)⟩⟩, ⟨.polynomial 2, [56, 40, 55, 20, 14], ⟨147, true, (165947/1000000)⟩⟩, ⟨.polynomial 4, [57, 38, 54, 1, 31], ⟨149, true, (152989/1000000)⟩⟩, ⟨.polynomial 28, [58, 38, 56, 1, 10], ⟨146, true, (40249/250000)⟩⟩, ⟨.polynomial 5, [8, 10, 47, 65, 51, 60, 35], ⟨236, true, (206511/1000000)⟩⟩, ⟨.polynomial 7, [61, 52, 7, 64, 11, 9, 31], ⟨36, true, (23979/125000)⟩⟩, ⟨.polynomial 8, [66, 4, 54, 61, 16, 5, 32], ⟨57, true, (119339/1000000)⟩⟩]
def state5 : List Endpoint := [⟨57, true, (119339/1000000)⟩, ⟨36, true, (23979/125000)⟩, ⟨236, true, (206511/1000000)⟩, ⟨146, true, (40249/250000)⟩, ⟨149, true, (152989/1000000)⟩, ⟨147, true, (165947/1000000)⟩, ⟨145, true, (130571/1000000)⟩, ⟨247, true, (24109/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 29, [23, 62, 33], ⟨24, false, (86299/200000)⟩⟩, ⟨.polynomial 9, [62, 1, 49], ⟨45, true, (305339/1000000)⟩⟩, ⟨.polynomial 30, [40, 63, 7], ⟨17, false, (247021/500000)⟩⟩, ⟨.polynomial 11, [5, 57, 53], ⟨123, true, (392511/1000000)⟩⟩, ⟨.polynomial 31, [11, 25, 50], ⟨246, true, (8871/25000)⟩⟩, ⟨.polynomial 14, [50, 24], ⟨248, true, (111477/1000000)⟩⟩, ⟨.polynomial 16, [16, 35], ⟨279, true, (28629/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [46, 57, 67, 8, 23, 58, 11], ⟨469, true, (51259/250000)⟩⟩]
def state6 : List Endpoint := [⟨469, true, (51259/250000)⟩, ⟨279, true, (28629/200000)⟩, ⟨248, true, (111477/1000000)⟩, ⟨246, true, (8871/25000)⟩, ⟨123, true, (392511/1000000)⟩, ⟨17, false, (247021/500000)⟩, ⟨45, true, (305339/1000000)⟩, ⟨24, false, (86299/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [46, 11, 68, 21, 77, 16, 4], ⟨236, true, (218571/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [47, 14, 21, 70, 77, 65], ⟨247, true, (121123/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [48, 15, 22, 71, 73, 63], ⟨347, true, (116369/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,1, false⟩, [31, 57, 29, 72, 73, 14], ⟨147, true, (41563/250000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,9, false⟩, [32, 58, 30, 73, 28, 4], ⟨479, true, (64747/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,1, false⟩, [10, 55, 31, 73, 75, 1], ⟨146, true, (10121/62500)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [49, 55, 72, 74, 31, 24, 7], ⟨267, true, (159509/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [49, 65, 69, 6, 23, 48], ⟨246, false, (76471/125000)⟩⟩]
def state7 : List Endpoint := [⟨246, false, (76471/125000)⟩, ⟨267, true, (159509/1000000)⟩, ⟨146, true, (10121/62500)⟩, ⟨479, true, (64747/500000)⟩, ⟨147, true, (41563/250000)⟩, ⟨347, true, (116369/1000000)⟩, ⟨247, true, (121123/1000000)⟩, ⟨236, true, (218571/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 4,8, false⟩, [49, 2, 70, 11, 48, 44], ⟨468, false, (655911/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,6, true⟩, [48, 4, 10, 7, 82, 30, 75], ⟨67, true, (127711/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [1, 58, 62, 64, 86, 83, 82], ⟨27, true, (51297/500000)⟩⟩, ⟨.polynomial 20, [57, 80, 7], ⟨17, false, (493737/1000000)⟩⟩, ⟨.polynomial 21, [81, 2, 66], ⟨46, true, (313711/1000000)⟩⟩, ⟨.polynomial 22, [81, 3, 63], ⟨17, true, (313711/1000000)⟩⟩, ⟨.polynomial 23, [13, 76, 72], ⟨123, true, (404571/1000000)⟩⟩, ⟨.polynomial 24, [77, 8, 65], ⟨127, true, (345509/1000000)⟩⟩]
def state8 : List Endpoint := [⟨127, true, (345509/1000000)⟩, ⟨123, true, (404571/1000000)⟩, ⟨17, true, (313711/1000000)⟩, ⟨46, true, (313711/1000000)⟩, ⟨17, false, (493737/1000000)⟩, ⟨27, true, (51297/500000)⟩, ⟨67, true, (127711/1000000)⟩, ⟨468, false, (655911/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨127, true, (345509/1000000)⟩, ⟨123, true, (404571/1000000)⟩, ⟨17, true, (313711/1000000)⟩, ⟨46, true, (313711/1000000)⟩, ⟨17, false, (493737/1000000)⟩, ⟨27, true, (51297/500000)⟩, ⟨67, true, (127711/1000000)⟩, ⟨246, false, (76471/125000)⟩, ⟨267, true, (159509/1000000)⟩, ⟨146, true, (10121/62500)⟩, ⟨147, true, (41563/250000)⟩, ⟨347, true, (116369/1000000)⟩, ⟨248, true, (111477/1000000)⟩, ⟨45, true, (305339/1000000)⟩, ⟨24, false, (86299/200000)⟩, ⟨149, true, (152989/1000000)⟩, ⟨15, true, (332461/1000000)⟩, ⟨49, true, (460923/1000000)⟩, ⟨46, false, (478277/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨148, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 18, 22, 23, 28, 39, 40, 44, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 25, [11, 41, 38], ⟨346, true, (302369/1000000)⟩⟩, ⟨.polynomial 1, [2, 13, 50, 49, 23], ⟨234, true, (65483/500000)⟩⟩, ⟨.polynomial 26, [62, 12, 55, 50, 32], ⟨247, true, (30297/250000)⟩⟩, ⟨.polynomial 27, [16, 18, 57, 42, 32], ⟨145, true, (16569/125000)⟩⟩, ⟨.polynomial 2, [58, 42, 57, 13, 22], ⟨147, true, (33287/200000)⟩⟩, ⟨.polynomial 4, [59, 40, 56, 1, 33], ⟨149, true, (76913/500000)⟩⟩, ⟨.polynomial 28, [60, 40, 58, 1, 10], ⟨146, true, (162071/1000000)⟩⟩, ⟨.polynomial 5, [8, 10, 49, 67, 53, 62, 37], ⟨236, true, (27917/125000)⟩⟩]
def state9 : List Endpoint := [⟨236, true, (27917/125000)⟩, ⟨146, true, (162071/1000000)⟩, ⟨149, true, (76913/500000)⟩, ⟨147, true, (33287/200000)⟩, ⟨145, true, (16569/125000)⟩, ⟨247, true, (30297/250000)⟩, ⟨234, true, (65483/500000)⟩, ⟨346, true, (302369/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 7, [63, 54, 7, 66, 11, 9, 33], ⟨36, true, (206901/1000000)⟩⟩, ⟨.polynomial 8, [68, 4, 56, 63, 14, 5, 34], ⟨57, true, (119661/1000000)⟩⟩, ⟨.polynomial 9, [63, 0, 50], ⟨45, true, (305661/1000000)⟩⟩, ⟨.polynomial 30, [41, 64, 6], ⟨17, false, (246777/500000)⟩⟩, ⟨.polynomial 11, [4, 58, 54], ⟨123, true, (51167/125000)⟩⟩, ⟨.polynomial 31, [10, 21, 51], ⟨246, true, (373697/1000000)⟩⟩, ⟨.polynomial 14, [51, 21], ⟨248, true, (56077/500000)⟩⟩, ⟨.polynomial 16, [15, 36], ⟨279, true, (151111/1000000)⟩⟩]
def state10 : List Endpoint := [⟨279, true, (151111/1000000)⟩, ⟨248, true, (56077/500000)⟩, ⟨246, true, (373697/1000000)⟩, ⟨123, true, (51167/125000)⟩, ⟨17, false, (246777/500000)⟩, ⟨45, true, (305661/1000000)⟩, ⟨57, true, (119661/1000000)⟩, ⟨36, true, (206901/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [47, 58, 68, 7, 33, 59, 10], ⟨469, true, (205637/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [47, 10, 69, 20, 78, 15, 4], ⟨236, true, (229481/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [48, 13, 20, 71, 78, 66], ⟨247, true, (121227/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [49, 14, 21, 72, 74, 64], ⟨347, true, (14569/125000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,1, false⟩, [38, 58, 26, 73, 74, 13], ⟨147, true, (166461/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,9, false⟩, [39, 59, 27, 74, 38, 4], ⟨479, true, (129611/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,1, false⟩, [10, 56, 28, 74, 76, 1], ⟨146, true, (20267/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [50, 56, 73, 75, 28, 23, 7], ⟨267, true, (165129/1000000)⟩⟩]
def state11 : List Endpoint := [⟨267, true, (165129/1000000)⟩, ⟨146, true, (20267/125000)⟩, ⟨479, true, (129611/1000000)⟩, ⟨147, true, (166461/1000000)⟩, ⟨347, true, (14569/125000)⟩, ⟨247, true, (121227/1000000)⟩, ⟨236, true, (229481/1000000)⟩, ⟨469, true, (205637/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [50, 66, 70, 6, 22, 49], ⟨246, false, (38189/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,8, false⟩, [50, 2, 71, 11, 49, 45], ⟨468, false, (65589/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,6, true⟩, [49, 4, 10, 7, 83, 29, 76], ⟨67, true, (131051/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [1, 59, 63, 65, 87, 84, 83], ⟨27, true, (20519/200000)⟩⟩, ⟨.polynomial 20, [58, 81, 7], ⟨17, false, (61691/125000)⟩⟩, ⟨.polynomial 21, [82, 2, 67], ⟨46, true, (317051/1000000)⟩⟩, ⟨.polynomial 22, [82, 3, 64], ⟨17, true, (317051/1000000)⟩⟩, ⟨.polynomial 23, [13, 77, 73], ⟨123, true, (415481/1000000)⟩⟩]
def state12 : List Endpoint := [⟨123, true, (415481/1000000)⟩, ⟨17, true, (317051/1000000)⟩, ⟨46, true, (317051/1000000)⟩, ⟨17, false, (61691/125000)⟩, ⟨27, true, (20519/200000)⟩, ⟨67, true, (131051/1000000)⟩, ⟨468, false, (65589/100000)⟩, ⟨246, false, (38189/62500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨123, true, (415481/1000000)⟩, ⟨17, true, (317051/1000000)⟩, ⟨46, true, (317051/1000000)⟩, ⟨17, false, (61691/125000)⟩, ⟨27, true, (20519/200000)⟩, ⟨67, true, (131051/1000000)⟩, ⟨246, false, (38189/62500)⟩, ⟨267, true, (165129/1000000)⟩, ⟨146, true, (20267/125000)⟩, ⟨347, true, (14569/125000)⟩, ⟨248, true, (56077/500000)⟩, ⟨45, true, (305661/1000000)⟩, ⟨149, true, (76913/500000)⟩, ⟨24, false, (86299/200000)⟩, ⟨15, true, (332461/1000000)⟩, ⟨49, true, (460923/1000000)⟩, ⟨46, false, (478277/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 17, 21, 26, 46, 48, 49, 50, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 24, [40, 7, 29], ⟨127, true, (351129/1000000)⟩⟩, ⟨.polynomial 25, [10, 36, 33], ⟨346, true, (37819/125000)⟩⟩, ⟨.polynomial 1, [2, 12, 45, 44, 21], ⟨234, true, (66377/500000)⟩⟩, ⟨.polynomial 27, [14, 15, 51, 36, 28], ⟨145, true, (33229/250000)⟩⟩, ⟨.polynomial 2, [52, 36, 51, 12, 20], ⟨147, true, (166473/1000000)⟩⟩, ⟨.polynomial 4, [53, 35, 50, 1, 29], ⟨149, true, (7699/50000)⟩⟩, ⟨.polynomial 28, [54, 35, 52, 1, 9], ⟨146, true, (81073/500000)⟩⟩, ⟨.polynomial 5, [7, 9, 43, 60, 47, 56, 33], ⟨236, true, (57431/250000)⟩⟩]
def state13 : List Endpoint := [⟨236, true, (57431/250000)⟩, ⟨146, true, (81073/500000)⟩, ⟨149, true, (7699/50000)⟩, ⟨147, true, (166473/1000000)⟩, ⟨145, true, (33229/250000)⟩, ⟨234, true, (66377/500000)⟩, ⟨346, true, (37819/125000)⟩, ⟨127, true, (351129/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 7, [57, 48, 6, 59, 10, 8, 29], ⟨36, true, (26551/125000)⟩⟩, ⟨.polynomial 8, [61, 4, 50, 57, 13, 5, 30], ⟨57, true, (11971/100000)⟩⟩, ⟨.polynomial 9, [57, 0, 44], ⟨45, true, (30571/100000)⟩⟩, ⟨.polynomial 30, [37, 58, 6], ⟨17, false, (123379/250000)⟩⟩, ⟨.polynomial 11, [4, 52, 48], ⟨123, true, (103931/250000)⟩⟩, ⟨.polynomial 14, [44, 19], ⟨248, true, (112357/1000000)⟩⟩, ⟨.polynomial 16, [13, 32], ⟨279, true, (153569/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [42, 51, 61, 6, 30, 52, 9], ⟨469, true, (51437/250000)⟩⟩]
def state14 : List Endpoint := [⟨469, true, (51437/250000)⟩, ⟨279, true, (153569/1000000)⟩, ⟨248, true, (112357/1000000)⟩, ⟨123, true, (103931/250000)⟩, ⟨17, false, (123379/250000)⟩, ⟨45, true, (30571/100000)⟩, ⟨57, true, (11971/100000)⟩, ⟨36, true, (26551/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [42, 9, 62, 18, 70, 13, 3], ⟨236, true, (46759/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [43, 12, 18, 64, 70, 59], ⟨247, true, (30309/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [44, 13, 19, 65, 67, 57], ⟨347, true, (58283/500000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,1, false⟩, [35, 51, 24, 66, 67, 12], ⟨147, true, (6659/40000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,9, false⟩, [36, 52, 25, 67, 35, 4], ⟨479, true, (4051/31250)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,1, false⟩, [9, 50, 26, 67, 69, 1], ⟨146, true, (162151/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [45, 50, 66, 68, 26, 21, 7], ⟨267, true, (166863/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [45, 59, 63, 6, 20, 44], ⟨246, false, (152693/250000)⟩⟩]
def state15 : List Endpoint := [⟨246, false, (152693/250000)⟩, ⟨267, true, (166863/1000000)⟩, ⟨146, true, (162151/1000000)⟩, ⟨479, true, (4051/31250)⟩, ⟨147, true, (6659/40000)⟩, ⟨347, true, (58283/500000)⟩, ⟨247, true, (30309/250000)⟩, ⟨236, true, (46759/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,6, true⟩, [44, 3, 9, 6, 74, 26, 68], ⟨67, true, (26451/200000)⟩⟩, ⟨.polynomial 21, [72, 0, 57], ⟨46, true, (63651/200000)⟩⟩, ⟨.polynomial 23, [9, 66, 62], ⟨123, true, (83959/200000)⟩⟩, ⟨.polynomial 24, [67, 4, 56], ⟨127, true, (352863/1000000)⟩⟩, ⟨.polynomial 25, [9, 63, 60], ⟨346, true, (151283/500000)⟩⟩, ⟨.polynomial 1, [2, 15, 72, 71, 48], ⟨234, true, (66717/500000)⟩⟩, ⟨.polynomial 32, [79, 10, 77, 69, 56], ⟨347, true, (116567/1000000)⟩⟩, ⟨.polynomial 27, [20, 25, 79, 64, 56], ⟨145, true, (132981/1000000)⟩⟩]
def state16 : List Endpoint := [⟨145, true, (132981/1000000)⟩, ⟨347, true, (116567/1000000)⟩, ⟨234, true, (66717/500000)⟩, ⟨346, true, (151283/500000)⟩, ⟨127, true, (352863/1000000)⟩, ⟨123, true, (83959/200000)⟩, ⟨46, true, (63651/200000)⟩, ⟨67, true, (26451/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨145, true, (132981/1000000)⟩, ⟨347, true, (116567/1000000)⟩, ⟨234, true, (66717/500000)⟩, ⟨346, true, (151283/500000)⟩, ⟨127, true, (352863/1000000)⟩, ⟨123, true, (83959/200000)⟩, ⟨46, true, (63651/200000)⟩, ⟨67, true, (26451/200000)⟩, ⟨246, false, (152693/250000)⟩, ⟨146, true, (162151/1000000)⟩, ⟨247, true, (30309/250000)⟩, ⟨27, true, (20519/200000)⟩, ⟨24, false, (86299/200000)⟩, ⟨15, true, (332461/1000000)⟩, ⟨49, true, (460923/1000000)⟩, ⟨46, false, (478277/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 14, 36, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 2, [47, 31, 46, 9, 15], ⟨147, true, (41619/250000)⟩⟩, ⟨.polynomial 4, [48, 30, 45, 1, 24], ⟨149, true, (19251/125000)⟩⟩, ⟨.polynomial 7, [50, 41, 5, 52, 8, 7, 22], ⟨36, true, (214547/1000000)⟩⟩, ⟨.polynomial 8, [54, 2, 43, 50, 14, 3, 23], ⟨57, true, (59859/500000)⟩⟩, ⟨.polynomial 9, [50, 0, 37], ⟨45, true, (152859/500000)⟩⟩, ⟨.polynomial 30, [30, 51, 4], ⟨17, false, (493513/1000000)⟩⟩, ⟨.polynomial 33, [7, 40, 37], ⟨346, true, (302567/1000000)⟩⟩, ⟨.polynomial 14, [37, 15], ⟨248, true, (4497/40000)⟩⟩]
def state17 : List Endpoint := [⟨248, true, (4497/40000)⟩, ⟨346, true, (302567/1000000)⟩, ⟨17, false, (493513/1000000)⟩, ⟨45, true, (152859/500000)⟩, ⟨57, true, (59859/500000)⟩, ⟨36, true, (214547/1000000)⟩, ⟨149, true, (19251/125000)⟩, ⟨147, true, (41619/250000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 16, [12, 25], ⟨279, true, (154327/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [35, 44, 54, 6, 23, 45, 7], ⟨469, true, (25721/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [35, 19, 55, 16, 63, 12, 15], ⟨236, true, (47223/200000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,9, false⟩, [26, 42, 18, 57, 25, 1], ⟨479, true, (32409/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,1, false⟩, [6, 40, 19, 57, 59, 11], ⟨146, true, (20269/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [35, 40, 56, 58, 24, 17, 4], ⟨267, true, (167397/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [35, 49, 53, 3, 16, 34], ⟨246, false, (152669/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,6, true⟩, [34, 3, 6, 25, 64, 21, 58], ⟨67, true, (132661/1000000)⟩⟩]
def state18 : List Endpoint := [⟨67, true, (132661/1000000)⟩, ⟨246, false, (152669/250000)⟩, ⟨267, true, (167397/1000000)⟩, ⟨146, true, (20269/125000)⟩, ⟨479, true, (32409/250000)⟩, ⟨236, true, (47223/200000)⟩, ⟨469, true, (25721/125000)⟩, ⟨279, true, (154327/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 21, [62, 0, 47], ⟨46, true, (318661/1000000)⟩⟩, ⟨.polynomial 22, [62, 1, 45], ⟨17, true, (318661/1000000)⟩⟩, ⟨.polynomial 23, [7, 57, 53], ⟨123, true, (84423/200000)⟩⟩, ⟨.polynomial 24, [58, 5, 47], ⟨127, true, (353397/1000000)⟩⟩, ⟨.polynomial 1, [1, 12, 62, 61, 38], ⟨234, true, (6689/50000)⟩⟩, ⟨.polynomial 27, [16, 19, 68, 53, 45], ⟨145, true, (132993/1000000)⟩⟩, ⟨.polynomial 2, [69, 53, 68, 9, 37], ⟨147, true, (166477/1000000)⟩⟩, ⟨.polynomial 4, [70, 52, 67, 1, 46], ⟨149, true, (154013/1000000)⟩⟩]
def state19 : List Endpoint := [⟨149, true, (154013/1000000)⟩, ⟨147, true, (166477/1000000)⟩, ⟨145, true, (132993/1000000)⟩, ⟨234, true, (6689/50000)⟩, ⟨127, true, (353397/1000000)⟩, ⟨123, true, (84423/200000)⟩, ⟨17, true, (318661/1000000)⟩, ⟨46, true, (318661/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 7, [72, 63, 17, 74, 7, 5, 44], ⟨36, true, (43117/200000)⟩⟩, ⟨.polynomial 14, [55, 10], ⟨248, true, (28113/250000)⟩⟩, ⟨.polynomial 16, [6, 43], ⟨279, true, (154561/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [53, 62, 72, 2, 41, 63, 3], ⟨469, true, (51443/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [53, 15, 73, 11, 81, 7, 9], ⟨236, true, (59329/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [54, 6, 11, 75, 77, 67], ⟨347, true, (14571/125000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,9, false⟩, [45, 61, 14, 76, 44, 2], ⟨479, true, (129637/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [53, 58, 74, 76, 42, 11, 4], ⟨267, true, (83781/500000)⟩⟩]
def state20 : List Endpoint := [⟨267, true, (83781/500000)⟩, ⟨479, true, (129637/1000000)⟩, ⟨347, true, (14571/125000)⟩, ⟨236, true, (59329/250000)⟩, ⟨469, true, (51443/250000)⟩, ⟨279, true, (154561/1000000)⟩, ⟨248, true, (28113/250000)⟩, ⟨36, true, (43117/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨267, true, (83781/500000)⟩, ⟨479, true, (129637/1000000)⟩, ⟨347, true, (14571/125000)⟩, ⟨236, true, (59329/250000)⟩, ⟨469, true, (51443/250000)⟩, ⟨279, true, (154561/1000000)⟩, ⟨248, true, (28113/250000)⟩, ⟨149, true, (154013/1000000)⟩, ⟨234, true, (6689/50000)⟩, ⟨46, true, (318661/1000000)⟩, ⟨146, true, (20269/125000)⟩, ⟨247, true, (30309/250000)⟩, ⟨27, true, (20519/200000)⟩, ⟨24, false, (86299/200000)⟩, ⟨15, true, (332461/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨14, false, (189/251)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 8, 11, 15, 19, 42, 43, 44, 45, 48, 49, 50, 51, 52, 53, 54, 57, 59, 60, 61, 62, 63, 64, 66, 67, 69, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [20, 30, 32, 3, 8, 19], ⟨246, false, (152657/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,6, true⟩, [19, 2, 6, 12, 42, 10, 36], ⟨67, true, (132793/1000000)⟩⟩, ⟨.polynomial 21, [40, 0, 29], ⟨46, true, (318793/1000000)⟩⟩, ⟨.polynomial 23, [6, 35, 33], ⟨123, true, (105829/250000)⟩⟩, ⟨.polynomial 24, [36, 4, 28], ⟨127, true, (176781/500000)⟩⟩, ⟨.polynomial 25, [7, 34, 32], ⟨346, true, (37821/125000)⟩⟩, ⟨.polynomial 1, [2, 12, 40, 39, 23], ⟨234, true, (26791/200000)⟩⟩, ⟨.polynomial 34, [50, 30, 40, 42, 49, 11, 29], ⟨269, true, (130973/1000000)⟩⟩]
def state21 : List Endpoint := [⟨269, true, (130973/1000000)⟩, ⟨234, true, (26791/200000)⟩, ⟨346, true, (37821/125000)⟩, ⟨127, true, (176781/500000)⟩, ⟨123, true, (105829/250000)⟩, ⟨46, true, (318793/1000000)⟩, ⟨67, true, (132793/1000000)⟩, ⟨246, false, (152657/250000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 35, [40, 0, 31], ⟨129, true, (316973/1000000)⟩⟩, ⟨.polynomial 14, [35, 8], ⟨248, true, (22493/200000)⟩⟩, ⟨.polynomial 16, [5, 26], ⟨279, true, (154633/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [33, 21, 48, 8, 55, 4, 7], ⟨236, true, (14869/62500)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [33, 35, 47, 49, 24, 7, 1], ⟨267, true, (167613/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [33, 43, 45, 1, 6, 32], ⟨246, false, (610603/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,6, true⟩, [32, 15, 3, 25, 55, 11, 49], ⟨67, true, (66417/500000)⟩⟩, ⟨.polynomial 21, [53, 0, 42], ⟨46, true, (159417/500000)⟩⟩]
def state22 : List Endpoint := [⟨46, true, (159417/500000)⟩, ⟨67, true, (66417/500000)⟩, ⟨246, false, (610603/1000000)⟩, ⟨267, true, (167613/1000000)⟩, ⟨236, true, (14869/62500)⟩, ⟨279, true, (154633/1000000)⟩, ⟨248, true, (22493/200000)⟩, ⟨129, true, (316973/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 23, [4, 48, 46], ⟨123, true, (13247/31250)⟩⟩, ⟨.polynomial 24, [49, 4, 41], ⟨127, true, (353613/1000000)⟩⟩, ⟨.polynomial 1, [1, 8, 52, 51, 35], ⟨234, true, (3351/25000)⟩⟩, ⟨.polynomial 14, [45, 5], ⟨248, true, (112471/1000000)⟩⟩, ⟨.polynomial 16, [2, 36], ⟨279, true, (30931/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [43, 31, 58, 5, 65, 2, 4], ⟨236, true, (238181/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [43, 45, 57, 59, 34, 4, 1], ⟨267, true, (167629/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,6, true⟩, [41, 24, 2, 34, 64, 7, 58], ⟨67, true, (132847/1000000)⟩⟩]
def state23 : List Endpoint := [⟨67, true, (132847/1000000)⟩, ⟨267, true, (167629/1000000)⟩, ⟨236, true, (238181/1000000)⟩, ⟨279, true, (30931/200000)⟩, ⟨248, true, (112471/1000000)⟩, ⟨234, true, (3351/25000)⟩, ⟨127, true, (353613/1000000)⟩, ⟨123, true, (13247/31250)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨67, true, (132847/1000000)⟩, ⟨267, true, (167629/1000000)⟩, ⟨236, true, (238181/1000000)⟩, ⟨248, true, (112471/1000000)⟩, ⟨129, true, (316973/1000000)⟩, ⟨346, true, (37821/125000)⟩, ⟨479, true, (129637/1000000)⟩, ⟨149, true, (154013/1000000)⟩, ⟨146, true, (20269/125000)⟩, ⟨247, true, (30309/250000)⟩, ⟨24, false, (86299/200000)⟩, ⟨15, true, (332461/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 4, 15, 18, 25, 31, 34, 35, 37, 38, 39, 40, 41, 42, 43, 46, 48, 49, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 21, [30, 0, 20], ⟨46, true, (318847/1000000)⟩⟩, ⟨.polynomial 23, [3, 25, 23], ⟨123, true, (424181/1000000)⟩⟩, ⟨.polynomial 24, [26, 3, 20], ⟨127, true, (353629/1000000)⟩⟩, ⟨.polynomial 1, [1, 6, 29, 28, 17], ⟨234, true, (134081/1000000)⟩⟩, ⟨.polynomial 16, [1, 17], ⟨279, true, (77331/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [22, 13, 34, 4, 40, 1, 3], ⟨236, true, (238309/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,6, true⟩, [21, 12, 1, 15, 39, 5, 33], ⟨67, true, (132851/1000000)⟩⟩, ⟨.polynomial 21, [37, 0, 27], ⟨46, true, (318851/1000000)⟩⟩]
def state24 : List Endpoint := [⟨46, true, (318851/1000000)⟩, ⟨67, true, (132851/1000000)⟩, ⟨236, true, (238309/1000000)⟩, ⟨279, true, (77331/500000)⟩, ⟨234, true, (134081/1000000)⟩, ⟨127, true, (353629/1000000)⟩, ⟨123, true, (424181/1000000)⟩, ⟨46, true, (318847/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 23, [2, 32, 30], ⟨123, true, (424309/1000000)⟩⟩, ⟨.polynomial 36, [18, 4, 15], ⟨249, true, (81107/200000)⟩⟩, ⟨.polynomial 37, [0, 29, 14, 31, 22], ⟨259, true, (63281/500000)⟩⟩, ⟨.polynomial 7, [43, 35, 16, 45, 3, 2, 27], ⟨36, true, (108237/500000)⟩⟩, ⟨.polynomial 38, [0, 41, 34], ⟨13, true, (201237/500000)⟩⟩]
def state25 : List Endpoint := [⟨13, true, (201237/500000)⟩, ⟨36, true, (108237/500000)⟩, ⟨259, true, (63281/500000)⟩, ⟨249, true, (81107/200000)⟩, ⟨123, true, (424309/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[1, 3]), (1,[0, 1]), (-1,[0]), ((86299/200000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-201237/500000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-332461/1000000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-279/1000),[])]
def factor5 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-424309/1000000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-63281/500000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-154013/1000000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state25, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨24, false, (86299/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,4)) ≤ (((86299/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (201237/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((201237/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨15, true, (332461/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((332461/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (424309/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((424309/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (63281/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((63281/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (154013/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((154013/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(36499/200000)), ((31/251),(392397/1000000)), ((607603/1000000),(220/251)), ((23343/55000),(220/251)), ((99417/200000),(220/251)), ((163501/200000),(220/251)), ((31/251),(110777/200000)), ((43301/200000),(161721/250000)), ((370523/1000000),(220/251)), ((147967/1000000),(184509/250000)), ((768999/1000000),1), ((31/251),(558181/1000000)), ((370523/1000000),(31657/55000)), ((46579/62500),1)]

def box0 : Box := [((31/251),(36499/200000)), ((31/251),(31657/55000)), ((267251/500000),(220/251)), ((23343/55000),(220/251)), ((220761/500000),(220/251)), ((163501/200000),(220/251)), ((31/251),(110777/200000)), ((43301/200000),(161721/250000)), ((370523/1000000),(220/251)), ((147967/1000000),(184509/250000)), ((702049/1000000),1), ((31/251),(558181/1000000)), ((370523/1000000),(31657/55000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(441093/1000000)⟩, ⟨1,0,false,(104327/250000)⟩, ⟨1,2,true,(267251/500000)⟩, ⟨1,5,true,(145673/250000)⟩, ⟨2,0,false,(36499/200000)⟩, ⟨2,5,true,(163501/200000)⟩, ⟨3,4,true,(220761/500000)⟩, ⟨4,12,true,(370523/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsR.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨5,1,false,(392397/1000000)⟩, ⟨5,2,true,(607603/1000000)⟩, ⟨6,4,true,(99417/200000)⟩, ⟨7,10,true,(768999/1000000)⟩, ⟨8,13,true,(46579/62500)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state25, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state25, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor9.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor9 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBFQ hBHP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  exact coordinate_false p hbox hs hstate25


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hBFQ hBHP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rppmmm
