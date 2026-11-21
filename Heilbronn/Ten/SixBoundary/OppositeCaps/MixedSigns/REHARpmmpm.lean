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

/-! The scalar contradiction of the HA/RE route Rpmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmmpm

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,4,2) false, Bracket.fact (6,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,2,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,0,3) true, Bracket.fact (3,6,9) false, Bracket.fact (7,0,5) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) false, Bracket.fact (2,6,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) false, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) false :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) false hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, base_holds p hc⟩⟩⟩⟩⟩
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
  let tb11 := (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,5) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,9) false) :: (Bracket.fact (2,6,5) false) :: (Bracket.fact (2,6,8) false) :: tb3
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 3, .central false, .hull 2, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨5, .central true, .hull 3, .hull 4, false, false⟩, ⟨6, .hull 4, .central false, .hull 2, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 2, false, true⟩]) ht3 (by rfl)
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,4,2) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,1) false) :: tb11
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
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
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (283799081883/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-283799081883/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (5180129643639/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-5180129643639/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,1,6,9⟩
def clause : Clause := [[(-1,[13, 69]), (1,[36, 19]), (-1,[39, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨1,0,3,4,6⟩
def clause : Clause := [[(1,[13, 146]), (-1,[14, 136]), (-1,[16, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(-1,[124, 69]), (-1,[149, 26]), (1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.supportPent (0,8,4,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C7

namespace C8
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C8

namespace C9
def terms : SignedPoly := earSupportTerms (3,0,1,9,5) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C9

namespace C10
def terms : SignedPoly := earSupportTerms (0,8,4,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C10

namespace C11
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨0,1,6,8,9⟩
def clause : Clause := [[(-1,[16, 89]), (-1,[18, 69]), (1,[19, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.quad (0,2,4,1) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.supportPent (1,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.supportPent (2,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(1,[24, 147]), (-1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,8,4,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C7.terms (by
      have hO := p.occupied_ear 6 0 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C7.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C8.terms (by
      have hO := p.occupied_ear 6 0 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C8.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 3 0 1 9 5 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 8 4 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,8,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,8,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (0,2,4,1) [6, 7] true (by decide +kernel),
    support_pent_clause p.domain hs (1,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [39, 30, 38, 33, 5], ⟨39, true, (59597/250000)⟩⟩, ⟨.polynomial 1, [39, 30, 0, 33, 5], ⟨36, true, (5551/50000)⟩⟩, ⟨.polynomial 2, [39, 22, 34, 24, 10], ⟨146, true, (100951/1000000)⟩⟩, ⟨.polynomial 3, [29, 32, 20, 45, 27, 35, 5], ⟨46, true, (135899/1000000)⟩⟩, ⟨.polynomial 4, [2, 36, 24], ⟨13, true, (14851/50000)⟩⟩, ⟨.polynomial 5, [1, 37, 2], ⟨14, true, (6597/20000)⟩⟩, ⟨.polynomial 6, [37, 10], ⟨89, true, (80399/500000)⟩⟩, ⟨.polynomial 7, [], ⟨458, false, (249/1000)⟩⟩]
def state0 : List Endpoint := [⟨458, false, (249/1000)⟩, ⟨89, true, (80399/500000)⟩, ⟨14, true, (6597/20000)⟩, ⟨13, true, (14851/50000)⟩, ⟨46, true, (135899/1000000)⟩, ⟨146, true, (100951/1000000)⟩, ⟨36, true, (5551/50000)⟩, ⟨39, true, (59597/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [18, 34, 45, 50, 3, 35], ⟨147, true, (107683/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [18, 30, 42, 8, 4, 32], ⟨146, true, (27029/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,8, false⟩, [18, 0, 43, 7, 17, 11], ⟨468, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 0,3, false⟩, [16, 23, 41, 44, 7, 11], ⟨36, true, (114887/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 0,8, false⟩, [17, 24, 42, 45, 44, 6], ⟨68, true, (94371/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 4,7, true⟩, [18, 25, 43, 46, 50, 4, 29], ⟨467, true, (1923/20000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [18, 33, 38, 40, 57, 11, 49], ⟨67, true, (49391/500000)⟩⟩]
def state1 : List Endpoint := [⟨67, true, (49391/500000)⟩, ⟨467, true, (1923/20000)⟩, ⟨68, true, (94371/1000000)⟩, ⟨36, true, (114887/1000000)⟩, ⟨468, false, (659989/1000000)⟩, ⟨146, true, (27029/250000)⟩, ⟨147, true, (107683/1000000)⟩, ⟨12, false, (249/1000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [4, 26, 32, 1, 60, 58, 56], ⟨27, true, (119209/1000000)⟩⟩, ⟨.polynomial 9, [56, 18], ⟨39, true, (69801/250000)⟩⟩, ⟨.polynomial 10, [49, 22], ⟨89, true, (185299/1000000)⟩⟩, ⟨.polynomial 11, [2, 55, 44], ⟨24, true, (305209/1000000)⟩⟩, ⟨.polynomial 12, [7, 52, 40], ⟨13, true, (300887/1000000)⟩⟩, ⟨.polynomial 13, [17, 53, 10], ⟨14, true, (67403/200000)⟩⟩, ⟨.polynomial 14, [54, 6, 35], ⟨17, true, (142391/500000)⟩⟩, ⟨.polynomial 15, [55, 9, 35], ⟨18, true, (280371/1000000)⟩⟩]
def state2 : List Endpoint := [⟨18, true, (280371/1000000)⟩, ⟨17, true, (142391/500000)⟩, ⟨14, true, (67403/200000)⟩, ⟨13, true, (300887/1000000)⟩, ⟨24, true, (305209/1000000)⟩, ⟨89, true, (185299/1000000)⟩, ⟨39, true, (69801/250000)⟩, ⟨27, true, (119209/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 1, [3, 53, 6, 56, 28], ⟨36, true, (4979/40000)⟩⟩, ⟨.polynomial 16, [57, 6, 1, 54, 29], ⟨68, true, (99923/1000000)⟩⟩, ⟨.polynomial 2, [4, 46, 58, 48, 34], ⟨146, true, (54563/500000)⟩⟩, ⟨.polynomial 17, [5, 41, 57, 46, 32], ⟨149, true, (99699/1000000)⟩⟩, ⟨.polynomial 3, [54, 57, 0, 70, 52, 60, 30], ⟨46, true, (136981/1000000)⟩⟩, ⟨.polynomial 4, [4, 61, 49], ⟨13, true, (12419/40000)⟩⟩, ⟨.polynomial 5, [1, 62, 3], ⟨14, true, (339107/1000000)⟩⟩, ⟨.polynomial 18, [63, 5, 43], ⟨18, true, (285923/1000000)⟩⟩]
def state3 : List Endpoint := [⟨18, true, (285923/1000000)⟩, ⟨14, true, (339107/1000000)⟩, ⟨13, true, (12419/40000)⟩, ⟨46, true, (136981/1000000)⟩, ⟨149, true, (99699/1000000)⟩, ⟨146, true, (54563/500000)⟩, ⟨68, true, (99923/1000000)⟩, ⟨36, true, (4979/40000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨18, true, (285923/1000000)⟩, ⟨14, true, (339107/1000000)⟩, ⟨13, true, (12419/40000)⟩, ⟨46, true, (136981/1000000)⟩, ⟨36, true, (4979/40000)⟩, ⟨17, true, (142391/500000)⟩, ⟨24, true, (305209/1000000)⟩, ⟨89, true, (185299/1000000)⟩, ⟨39, true, (69801/250000)⟩, ⟨27, true, (119209/1000000)⟩, ⟨468, false, (659989/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 7, 9, 12, 13, 14, 15, 20, 23, 24, 34, 35, 36, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 62, 64, 66, 67, 68, 72, 74, 75, 77] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 19, [11], ⟨124, true, (99/200)⟩⟩, ⟨.polynomial 20, [6, 12], ⟨127, true, (43093/200000)⟩⟩, ⟨.polynomial 21, [0, 15], ⟨279, true, (18847/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [21, 35, 43, 12, 4, 2], ⟨147, true, (112423/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [21, 32, 41, 8, 5, 34], ⟨146, true, (109421/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 0,3, false⟩, [20, 25, 40, 42, 7, 13], ⟨36, true, (31633/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 0,8, false⟩, [21, 26, 41, 43, 6, 13], ⟨68, true, (50557/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 4,7, true⟩, [22, 27, 42, 44, 47, 3, 31], ⟨467, true, (97167/1000000)⟩⟩]
def state4 : List Endpoint := [⟨467, true, (97167/1000000)⟩, ⟨68, true, (50557/500000)⟩, ⟨36, true, (31633/250000)⟩, ⟨146, true, (109421/1000000)⟩, ⟨147, true, (112423/1000000)⟩, ⟨279, true, (18847/200000)⟩, ⟨127, true, (43093/200000)⟩, ⟨124, true, (99/200)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [22, 34, 39, 40, 50, 11, 46], ⟨67, true, (98927/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [19, 28, 34, 1, 15, 51, 50], ⟨27, true, (61451/500000)⟩⟩, ⟨.polynomial 10, [10, 25], ⟨89, true, (189897/1000000)⟩⟩, ⟨.polynomial 11, [1, 51, 43], ⟨24, true, (154451/500000)⟩⟩, ⟨.polynomial 12, [6, 49, 40], ⟨13, true, (78133/250000)⟩⟩, ⟨.polynomial 13, [16, 50, 8], ⟨14, true, (169701/500000)⟩⟩, ⟨.polynomial 14, [51, 5, 36], ⟨17, true, (284927/1000000)⟩⟩, ⟨.polynomial 15, [52, 8, 36], ⟨18, true, (143557/500000)⟩⟩]
def state5 : List Endpoint := [⟨18, true, (143557/500000)⟩, ⟨17, true, (284927/1000000)⟩, ⟨14, true, (169701/500000)⟩, ⟨13, true, (78133/250000)⟩, ⟨24, true, (154451/500000)⟩, ⟨89, true, (189897/1000000)⟩, ⟨27, true, (61451/500000)⟩, ⟨67, true, (98927/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 22, [48, 13, 40], ⟨249, true, (56047/200000)⟩⟩, ⟨.polynomial 1, [4, 52, 25, 54, 32], ⟨36, true, (63487/500000)⟩⟩, ⟨.polynomial 16, [55, 7, 2, 53, 33], ⟨68, true, (25589/250000)⟩⟩, ⟨.polynomial 2, [5, 47, 56, 49, 36], ⟨146, true, (54731/500000)⟩⟩, ⟨.polynomial 17, [6, 43, 56, 47, 36], ⟨149, true, (20007/200000)⟩⟩, ⟨.polynomial 3, [20, 56, 0, 63, 4, 58, 34], ⟨46, true, (70711/500000)⟩⟩, ⟨.polynomial 4, [4, 59, 50], ⟨13, true, (156487/500000)⟩⟩, ⟨.polynomial 5, [1, 60, 3], ⟨14, true, (85971/250000)⟩⟩]
def state6 : List Endpoint := [⟨14, true, (85971/250000)⟩, ⟨13, true, (156487/500000)⟩, ⟨46, true, (70711/500000)⟩, ⟨149, true, (20007/200000)⟩, ⟨146, true, (54731/500000)⟩, ⟨68, true, (25589/250000)⟩, ⟨36, true, (63487/500000)⟩, ⟨249, true, (56047/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 18, [61, 5, 45], ⟨18, true, (72089/250000)⟩⟩, ⟨.polynomial 20, [10, 36], ⟨127, true, (8623/40000)⟩⟩, ⟨.polynomial 21, [0, 39], ⟨279, true, (94283/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [45, 59, 67, 17, 3, 26], ⟨147, true, (56533/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [45, 56, 65, 10, 4, 58], ⟨146, true, (55047/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 0,3, false⟩, [44, 49, 64, 66, 6, 37], ⟨36, true, (127069/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 0,8, false⟩, [45, 50, 65, 67, 5, 19], ⟨68, true, (102623/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 4,7, true⟩, [46, 51, 66, 68, 71, 3, 55], ⟨467, true, (19461/200000)⟩⟩]
def state7 : List Endpoint := [⟨467, true, (19461/200000)⟩, ⟨68, true, (102623/1000000)⟩, ⟨36, true, (127069/1000000)⟩, ⟨146, true, (55047/500000)⟩, ⟨147, true, (56533/500000)⟩, ⟨279, true, (94283/1000000)⟩, ⟨127, true, (8623/40000)⟩, ⟨18, true, (72089/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨467, true, (19461/200000)⟩, ⟨68, true, (102623/1000000)⟩, ⟨36, true, (127069/1000000)⟩, ⟨146, true, (55047/500000)⟩, ⟨279, true, (94283/1000000)⟩, ⟨18, true, (72089/250000)⟩, ⟨46, true, (70711/500000)⟩, ⟨24, true, (154451/500000)⟩, ⟨124, true, (99/200)⟩, ⟨39, true, (69801/250000)⟩, ⟨468, false, (659989/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 5, 7, 10, 20, 31, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [14, 26, 31, 32, 42, 6, 38], ⟨67, true, (49763/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [11, 20, 26, 1, 8, 43, 42], ⟨27, true, (123423/1000000)⟩⟩, ⟨.polynomial 10, [7, 17], ⟨89, true, (191513/1000000)⟩⟩, ⟨.polynomial 11, [1, 43, 35], ⟨24, true, (309423/1000000)⟩⟩, ⟨.polynomial 12, [6, 41, 32], ⟨13, true, (313069/1000000)⟩⟩, ⟨.polynomial 13, [11, 42, 8], ⟨14, true, (86129/250000)⟩⟩, ⟨.polynomial 14, [43, 5, 28], ⟨17, true, (142763/500000)⟩⟩, ⟨.polynomial 15, [44, 8, 28], ⟨18, true, (288623/1000000)⟩⟩]
def state8 : List Endpoint := [⟨18, true, (288623/1000000)⟩, ⟨17, true, (142763/500000)⟩, ⟨14, true, (86129/250000)⟩, ⟨13, true, (313069/1000000)⟩, ⟨24, true, (309423/1000000)⟩, ⟨89, true, (191513/1000000)⟩, ⟨27, true, (123423/1000000)⟩, ⟨67, true, (49763/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 22, [40, 12, 32], ⟨249, true, (280283/1000000)⟩⟩, ⟨.polynomial 1, [4, 44, 18, 46, 24], ⟨36, true, (127089/1000000)⟩⟩, ⟨.polynomial 16, [47, 7, 2, 45, 25], ⟨68, true, (103027/1000000)⟩⟩, ⟨.polynomial 2, [5, 39, 48, 41, 28], ⟨146, true, (110183/1000000)⟩⟩, ⟨.polynomial 17, [6, 35, 48, 39, 28], ⟨149, true, (25189/250000)⟩⟩, ⟨.polynomial 3, [21, 48, 0, 55, 4, 50, 26], ⟨46, true, (70773/500000)⟩⟩, ⟨.polynomial 4, [4, 51, 42], ⟨13, true, (313089/1000000)⟩⟩, ⟨.polynomial 5, [1, 52, 3], ⟨14, true, (344729/1000000)⟩⟩]
def state9 : List Endpoint := [⟨14, true, (344729/1000000)⟩, ⟨13, true, (313089/1000000)⟩, ⟨46, true, (70773/500000)⟩, ⟨149, true, (25189/250000)⟩, ⟨146, true, (110183/1000000)⟩, ⟨68, true, (103027/1000000)⟩, ⟨36, true, (127089/1000000)⟩, ⟨249, true, (280283/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 18, [53, 5, 37], ⟨18, true, (289027/1000000)⟩⟩, ⟨.polynomial 20, [10, 28], ⟨127, true, (54007/250000)⟩⟩, ⟨.polynomial 21, [0, 31], ⟨279, true, (94481/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [37, 51, 59, 17, 3, 27], ⟨147, true, (5659/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [37, 48, 57, 10, 4, 50], ⟨146, true, (110213/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 0,3, false⟩, [36, 41, 56, 58, 6, 30], ⟨36, true, (127093/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 0,8, false⟩, [37, 42, 57, 59, 5, 19], ⟨68, true, (103113/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 4,7, true⟩, [38, 43, 58, 60, 63, 3, 47], ⟨467, true, (9733/100000)⟩⟩]
def state10 : List Endpoint := [⟨467, true, (9733/100000)⟩, ⟨68, true, (103113/1000000)⟩, ⟨36, true, (127093/1000000)⟩, ⟨146, true, (110213/1000000)⟩, ⟨147, true, (5659/50000)⟩, ⟨279, true, (94481/1000000)⟩, ⟨127, true, (54007/250000)⟩, ⟨18, true, (289027/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [34, 43, 49, 0, 20, 66, 65], ⟨27, true, (15437/125000)⟩⟩, ⟨.polynomial 10, [8, 40], ⟨89, true, (95979/500000)⟩⟩, ⟨.polynomial 11, [1, 66, 58], ⟨24, true, (38687/125000)⟩⟩, ⟨.polynomial 12, [5, 64, 55], ⟨13, true, (313093/1000000)⟩⟩, ⟨.polynomial 13, [14, 65, 7], ⟨14, true, (344759/1000000)⟩⟩, ⟨.polynomial 15, [66, 6, 50], ⟨18, true, (289113/1000000)⟩⟩, ⟨.polynomial 22, [62, 11, 54], ⟨249, true, (280481/1000000)⟩⟩, ⟨.polynomial 1, [3, 66, 40, 68, 46], ⟨36, true, (63547/500000)⟩⟩]
def state11 : List Endpoint := [⟨36, true, (63547/500000)⟩, ⟨249, true, (280481/1000000)⟩, ⟨18, true, (289113/1000000)⟩, ⟨14, true, (344759/1000000)⟩, ⟨13, true, (313093/1000000)⟩, ⟨24, true, (38687/125000)⟩, ⟨89, true, (95979/500000)⟩, ⟨27, true, (15437/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨36, true, (63547/500000)⟩, ⟨249, true, (280481/1000000)⟩, ⟨18, true, (289113/1000000)⟩, ⟨14, true, (344759/1000000)⟩, ⟨24, true, (38687/125000)⟩, ⟨89, true, (95979/500000)⟩, ⟨27, true, (15437/125000)⟩, ⟨124, true, (99/200)⟩, ⟨468, false, (659989/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 5, 6, 7, 40, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 16, [34, 5, 2, 32, 12], ⟨68, true, (103227/1000000)⟩⟩, ⟨.polynomial 2, [4, 26, 35, 28, 15], ⟨146, true, (110217/1000000)⟩⟩, ⟨.polynomial 17, [5, 22, 35, 26, 15], ⟨149, true, (10079/100000)⟩⟩, ⟨.polynomial 3, [10, 35, 0, 42, 4, 37, 13], ⟨46, true, (8849/62500)⟩⟩, ⟨.polynomial 4, [4, 38, 29], ⟨13, true, (156547/500000)⟩⟩, ⟨.polynomial 5, [1, 39, 3], ⟨14, true, (344801/1000000)⟩⟩, ⟨.polynomial 18, [40, 5, 24], ⟨18, true, (289227/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [22, 36, 44, 13, 1, 14], ⟨147, true, (11319/100000)⟩⟩]
def state12 : List Endpoint := [⟨147, true, (11319/100000)⟩, ⟨18, true, (289227/1000000)⟩, ⟨14, true, (344801/1000000)⟩, ⟨13, true, (156547/500000)⟩, ⟨46, true, (8849/62500)⟩, ⟨149, true, (10079/100000)⟩, ⟨146, true, (110217/1000000)⟩, ⟨68, true, (103227/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [22, 33, 42, 8, 2, 35], ⟨146, true, (110223/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 0,8, false⟩, [21, 26, 41, 43, 2, 14], ⟨68, true, (25813/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 4,7, true⟩, [22, 27, 42, 44, 47, 2, 31], ⟨467, true, (24333/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [22, 34, 39, 40, 50, 7, 46], ⟨67, true, (24887/250000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [20, 28, 34, 1, 16, 51, 50], ⟨27, true, (61753/500000)⟩⟩, ⟨.polynomial 10, [6, 25], ⟨89, true, (192091/1000000)⟩⟩, ⟨.polynomial 11, [1, 51, 43], ⟨24, true, (154753/500000)⟩⟩, ⟨.polynomial 13, [11, 49, 6], ⟨14, true, (344807/1000000)⟩⟩]
def state13 : List Endpoint := [⟨14, true, (344807/1000000)⟩, ⟨24, true, (154753/500000)⟩, ⟨89, true, (192091/1000000)⟩, ⟨27, true, (61753/500000)⟩, ⟨67, true, (24887/250000)⟩, ⟨467, true, (24333/250000)⟩, ⟨68, true, (25813/250000)⟩, ⟨146, true, (110223/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 14, [50, 4, 35], ⟨17, true, (71387/250000)⟩⟩, ⟨.polynomial 15, [51, 7, 35], ⟨18, true, (72313/250000)⟩⟩, ⟨.polynomial 23, [7, 40, 34], ⟨468, true, (70833/250000)⟩⟩, ⟨.polynomial 16, [53, 5, 1, 51, 31], ⟨68, true, (51643/500000)⟩⟩, ⟨.polynomial 24, [4, 49, 57, 27, 35], ⟨147, true, (113191/1000000)⟩⟩, ⟨.polynomial 18, [55, 1, 39], ⟨18, true, (144643/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 0,8, false⟩, [34, 39, 54, 56, 0, 8], ⟨68, true, (103293/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [31, 39, 45, 12, 8, 62, 61], ⟨27, true, (30877/250000)⟩⟩]
def state14 : List Endpoint := [⟨27, true, (30877/250000)⟩, ⟨68, true, (103293/1000000)⟩, ⟨18, true, (144643/500000)⟩, ⟨147, true, (113191/1000000)⟩, ⟨68, true, (51643/500000)⟩, ⟨468, true, (70833/250000)⟩, ⟨18, true, (72313/250000)⟩, ⟨17, true, (71387/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨27, true, (30877/250000)⟩, ⟨68, true, (103293/1000000)⟩, ⟨18, true, (144643/500000)⟩, ⟨147, true, (113191/1000000)⟩, ⟨468, true, (70833/250000)⟩, ⟨17, true, (71387/250000)⟩, ⟨67, true, (24887/250000)⟩, ⟨467, true, (24333/250000)⟩, ⟨13, true, (156547/500000)⟩, ⟨458, false, (249/1000)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 5, 7, 12, 13, 19, 33, 36, 40, 41, 42, 44, 46, 49, 50, 53, 54, 55, 56, 57, 58, 59, 60, 61, 64, 65] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 10, [2, 10], ⟨89, true, (19213/100000)⟩⟩, ⟨.polynomial 11, [1, 27, 19], ⟨24, true, (77377/250000)⟩⟩, ⟨.polynomial 15, [25, 3, 15], ⟨18, true, (289293/1000000)⟩⟩, ⟨.polynomial 16, [26, 2, 0, 24, 13], ⟨68, true, (103303/1000000)⟩⟩, ⟨.polynomial 18, [27, 0, 17], ⟨18, true, (289303/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 0,8, false⟩, [15, 17, 26, 28, 0, 4], ⟨68, true, (20661/200000)⟩⟩, ⟨.polynomial 10, [1, 16], ⟨89, true, (96071/500000)⟩⟩, ⟨.polynomial 15, [30, 1, 20], ⟨18, true, (57861/200000)⟩⟩]
def state15 : List Endpoint := [⟨18, true, (57861/200000)⟩, ⟨89, true, (96071/500000)⟩, ⟨68, true, (20661/200000)⟩, ⟨18, true, (289303/1000000)⟩, ⟨68, true, (103303/1000000)⟩, ⟨18, true, (289293/1000000)⟩, ⟨24, true, (77377/250000)⟩, ⟨89, true, (19213/100000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 16, [31, 1, 0, 29, 18], ⟨68, true, (25827/250000)⟩⟩, ⟨.polynomial 18, [32, 0, 22], ⟨18, true, (72327/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 0,8, false⟩, [20, 22, 31, 33, 0, 3], ⟨68, true, (103309/1000000)⟩⟩, ⟨.polynomial 10, [1, 21], ⟨89, true, (38429/200000)⟩⟩, ⟨.polynomial 15, [35, 1, 25], ⟨18, true, (289309/1000000)⟩⟩, ⟨.polynomial 16, [36, 1, 0, 34, 23], ⟨68, true, (10331/100000)⟩⟩]
def state16 : List Endpoint := [⟨68, true, (10331/100000)⟩, ⟨18, true, (289309/1000000)⟩, ⟨89, true, (38429/200000)⟩, ⟨68, true, (103309/1000000)⟩, ⟨18, true, (72327/250000)⟩, ⟨68, true, (25827/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-156547/500000),[])]
def factor1 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-279/1000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-70833/250000),[])]
def factor4 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-10331/100000),[])]
def factor7 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-71387/250000),[])]
def factor8 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8]), ((-24887/250000),[])]
def factor10 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-24333/250000),[])]
def factor11 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[5]),(-1,[3])]
def factor14 : Polynomial := [(1,[2]),(-1,[4])]
def factor15 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[])]
def factor16 : Polynomial := [(1,[10]), ((-211/250),[])]
def factor17 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
def factor23 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation24
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation24
def factor24 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor25 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-279/1000),[])]
def factor28 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-113191/1000000),[])]
def factor32 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-77377/250000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state16, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (156547/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((156547/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (70833/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((70833/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (10331/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((10331/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (71387/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((71387/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (24887/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)
    change (((24887/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (24333/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((24333/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.depth_factors.1
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 2).2.1) (p.square 2).2.2.1
    change 0 ≤ (1-(X 2).1)*(X 2).2 at hExtra
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]
  · have he := p.radial_depth.1
    have hu := hb (⟨458, false, (249/1000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (8,4,5)) ≤ (((249/1000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (8,4,5) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,4)) at hl
    rw [← signed_areaVars_index (3,8,4) true hs (by decide) (by decide +kernel)] at hl
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := p.projected_budgets.2.t4
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation24.terms (by simpa [CoordinateRelation24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (113191/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((113191/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨24, true, (77377/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((77377/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((65523/500000),(214991/1000000)), ((176493/1000000),(213401/500000)), ((391153/500000),(848617/1000000)), ((277589/500000),(750519/1000000)), ((796421/1000000),(429689/500000)), ((18139/25000),(750519/1000000)), ((150127/1000000),(43339/250000)), ((487613/1000000),(508157/1000000)), ((460953/1000000),(848617/1000000)), ((295127/1000000),(11529/20000)), ((942229/1000000),1), ((68093/500000),(331527/1000000)), ((97321/200000),(274781/500000)), ((978009/1000000),1)]

def box0 : Box := [((31/251),(48971/125000)), ((31/251),(31657/55000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((151977/250000),(220/251)), ((76029/125000),(204049/250000)), ((31/251),(110777/200000)), ((43301/200000),(161721/250000)), ((370523/1000000),(220/251)), ((147967/1000000),(184509/250000)), ((702049/1000000),1), ((31/251),(276619/500000)), ((370523/1000000),(31657/55000)), ((879949/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(519283/1000000)⟩, ⟨1,0,false,(48971/125000)⟩, ⟨1,5,true,(76029/125000)⟩, ⟨1,12,true,(370523/1000000)⟩, ⟨2,4,true,(151977/250000)⟩, ⟨2,5,false,(204049/250000)⟩, ⟨2,13,true,(879949/1000000)⟩, ⟨3,11,false,(276619/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsR.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(48971/125000)), ((31/251),(31657/55000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((151977/250000),(220/251)), ((76029/125000),(204049/250000)), ((134259/1000000),(132513/250000)), ((247161/1000000),(585069/1000000)), ((41223/100000),(220/251)), ((189317/1000000),(361247/500000)), ((702049/1000000),1), ((31/251),(276619/500000)), ((370523/1000000),(31657/55000)), ((879949/1000000),1)]
def cutGroup1 : List Cut := [⟨4,6,true,(134259/1000000)⟩, ⟨5,6,false,(132513/250000)⟩, ⟨5,7,false,(585069/1000000)⟩, ⟨6,7,true,(45363/200000)⟩, ⟨7,8,true,(41223/100000)⟩, ⟨8,9,true,(189317/1000000)⟩, ⟨9,7,true,(247161/1000000)⟩, ⟨10,9,false,(361247/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(284631/1000000)), ((31/251),(31657/55000)), ((529671/1000000),(220/251)), ((23343/55000),(204049/250000)), ((151977/250000),(220/251)), ((76029/125000),(204049/250000)), ((134259/1000000),(228263/1000000)), ((461527/1000000),(585069/1000000)), ((41223/100000),(220/251)), ((189317/1000000),(361247/500000)), ((702049/1000000),1), ((31/251),(276619/500000)), ((210761/500000),(31657/55000)), ((879949/1000000),1)]
def cutGroup2 : List Cut := [⟨11,0,false,(192359/500000)⟩, ⟨11,6,false,(355459/1000000)⟩, ⟨11,7,true,(363869/1000000)⟩, ⟨12,0,false,(284631/1000000)⟩, ⟨12,6,false,(228263/1000000)⟩, ⟨12,7,true,(461527/1000000)⟩, ⟨12,12,true,(210761/500000)⟩, ⟨13,3,false,(204049/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(284631/1000000)), ((31/251),(136057/250000)), ((151977/250000),(865741/1000000)), ((23343/55000),(197661/250000)), ((658907/1000000),(865741/1000000)), ((76029/125000),(197661/250000)), ((134259/1000000),(228263/1000000)), ((461527/1000000),(585069/1000000)), ((41223/100000),(220/251)), ((189317/1000000),(361247/500000)), ((211/250),1), ((31/251),(276619/500000)), ((210761/500000),(31657/55000)), ((879949/1000000),1)]
def cutGroup3 : List Cut := [⟨14,2,true,(151977/250000)⟩, ⟨15,1,false,(136057/250000)⟩, ⟨16,10,true,(211/250)⟩, ⟨17,2,false,(865741/1000000)⟩, ⟨18,4,false,(865741/1000000)⟩, ⟨19,3,false,(197661/250000)⟩, ⟨20,4,true,(658907/1000000)⟩, ⟨20,5,false,(197661/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((128039/1000000),(284631/1000000)), ((28071/200000),(264749/500000)), ((658907/1000000),(865741/1000000)), ((432257/1000000),(197661/250000)), ((658907/1000000),(865741/1000000)), ((84217/125000),(197661/250000)), ((134259/1000000),(228263/1000000)), ((461527/1000000),(115687/200000)), ((41223/100000),(220/251)), ((189317/1000000),(361247/500000)), ((211/250),1), ((31/251),(276619/500000)), ((210761/500000),(31657/55000)), ((879949/1000000),1)]
def cutGroup4 : List Cut := [⟨21,1,true,(139401/1000000)⟩, ⟨22,5,true,(84217/125000)⟩, ⟨22,7,false,(115687/200000)⟩, ⟨23,1,false,(264749/500000)⟩, ⟨23,3,true,(432257/1000000)⟩, ⟨24,2,true,(658907/1000000)⟩, ⟨25,0,true,(128039/1000000)⟩, ⟨26,1,true,(28071/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((128039/1000000),(284631/1000000)), ((28071/200000),(264749/500000)), ((658907/1000000),(85961/100000)), ((432257/1000000),(197661/250000)), ((706567/1000000),(865741/1000000)), ((680889/1000000),(197661/250000)), ((28071/200000),(228263/1000000)), ((461527/1000000),(115687/200000)), ((41223/100000),(220/251)), ((189317/1000000),(361247/500000)), ((211/250),1), ((128207/1000000),(463373/1000000)), ((210761/500000),(31657/55000)), ((940013/1000000),1)]
def cutGroup5 : List Cut := [⟨27,11,false,(127911/250000)⟩, ⟨28,11,true,(128207/1000000)⟩, ⟨29,2,false,(85961/100000)⟩, ⟨2,4,true,(706567/1000000)⟩, ⟨2,13,true,(940013/1000000)⟩, ⟨3,11,false,(463373/1000000)⟩, ⟨4,6,true,(28071/200000)⟩, ⟨5,5,true,(680889/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((128039/1000000),(284631/1000000)), ((28071/200000),(264749/500000)), ((658907/1000000),(85961/100000)), ((432257/1000000),(197661/250000)), ((706567/1000000),(865741/1000000)), ((680889/1000000),(197661/250000)), ((28071/200000),(228263/1000000)), ((461527/1000000),(276681/500000)), ((430947/1000000),(85961/100000)), ((3921/15625),(125321/200000)), ((211/250),1), ((128207/1000000),(463373/1000000)), ((210761/500000),(31657/55000)), ((940013/1000000),1)]
def cutGroup6 : List Cut := [⟨5,7,false,(276681/500000)⟩, ⟨30,8,false,(85961/100000)⟩, ⟨7,8,true,(430947/1000000)⟩, ⟨31,9,false,(677453/1000000)⟩, ⟨8,9,true,(221111/1000000)⟩, ⟨32,9,true,(3921/15625)⟩, ⟨10,9,false,(63867/100000)⟩, ⟨33,9,false,(125321/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((1293/10000),(214991/1000000)), ((28071/200000),(264749/500000)), ((706567/1000000),(85961/100000)), ((13523/31250),(197661/250000)), ((706567/1000000),(85961/100000)), ((680889/1000000),(197661/250000)), ((28071/200000),(93481/500000)), ((487613/1000000),(276681/500000)), ((430947/1000000),(85961/100000)), ((3921/15625),(125321/200000)), ((211/250),1), ((128207/1000000),(463373/1000000)), ((97321/200000),(31657/55000)), ((940013/1000000),1)]
def cutGroup7 : List Cut := [⟨12,0,false,(214991/1000000)⟩, ⟨12,6,false,(93481/500000)⟩, ⟨12,7,true,(487613/1000000)⟩, ⟨12,12,true,(97321/200000)⟩, ⟨14,2,true,(706567/1000000)⟩, ⟨14,4,false,(85961/100000)⟩, ⟨15,3,true,(13523/31250)⟩, ⟨34,0,true,(1293/10000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((1293/10000),(214991/1000000)), ((28071/200000),(213517/500000)), ((706567/1000000),(429689/500000)), ((446237/1000000),(750519/1000000)), ((778039/1000000),(429689/500000)), ((680889/1000000),(750519/1000000)), ((28071/200000),(93481/500000)), ((487613/1000000),(276681/500000)), ((430947/1000000),(85961/100000)), ((3921/15625),(125321/200000)), ((211/250),1), ((1293/10000),(463373/1000000)), ((97321/200000),(31657/55000)), ((940013/1000000),1)]
def cutGroup8 : List Cut := [⟨34,1,false,(213517/500000)⟩, ⟨35,11,true,(1293/10000)⟩, ⟨17,2,false,(429689/500000)⟩, ⟨17,3,true,(446237/1000000)⟩, ⟨18,4,false,(429689/500000)⟩, ⟨19,3,false,(750519/1000000)⟩, ⟨20,4,true,(778039/1000000)⟩, ⟨20,5,false,(750519/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((65523/500000),(214991/1000000)), ((176493/1000000),(213401/500000)), ((778039/1000000),(429689/500000)), ((446237/1000000),(750519/1000000)), ((778039/1000000),(429689/500000)), ((349911/500000),(750519/1000000)), ((28071/200000),(93481/500000)), ((487613/1000000),(53831/100000)), ((430947/1000000),(85961/100000)), ((3921/15625),(125321/200000)), ((211/250),1), ((1293/10000),(463373/1000000)), ((97321/200000),(70993/125000)), ((940013/1000000),1)]
def cutGroup9 : List Cut := [⟨20,12,false,(70993/125000)⟩, ⟨21,1,true,(29941/200000)⟩, ⟨22,5,true,(349911/500000)⟩, ⟨22,7,false,(53831/100000)⟩, ⟨24,2,true,(778039/1000000)⟩, ⟨25,0,true,(65523/500000)⟩, ⟨25,1,false,(213401/500000)⟩, ⟨36,1,true,(176493/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((65523/500000),(214991/1000000)), ((176493/1000000),(213401/500000)), ((778039/1000000),(848617/1000000)), ((277589/500000),(750519/1000000)), ((796421/1000000),(429689/500000)), ((349911/500000),(750519/1000000)), ((28071/200000),(93481/500000)), ((487613/1000000),(53831/100000)), ((430947/1000000),(85961/100000)), ((3921/15625),(125321/200000)), ((942229/1000000),1), ((68093/500000),(331527/1000000)), ((97321/200000),(274781/500000)), ((978009/1000000),1)]
def cutGroup10 : List Cut := [⟨28,11,true,(68093/500000)⟩, ⟨29,2,false,(848617/1000000)⟩, ⟨29,3,true,(277589/500000)⟩, ⟨29,10,true,(942229/1000000)⟩, ⟨29,11,false,(331527/1000000)⟩, ⟨2,4,true,(796421/1000000)⟩, ⟨2,12,false,(274781/500000)⟩, ⟨2,13,true,(978009/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((65523/500000),(214991/1000000)), ((176493/1000000),(213401/500000)), ((391153/500000),(848617/1000000)), ((277589/500000),(750519/1000000)), ((796421/1000000),(429689/500000)), ((18139/25000),(750519/1000000)), ((150127/1000000),(43339/250000)), ((487613/1000000),(508157/1000000)), ((460953/1000000),(848617/1000000)), ((295127/1000000),(125321/200000)), ((942229/1000000),1), ((68093/500000),(331527/1000000)), ((97321/200000),(274781/500000)), ((978009/1000000),1)]
def cutGroup11 : List Cut := [⟨4,6,true,(150127/1000000)⟩, ⟨5,2,true,(391153/500000)⟩, ⟨5,5,true,(18139/25000)⟩, ⟨5,6,false,(43339/250000)⟩, ⟨5,7,false,(508157/1000000)⟩, ⟨30,8,false,(848617/1000000)⟩, ⟨7,8,true,(460953/1000000)⟩, ⟨32,9,true,(295127/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨10,9,false,(74103/125000)⟩, ⟨33,9,false,(11529/20000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state16, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state16, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor12.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor12 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : False := by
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
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  exact coordinate_false p hbox hs hstate16


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hBEQ hBFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmmpm
