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

/-! The scalar contradiction of the HA/RE route Rmpmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpmmp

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (1,6,2) false, Bracket.fact (5,7,2) false, Bracket.fact (5,7,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (7,0,4) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,4) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) false, Bracket.fact (3,5,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) false :: Bracket.fact (3,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, base_holds p hc⟩⟩⟩⟩⟩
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
  let tb11 := (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (7,0,4) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,4) false) :: (Bracket.fact (2,6,8) false) :: tb3
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩]) ht3 (by rfl)
  let tb19 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (1,6,2) false) :: (Bracket.fact (5,7,2) false) :: (Bracket.fact (5,7,0) false) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 5, .central true, .hull 4, false, false⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩, ⟨1, .hull 6, .central false, .hull 4, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht11 (by rfl)
  let tb21 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,8) false) :: tb19
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht19 (by rfl)
  exact ht21

def seeds : List Endpoint := [⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (2,5,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,2,3)]), (1,[(2,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,5,8⟩
def clause : Clause := [[(-1,[23, 258]), (-1,[25, 238]), (1,[28, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,6⟩
def clause : Clause := [[(-1,[23, 356]), (1,[35, 236]), (-1,[36, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [[(1,[234, 358]), (-1,[235, 348]), (-1,[238, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,5,6,7⟩
def clause : Clause := [[(-1,[235, 367]), (-1,[236, 357]), (1,[237, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,2,3,6⟩
def clause : Clause := [[(-1,[25, 356]), (-1,[35, 256]), (1,[56, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,2,3,7,8⟩
def clause : Clause := [[(1,[235, 578]), (-1,[257, 358]), (-1,[258, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨7,0,2,3,6⟩
def clause : Clause := [[(-1,[27, 367]), (1,[37, 267]), (-1,[67, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,0,2,4,6⟩
def clause : Clause := [[(-1,[27, 467]), (1,[47, 267]), (-1,[67, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,3,6,8⟩
def clause : Clause := [[(-1,[37, 678]), (-1,[67, 378]), (1,[78, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,2,3,6,8⟩
def clause : Clause := [[(-1,[237, 678]), (-1,[267, 378]), (1,[278, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,3,4,6,8⟩
def clause : Clause := [[(-1,[347, 678]), (1,[367, 478]), (-1,[378, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 2 3 5 6
def clause : Clause := [[(-1,[235, 46]), (-1,[356, 24]), (-1,[256, 34]), (1,[236, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 4 2 5 6 8
def clause : Clause := [[(-1,[256, 48]), (-1,[568, 24]), (1,[268, 45]), (-1,[258, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 2 6 7 8
def clause : Clause := [[(1,[267, 48]), (-1,[678, 24]), (-1,[278, 46]), (-1,[268, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 5 0 3 7 8
def clause : Clause := [[(1,[37, 258]), (-1,[378, 25]), (-1,[78, 235]), (-1,[38, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 0 4 6 8
def clause : Clause := [[(-1,[46, 258]), (-1,[468, 25]), (1,[68, 245]), (-1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 7 0 4 6 8
def clause : Clause := [[(-1,[46, 278]), (-1,[468, 27]), (-1,[68, 247]), (1,[48, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 0 2 6 8
def clause : Clause := [[(-1,[26, 358]), (1,[268, 35]), (-1,[68, 235]), (-1,[28, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(-1,[67, 358]), (-1,[678, 35]), (1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 2 6 7 8
def clause : Clause := [[(-1,[267, 358]), (-1,[678, 235]), (1,[278, 356]), (-1,[268, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [[(-1,[25, 468]), (-1,[258, 46]), (1,[58, 246]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 7 0 2 5 8
def clause : Clause := [[(-1,[25, 678]), (-1,[258, 67]), (1,[58, 267]), (-1,[28, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 7 2 3 5 8
def clause : Clause := [[(-1,[235, 678]), (-1,[358, 267]), (1,[258, 367]), (-1,[238, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(-1,[256]), (-1,[267]), (1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (-1,[478]), (1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,2,8)]), (1,[(2,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,5,7) 6
def clause : Clause := [[(1,[257]), (-1,[256]), (-1,[567]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨2,0,4,6,7⟩
def clause : Clause := [[(1,[24, 267]), (-1,[26, 247]), (-1,[27, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨2,3,5,6,7⟩
def clause : Clause := [[(-1,[235, 267]), (1,[236, 257]), (-1,[237, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨2,5,6,7,8⟩
def clause : Clause := [[(-1,[256, 278]), (1,[257, 268]), (-1,[258, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨3,2,6,7,8⟩
def clause : Clause := [[(-1,[236, 378]), (1,[237, 368]), (-1,[238, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨5,2,3,4,7⟩
def clause : Clause := [[(1,[235, 457]), (-1,[245, 357]), (-1,[257, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨5,2,3,4,8⟩
def clause : Clause := [[(-1,[235, 458]), (-1,[245, 358]), (1,[258, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨6,0,2,3,7⟩
def clause : Clause := [[(-1,[26, 367]), (1,[36, 267]), (-1,[67, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨6,0,2,4,8⟩
def clause : Clause := [[(-1,[26, 468]), (-1,[46, 268]), (1,[68, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨6,0,2,7,8⟩
def clause : Clause := [[(-1,[26, 678]), (-1,[67, 268]), (1,[68, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨6,0,3,7,8⟩
def clause : Clause := [[(-1,[36, 678]), (-1,[67, 368]), (1,[68, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(-1,[56, 678]), (-1,[67, 568]), (1,[68, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨7,3,4,5,6⟩
def clause : Clause := [[(1,[347, 567]), (-1,[357, 467]), (-1,[367, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨7,3,5,6,8⟩
def clause : Clause := [[(-1,[357, 678]), (1,[367, 578]), (-1,[378, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨8,0,2,3,7⟩
def clause : Clause := [[(-1,[28, 378]), (1,[38, 278]), (-1,[78, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨8,0,3,6,7⟩
def clause : Clause := [[(-1,[38, 678]), (-1,[68, 378]), (1,[78, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 0 3 2 4 6 7
def clause : Clause := [[(-1,[246, 37]), (-1,[467, 23]), (1,[267, 34]), (-1,[247, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 0 3 5 6 7 8
def clause : Clause := [[(-1,[567, 38]), (-1,[678, 35]), (-1,[578, 36]), (1,[568, 37])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 0 4 2 3 6 7
def clause : Clause := [[(-1,[236, 47]), (-1,[367, 24]), (1,[267, 34]), (-1,[237, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 0 4 3 6 7 8
def clause : Clause := [[(1,[367, 48]), (-1,[678, 34]), (-1,[378, 46]), (-1,[368, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 0 4 5 6 7 8
def clause : Clause := [[(1,[567, 48]), (-1,[678, 45]), (-1,[578, 46]), (-1,[568, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 0 6 2 3 4 5
def clause : Clause := [[(-1,[234, 56]), (-1,[345, 26]), (1,[245, 36]), (-1,[235, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 0 6 2 3 5 8
def clause : Clause := [[(-1,[235, 68]), (-1,[358, 26]), (1,[258, 36]), (-1,[238, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(1,[345, 68]), (-1,[458, 36]), (-1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 0 6 4 5 7 8
def clause : Clause := [[(1,[457, 68]), (-1,[578, 46]), (-1,[478, 56]), (-1,[458, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 7 2 3 5 6
def clause : Clause := [[(-1,[235, 67]), (-1,[356, 27]), (-1,[256, 37]), (1,[236, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 0 7 2 3 5 8
def clause : Clause := [[(-1,[235, 78]), (-1,[358, 27]), (1,[258, 37]), (-1,[238, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 0 7 2 5 6 8
def clause : Clause := [[(-1,[256, 78]), (-1,[568, 27]), (1,[268, 57]), (-1,[258, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 0 8 3 4 5 7
def clause : Clause := [[(-1,[345, 78]), (-1,[457, 38]), (-1,[357, 48]), (1,[347, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 2 3 0 5 6 8
def clause : Clause := [[(-1,[56, 238]), (-1,[568, 23]), (-1,[68, 235]), (1,[58, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 2 3 0 5 7 8
def clause : Clause := [[(-1,[57, 238]), (-1,[578, 23]), (-1,[78, 235]), (1,[58, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 2 3 5 6 7 8
def clause : Clause := [[(-1,[567, 238]), (-1,[678, 235]), (-1,[578, 236]), (1,[568, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 4 5 6 7 8
def clause : Clause := [[(1,[567, 248]), (-1,[678, 245]), (-1,[578, 246]), (-1,[568, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 2 5 0 3 6 7
def clause : Clause := [[(1,[36, 257]), (-1,[367, 25]), (-1,[67, 235]), (-1,[37, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 5 0 6 7 8
def clause : Clause := [[(-1,[67, 258]), (-1,[678, 25]), (-1,[78, 256]), (1,[68, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 2 5 3 4 6 7
def clause : Clause := [[(1,[346, 257]), (-1,[467, 235]), (-1,[367, 245]), (-1,[347, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 5 3 6 7 8
def clause : Clause := [[(1,[367, 258]), (-1,[678, 235]), (1,[378, 256]), (-1,[368, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 7 0 3 4 6
def clause : Clause := [[(1,[34, 267]), (-1,[346, 27]), (-1,[46, 237]), (-1,[36, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 2 8 0 3 6 7
def clause : Clause := [[(-1,[36, 278]), (-1,[367, 28]), (-1,[67, 238]), (1,[37, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 7 8 0 2 5 6
def clause : Clause := [[(-1,[25, 678]), (-1,[256, 78]), (1,[56, 278]), (-1,[26, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(-1,[34]), (-1,[46]), (1,[36]), (1,[346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 5) (j := 1) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 2) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 2) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 2) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    signed_clause hs C38.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hS := p.triangle_spread (i := 5) (j := 1) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 2) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 2) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [3, 16], ⟨267, false, (153139/1000000)⟩⟩, ⟨.polynomial 0, [4, 28], ⟨367, false, (153139/1000000)⟩⟩, ⟨.polynomial 1, [5, 32, 23], ⟨236, false, (380989/1000000)⟩⟩, ⟨.polynomial 1, [6, 36, 33], ⟨356, false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [45, 41, 44, 43, 11], ⟨36, true, (131667/1000000)⟩⟩, ⟨.polynomial 3, [51, 33, 49, 37, 8], ⟨28, true, (52779/500000)⟩⟩, ⟨.polynomial 4, [52, 27, 1, 40, 15], ⟨236, true, (26771/200000)⟩⟩, ⟨.polynomial 5, [53, 26, 47, 39, 10], ⟨38, true, (243/2500)⟩⟩]
def state0 : List Endpoint := [⟨38, true, (243/2500)⟩, ⟨236, true, (26771/200000)⟩, ⟨28, true, (52779/500000)⟩, ⟨36, true, (131667/1000000)⟩, ⟨356, false, (566989/1000000)⟩, ⟨236, false, (380989/1000000)⟩, ⟨367, false, (153139/1000000)⟩, ⟨267, false, (153139/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 6, [42, 31, 40, 34, 12], ⟨358, true, (23039/200000)⟩⟩, ⟨.polynomial 7, [43, 25, 2, 29, 5], ⟨237, true, (33947/250000)⟩⟩, ⟨.polynomial 8, [54, 31, 50, 40, 13], ⟨56, true, (72623/500000)⟩⟩, ⟨.polynomial 9, [40, 2, 39, 31, 14], ⟨578, true, (32099/250000)⟩⟩, ⟨.polynomial 10, [54, 28, 47, 2, 11], ⟨37, true, (6947/50000)⟩⟩, ⟨.polynomial 11, [55, 26, 48, 44, 12], ⟨47, true, (28239/250000)⟩⟩, ⟨.polynomial 12, [1, 24, 49, 29, 12], ⟨78, true, (28171/200000)⟩⟩, ⟨.polynomial 13, [5, 25, 42, 30, 13], ⟨278, true, (6947/50000)⟩⟩]
def state1 : List Endpoint := [⟨278, true, (6947/50000)⟩, ⟨78, true, (28171/200000)⟩, ⟨47, true, (28239/250000)⟩, ⟨37, true, (6947/50000)⟩, ⟨578, true, (32099/250000)⟩, ⟨56, true, (72623/500000)⟩, ⟨237, true, (33947/250000)⟩, ⟨358, true, (23039/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [40, 26, 31, 29, 14], ⟨478, true, (28239/250000)⟩⟩, ⟨.polynomial 15, [51, 56, 38, 62, 47, 58, 14], ⟨45, true, (8903/25000)⟩⟩, ⟨.polynomial 16, [48, 56, 29, 63, 46, 57, 25], ⟨268, true, (19611/100000)⟩⟩, ⟨.polynomial 17, [29, 64, 3, 58, 0, 5, 18], ⟨48, true, (163301/500000)⟩⟩, ⟨.polynomial 18, [35, 64, 5, 54, 12, 49, 20], ⟨37, true, (83289/500000)⟩⟩, ⟨.polynomial 19, [60, 49, 33, 65, 1, 51, 23], ⟨68, true, (101263/500000)⟩⟩, ⟨.polynomial 20, [61, 6, 34, 64, 0, 53, 21], ⟨48, true, (376803/1000000)⟩⟩, ⟨.polynomial 21, [66, 14, 1, 57, 17, 44, 32], ⟨268, true, (206181/1000000)⟩⟩]
def state2 : List Endpoint := [⟨268, true, (206181/1000000)⟩, ⟨48, true, (376803/1000000)⟩, ⟨68, true, (101263/500000)⟩, ⟨37, true, (83289/500000)⟩, ⟨48, true, (163301/500000)⟩, ⟨268, true, (19611/100000)⟩, ⟨45, true, (8903/25000)⟩, ⟨478, true, (28239/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [59, 15, 34, 64, 2, 44, 20], ⟨78, true, (82973/500000)⟩⟩, ⟨.polynomial 23, [52, 16, 35, 59, 1, 45, 21], ⟨278, true, (83273/500000)⟩⟩, ⟨.polynomial 24, [8, 44, 15, 51, 65, 48, 34], ⟨456, true, (104041/500000)⟩⟩, ⟨.polynomial 25, [16, 44, 62, 49, 63, 45, 35], ⟨567, true, (60709/500000)⟩⟩, ⟨.polynomial 26, [10, 43, 42, 7, 5, 48, 33], ⟨347, true, (95441/1000000)⟩⟩, ⟨.polynomial 27, [73, 41, 57, 68, 23, 2, 34], ⟨246, true, (149839/1000000)⟩⟩, ⟨.polynomial 28, [74, 40, 58, 65, 24, 2, 35], ⟨267, true, (105307/1000000)⟩⟩, ⟨.polynomial 29, [65, 41, 22, 0, 63, 3, 31], ⟨367, true, (104803/1000000)⟩⟩]
def state3 : List Endpoint := [⟨367, true, (104803/1000000)⟩, ⟨267, true, (105307/1000000)⟩, ⟨246, true, (149839/1000000)⟩, ⟨347, true, (95441/1000000)⟩, ⟨567, true, (60709/500000)⟩, ⟨456, true, (104041/500000)⟩, ⟨278, true, (83273/500000)⟩, ⟨78, true, (82973/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨367, true, (104803/1000000)⟩, ⟨267, true, (105307/1000000)⟩, ⟨246, true, (149839/1000000)⟩, ⟨347, true, (95441/1000000)⟩, ⟨567, true, (60709/500000)⟩, ⟨456, true, (104041/500000)⟩, ⟨278, true, (83273/500000)⟩, ⟨78, true, (82973/500000)⟩, ⟨68, true, (101263/500000)⟩, ⟨478, true, (28239/250000)⟩, ⟨578, true, (32099/250000)⟩, ⟨56, true, (72623/500000)⟩, ⟨358, true, (23039/200000)⟩, ⟨38, true, (243/2500)⟩, ⟨28, true, (52779/500000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨258, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 10, 15, 20, 21, 23, 24, 26, 32, 33, 35, 36, 37, 38, 39, 42, 45, 46, 47, 52, 55, 58, 60, 62, 63, 64, 66, 67, 71, 72, 74, 75, 76, 78] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [11, 34, 4], ⟨57, true, (22479/62500)⟩⟩, ⟨.polynomial 31, [12, 20, 9], ⟨568, false, (528723/1000000)⟩⟩, ⟨.polynomial 32, [4, 32, 7], ⟨245, true, (450921/1000000)⟩⟩, ⟨.polynomial 33, [34, 9, 12], ⟨248, true, (186251/500000)⟩⟩, ⟨.polynomial 34, [34, 5, 8], ⟨257, true, (12789/40000)⟩⟩, ⟨.polynomial 35, [31, 5, 9], ⟨356, true, (319221/1000000)⟩⟩, ⟨.polynomial 36, [29, 15, 28], ⟨468, true, (74739/250000)⟩⟩, ⟨.polynomial 37, [11, 5, 29], ⟨578, false, (62861/200000)⟩⟩]
def state4 : List Endpoint := [⟨578, false, (62861/200000)⟩, ⟨468, true, (74739/250000)⟩, ⟨356, true, (319221/1000000)⟩, ⟨257, true, (12789/40000)⟩, ⟨248, true, (186251/500000)⟩, ⟨245, true, (450921/1000000)⟩, ⟨568, false, (528723/1000000)⟩, ⟨57, true, (22479/62500)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 37, [12, 18, 30], ⟨568, true, (171407/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,7, false⟩, [30, 14, 20, 44, 46, 40, 4], ⟨267, true, (61779/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [31, 15, 21, 45, 24, 6, 39], ⟨268, true, (241061/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [30, 2, 19, 22, 51, 44, 43], ⟨236, true, (231869/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [31, 22, 19, 11, 52, 45, 44], ⟨237, true, (103393/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,5, true⟩, [30, 7, 43, 1, 52, 49], ⟨56, true, (38457/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,8, true⟩, [31, 8, 44, 2, 28, 27, 33], ⟨68, false, (67981/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 2,3, true⟩, [32, 9, 45, 3, 32], ⟨236, false, (10649/31250)⟩⟩]
def state5 : List Endpoint := [⟨236, false, (10649/31250)⟩, ⟨68, false, (67981/200000)⟩, ⟨56, true, (38457/250000)⟩, ⟨237, true, (103393/500000)⟩, ⟨236, true, (231869/1000000)⟩, ⟨268, true, (241061/1000000)⟩, ⟨267, true, (61779/500000)⟩, ⟨568, true, (171407/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 3,5, true⟩, [33, 10, 46, 4, 33], ⟨356, false, (10703/25000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [34, 43, 12, 4, 31, 30, 36], ⟨78, false, (68353/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,3, true⟩, [35, 44, 13, 5, 35], ⟨237, false, (42533/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,5, false⟩, [36, 45, 14, 6, 36], ⟨257, false, (453203/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,8, true⟩, [37, 46, 15, 7, 52, 35], ⟨278, false, (339791/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [38, 47, 16, 8, 17, 48, 45], ⟨478, true, (797/6250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,8, true⟩, [39, 48, 17, 9, 51, 34], ⟨578, true, (134627/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [39, 1, 29, 54, 61, 58, 31], ⟨67, true, (108433/1000000)⟩⟩]
def state6 : List Endpoint := [⟨67, true, (108433/1000000)⟩, ⟨578, true, (134627/1000000)⟩, ⟨478, true, (797/6250)⟩, ⟨278, false, (339791/1000000)⟩, ⟨257, false, (453203/1000000)⟩, ⟨237, false, (42533/125000)⟩, ⟨78, false, (68353/200000)⟩, ⟨356, false, (10703/25000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,7,5), 6, 5,8, false⟩, [4, 28, 14, 54, 39, 16], ⟨568, false, (502763/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [8, 29, 25, 51, 65, 64, 63], ⟨27, true, (21913/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [9, 30, 26, 52, 53, 50, 19], ⟨478, true, (137739/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [2, 49, 4, 31, 60, 15, 59], ⟨237, true, (241357/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,8, false⟩, [3, 50, 5, 32, 57, 17], ⟨278, true, (48231/250000)⟩⟩, ⟨.polynomial 38, [5, 29], ⟨35, true, (360043/500000)⟩⟩, ⟨.polynomial 0, [20, 30], ⟨235, true, (735211/1000000)⟩⟩, ⟨.polynomial 0, [48, 31], ⟨267, false, (17667/125000)⟩⟩]
def state7 : List Endpoint := [⟨267, false, (17667/125000)⟩, ⟨235, true, (735211/1000000)⟩, ⟨35, true, (360043/500000)⟩, ⟨278, true, (48231/250000)⟩, ⟨237, true, (241357/1000000)⟩, ⟨478, true, (137739/1000000)⟩, ⟨27, true, (21913/200000)⟩, ⟨568, false, (502763/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 0, [49, 22], ⟨367, false, (122581/1000000)⟩⟩, ⟨.polynomial 39, [23, 55], ⟨258, true, (45213/62500)⟩⟩, ⟨.polynomial 40, [69, 20, 39], ⟨45, true, (45491/100000)⟩⟩, ⟨.polynomial 41, [7, 66, 38], ⟨234, true, (214899/500000)⟩⟩, ⟨.polynomial 42, [53, 8, 62], ⟨257, false, (52329/125000)⟩⟩, ⟨.polynomial 43, [67, 27, 41], ⟨257, true, (42247/125000)⟩⟩, ⟨.polynomial 43, [1, 68, 28], ⟨567, false, (101037/500000)⟩⟩, ⟨.polynomial 44, [62, 12, 61], ⟨468, true, (323739/1000000)⟩⟩]
def state8 : List Endpoint := [⟨468, true, (323739/1000000)⟩, ⟨567, false, (101037/500000)⟩, ⟨257, true, (42247/125000)⟩, ⟨257, false, (52329/125000)⟩, ⟨234, true, (214899/500000)⟩, ⟨45, true, (45491/100000)⟩, ⟨258, true, (45213/62500)⟩, ⟨367, false, (122581/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨468, true, (323739/1000000)⟩, ⟨567, false, (101037/500000)⟩, ⟨257, true, (42247/125000)⟩, ⟨257, false, (52329/125000)⟩, ⟨234, true, (214899/500000)⟩, ⟨45, true, (45491/100000)⟩, ⟨258, true, (45213/62500)⟩, ⟨367, false, (122581/1000000)⟩, ⟨267, false, (17667/125000)⟩, ⟨235, true, (735211/1000000)⟩, ⟨35, true, (360043/500000)⟩, ⟨278, true, (48231/250000)⟩, ⟨237, true, (241357/1000000)⟩, ⟨27, true, (21913/200000)⟩, ⟨67, true, (108433/1000000)⟩, ⟨578, true, (134627/1000000)⟩, ⟨278, false, (339791/1000000)⟩, ⟨237, false, (42533/125000)⟩, ⟨78, false, (68353/200000)⟩, ⟨236, false, (10649/31250)⟩, ⟨68, false, (67981/200000)⟩, ⟨267, true, (61779/500000)⟩, ⟨356, true, (319221/1000000)⟩, ⟨245, true, (450921/1000000)⟩, ⟨367, true, (104803/1000000)⟩, ⟨246, true, (149839/1000000)⟩, ⟨567, true, (60709/500000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 19, 21, 22, 24, 25, 30, 34, 37, 40, 42, 44, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 75, 78, 79, 80] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [26, 15, 33], ⟨568, true, (69809/200000)⟩⟩, ⟨.polynomial 3, [47, 7, 46, 43, 30], ⟨28, true, (10919/100000)⟩⟩, ⟨.polynomial 46, [46, 43, 15, 27, 10], ⟨24, true, (177351/1000000)⟩⟩, ⟨.polynomial 47, [12, 24, 15, 43, 6], ⟨236, true, (270613/1000000)⟩⟩, ⟨.polynomial 48, [44, 15, 10, 25, 7], ⟨268, true, (25637/100000)⟩⟩, ⟨.polynomial 6, [14, 43, 47, 44, 35], ⟨358, true, (60501/500000)⟩⟩, ⟨.polynomial 49, [2, 42, 48, 30, 23], ⟨368, true, (102607/1000000)⟩⟩, ⟨.polynomial 8, [52, 29, 17, 47, 36], ⟨56, true, (3141/20000)⟩⟩]
def state9 : List Endpoint := [⟨56, true, (3141/20000)⟩, ⟨368, true, (102607/1000000)⟩, ⟨358, true, (60501/500000)⟩, ⟨268, true, (25637/100000)⟩, ⟨236, true, (270613/1000000)⟩, ⟨24, true, (177351/1000000)⟩, ⟨28, true, (10919/100000)⟩, ⟨568, true, (69809/200000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [18, 43, 13, 2, 39], ⟨345, true, (27841/200000)⟩⟩, ⟨.polynomial 51, [32, 46, 11, 0, 38], ⟨457, true, (118173/1000000)⟩⟩, ⟨.polynomial 52, [19, 45, 33, 4, 37], ⟨345, true, (14647/100000)⟩⟩, ⟨.polynomial 53, [55, 35, 25, 7, 19], ⟨36, true, (11063/40000)⟩⟩, ⟨.polynomial 54, [56, 12, 55, 7, 32], ⟨246, true, (158721/1000000)⟩⟩, ⟨.polynomial 55, [33, 21, 57, 46, 27], ⟨268, false, (363283/1000000)⟩⟩, ⟨.polynomial 56, [2, 47, 28, 7, 21], ⟨68, true, (75149/250000)⟩⟩, ⟨.polynomial 56, [3, 48, 29, 8, 35], ⟨367, true, (21681/200000)⟩⟩]
def state10 : List Endpoint := [⟨367, true, (21681/200000)⟩, ⟨68, true, (75149/250000)⟩, ⟨268, false, (363283/1000000)⟩, ⟨246, true, (158721/1000000)⟩, ⟨36, true, (11063/40000)⟩, ⟨345, true, (14647/100000)⟩, ⟨457, true, (118173/1000000)⟩, ⟨345, true, (27841/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [36, 23, 30, 9, 49], ⟨36, false, (328387/1000000)⟩⟩, ⟨.polynomial 56, [37, 24, 5, 50, 31], ⟨368, false, (36761/250000)⟩⟩, ⟨.polynomial 57, [10, 51, 32, 17, 38], ⟨567, true, (77159/500000)⟩⟩, ⟨.polynomial 57, [39, 20, 11, 52, 33], ⟨568, false, (99749/200000)⟩⟩, ⟨.polynomial 10, [33, 4, 34, 32, 28], ⟨37, true, (53841/200000)⟩⟩, ⟨.polynomial 11, [34, 55, 35, 62, 29], ⟨47, true, (35861/250000)⟩⟩, ⟨.polynomial 12, [1, 55, 36, 58, 29], ⟨78, true, (286507/1000000)⟩⟩, ⟨.polynomial 12, [41, 30, 37, 59, 56], ⟨37, false, (342039/1000000)⟩⟩]
def state11 : List Endpoint := [⟨37, false, (342039/1000000)⟩, ⟨78, true, (286507/1000000)⟩, ⟨47, true, (35861/250000)⟩, ⟨37, true, (53841/200000)⟩, ⟨568, false, (99749/200000)⟩, ⟨567, true, (77159/500000)⟩, ⟨368, false, (36761/250000)⟩, ⟨36, false, (328387/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 13, [40, 31, 45, 60, 57], ⟨237, false, (324313/1000000)⟩⟩, ⟨.polynomial 58, [62, 59, 9, 15, 26], ⟨347, true, (26549/250000)⟩⟩, ⟨.polynomial 14, [0, 59, 62, 60, 33], ⟨478, true, (75563/500000)⟩⟩, ⟨.polynomial 59, [64, 60, 63, 8, 34], ⟨578, true, (37527/200000)⟩⟩, ⟨.polynomial 60, [26, 64, 5, 70, 44], ⟨38, true, (108301/1000000)⟩⟩, ⟨.polynomial 61, [0, 62, 14, 65, 47], ⟨368, true, (111267/1000000)⟩⟩, ⟨.polynomial 61, [48, 12, 1, 63, 15], ⟨378, false, (133677/1000000)⟩⟩, ⟨.polynomial 62, [18, 10, 65, 77, 72, 19, 39], ⟨34, true, (545501/1000000)⟩⟩]
def state12 : List Endpoint := [⟨34, true, (545501/1000000)⟩, ⟨378, false, (133677/1000000)⟩, ⟨368, true, (111267/1000000)⟩, ⟨38, true, (108301/1000000)⟩, ⟨578, true, (37527/200000)⟩, ⟨478, true, (75563/500000)⟩, ⟨347, true, (26549/250000)⟩, ⟨237, false, (324313/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 63, [13, 3, 65, 42, 4, 20, 8], ⟨568, true, (3171/8000)⟩⟩, ⟨.polynomial 63, [14, 4, 66, 43, 5, 21, 13], ⟨37, true, (135917/500000)⟩⟩, ⟨.polynomial 15, [43, 77, 56, 31, 74, 2, 53], ⟨45, true, (515659/1000000)⟩⟩, ⟨.polynomial 64, [31, 13, 19, 32, 47, 78, 43], ⟨34, true, (142373/250000)⟩⟩, ⟨.polynomial 65, [69, 0, 72, 79, 6, 14, 43], ⟨48, true, (25313/40000)⟩⟩, ⟨.polynomial 65, [44, 69, 73, 80, 7, 15, 70], ⟨34, false, (181969/250000)⟩⟩, ⟨.polynomial 66, [71, 3, 10, 81, 5, 16, 70], ⟨567, true, (162371/1000000)⟩⟩, ⟨.polynomial 67, [43, 31, 28, 83, 48, 82, 22], ⟨245, true, (455243/1000000)⟩⟩]
def state13 : List Endpoint := [⟨245, true, (455243/1000000)⟩, ⟨567, true, (162371/1000000)⟩, ⟨34, false, (181969/250000)⟩, ⟨48, true, (25313/40000)⟩, ⟨34, true, (142373/250000)⟩, ⟨45, true, (515659/1000000)⟩, ⟨37, true, (135917/500000)⟩, ⟨568, true, (3171/8000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨245, true, (455243/1000000)⟩, ⟨567, true, (162371/1000000)⟩, ⟨34, false, (181969/250000)⟩, ⟨48, true, (25313/40000)⟩, ⟨37, true, (135917/500000)⟩, ⟨568, true, (3171/8000)⟩, ⟨378, false, (133677/1000000)⟩, ⟨368, true, (111267/1000000)⟩, ⟨38, true, (108301/1000000)⟩, ⟨578, true, (37527/200000)⟩, ⟨478, true, (75563/500000)⟩, ⟨237, false, (324313/1000000)⟩, ⟨37, false, (342039/1000000)⟩, ⟨78, true, (286507/1000000)⟩, ⟨36, false, (328387/1000000)⟩, ⟨367, true, (21681/200000)⟩, ⟨68, true, (75149/250000)⟩, ⟨268, false, (363283/1000000)⟩, ⟨246, true, (158721/1000000)⟩, ⟨56, true, (3141/20000)⟩, ⟨358, true, (60501/500000)⟩, ⟨28, true, (10919/100000)⟩, ⟨468, true, (323739/1000000)⟩, ⟨257, false, (52329/125000)⟩, ⟨367, false, (122581/1000000)⟩, ⟨267, false, (17667/125000)⟩, ⟨235, true, (735211/1000000)⟩, ⟨27, true, (21913/200000)⟩, ⟨67, true, (108433/1000000)⟩, ⟨236, false, (10649/31250)⟩, ⟨356, true, (319221/1000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 23, 24, 25, 26, 27, 32, 34, 38, 40, 43, 47, 48, 49, 53, 54, 59, 62, 67, 68, 71, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 68, [31, 14, 20, 44, 42, 19, 26], ⟨68, false, (339721/1000000)⟩⟩, ⟨.polynomial 68, [27, 17, 21, 45, 43, 20, 32], ⟨36, true, (73529/250000)⟩⟩, ⟨.polynomial 69, [38, 0, 22, 45, 41, 21, 1], ⟨345, true, (156633/1000000)⟩⟩, ⟨.polynomial 70, [12, 46, 13, 22, 39, 31, 2], ⟨457, true, (75457/500000)⟩⟩, ⟨.polynomial 71, [30, 32, 34, 31, 44, 8, 33], ⟨57, true, (410769/1000000)⟩⟩, ⟨.polynomial 72, [31, 18, 25, 32, 47, 0, 17], ⟨258, true, (766293/1000000)⟩⟩, ⟨.polynomial 72, [32, 19, 26, 33, 48, 1, 37], ⟨37, true, (12491/40000)⟩⟩, ⟨.polynomial 73, [47, 20, 12, 34, 1, 35, 24], ⟨57, true, (210807/500000)⟩⟩]
def state14 : List Endpoint := [⟨57, true, (210807/500000)⟩, ⟨37, true, (12491/40000)⟩, ⟨258, true, (766293/1000000)⟩, ⟨57, true, (410769/1000000)⟩, ⟨457, true, (75457/500000)⟩, ⟨345, true, (156633/1000000)⟩, ⟨36, true, (73529/250000)⟩, ⟨68, false, (339721/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 74, [5, 21, 4, 16, 46, 11, 41], ⟨347, true, (4281/31250)⟩⟩, ⟨.polynomial 75, [42, 38, 28, 51, 14, 55, 35], ⟨68, false, (42031/125000)⟩⟩, ⟨.polynomial 75, [29, 52, 15, 56, 26, 36, 43], ⟨236, true, (310863/1000000)⟩⟩, ⟨.polynomial 76, [44, 22, 3, 53, 20, 57, 37], ⟨78, false, (309569/1000000)⟩⟩, ⟨.polynomial 76, [4, 54, 21, 58, 25, 38, 45], ⟨237, true, (38121/125000)⟩⟩, ⟨.polynomial 77, [14, 55, 47, 39, 22, 2, 24], ⟨568, true, (437243/1000000)⟩⟩, ⟨.polynomial 78, [48, 14, 23, 32, 0, 55, 46], ⟨567, true, (34177/200000)⟩⟩, ⟨.polynomial 79, [30, 60, 43, 41, 8, 55, 38], ⟨36, true, (30141/100000)⟩⟩]
def state15 : List Endpoint := [⟨36, true, (30141/100000)⟩, ⟨567, true, (34177/200000)⟩, ⟨568, true, (437243/1000000)⟩, ⟨237, true, (38121/125000)⟩, ⟨78, false, (309569/1000000)⟩, ⟨236, true, (310863/1000000)⟩, ⟨68, false, (42031/125000)⟩, ⟨347, true, (4281/31250)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 79, [31, 61, 44, 42, 9, 56, 30], ⟨257, true, (192121/500000)⟩⟩, ⟨.polynomial 79, [31, 40, 32, 62, 45, 43, 10], ⟨256, false, (25833/200000)⟩⟩, ⟨.polynomial 18, [55, 63, 31, 44, 26, 1, 30], ⟨258, true, (156239/200000)⟩⟩, ⟨.polynomial 19, [62, 0, 41, 64, 22, 59, 9], ⟨245, true, (109157/200000)⟩⟩, ⟨.polynomial 80, [48, 1, 54, 65, 33, 60, 43], ⟨68, true, (75421/250000)⟩⟩, ⟨.polynomial 81, [56, 47, 36, 1, 12, 61, 44], ⟨346, true, (335093/1000000)⟩⟩, ⟨.polynomial 82, [56, 48, 29, 5, 28, 4, 53], ⟨367, true, (111829/1000000)⟩⟩, ⟨.polynomial 83, [1, 50, 66, 10, 7, 64, 48], ⟨34, true, (658767/1000000)⟩⟩]
def state16 : List Endpoint := [⟨34, true, (658767/1000000)⟩, ⟨367, true, (111829/1000000)⟩, ⟨346, true, (335093/1000000)⟩, ⟨68, true, (75421/250000)⟩, ⟨245, true, (109157/200000)⟩, ⟨258, true, (156239/200000)⟩, ⟨256, false, (25833/200000)⟩, ⟨257, true, (192121/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨34, true, (658767/1000000)⟩, ⟨367, true, (111829/1000000)⟩, ⟨68, true, (75421/250000)⟩, ⟨36, true, (30141/100000)⟩, ⟨567, true, (34177/200000)⟩, ⟨237, true, (38121/125000)⟩, ⟨78, false, (309569/1000000)⟩, ⟨34, false, (181969/250000)⟩, ⟨38, true, (108301/1000000)⟩, ⟨578, true, (37527/200000)⟩, ⟨37, false, (342039/1000000)⟩, ⟨78, true, (286507/1000000)⟩, ⟨268, false, (363283/1000000)⟩, ⟨358, true, (60501/500000)⟩, ⟨28, true, (10919/100000)⟩, ⟨367, false, (122581/1000000)⟩, ⟨267, false, (17667/125000)⟩, ⟨235, true, (735211/1000000)⟩, ⟨27, true, (21913/200000)⟩, ⟨67, true, (108433/1000000)⟩, ⟨356, true, (319221/1000000)⟩, ⟨58, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩]
theorem retainChecked17 : references state16 [0, 1, 3, 8, 9, 11, 12, 26, 32, 33, 36, 37, 41, 44, 45, 48, 49, 50, 51, 52, 54, 57, 58, 62, 64, 65, 66, 67, 68, 69] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 83, [7, 16, 27, 5, 3, 25, 18], ⟨346, false, (424241/1000000)⟩⟩, ⟨.polynomial 84, [11, 13, 2, 15, 20, 27, 4], ⟨278, false, (84571/250000)⟩⟩, ⟨.polynomial 21, [30, 15, 4, 19, 16, 22, 14], ⟨35, true, (73747/100000)⟩⟩, ⟨.polynomial 22, [22, 16, 25, 0, 5, 26, 9], ⟨356, true, (354563/1000000)⟩⟩, ⟨.polynomial 85, [25, 19, 17, 23, 12, 8, 26], ⟨35, false, (203801/250000)⟩⟩, ⟨.polynomial 86, [34, 27, 29, 16, 33, 14, 3], ⟨56, true, (4363/25000)⟩⟩, ⟨.polynomial 87, [6, 33, 5], ⟨36, true, (163763/500000)⟩⟩, ⟨.polynomial 88, [0, 1, 3], ⟨35, true, (856609/1000000)⟩⟩]
def state17 : List Endpoint := [⟨35, true, (856609/1000000)⟩, ⟨36, true, (163763/500000)⟩, ⟨56, true, (4363/25000)⟩, ⟨35, false, (203801/250000)⟩, ⟨356, true, (354563/1000000)⟩, ⟨35, true, (73747/100000)⟩, ⟨278, false, (84571/250000)⟩, ⟨346, false, (424241/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hCFQ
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
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  exact false_of_endpoints (index := areaIndex (0,3,5))
    (l := 0) (u := 3) (low := (856609/1000000)) (high := (203801/250000))
    hstate17 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  exact Stage0.excluded p hc hbox hAFP hAEP hBEQ hBFP hCFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpmmp
