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

/-! The scalar contradiction of the HA/RE route BoundsRpppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRpppmm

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,4,2) false, Bracket.fact (6,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (7,0,5) false, Bracket.fact (2,7,4) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,9) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, base_holds p hc⟩⟩⟩⟩⟩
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
  let tb11 := (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (7,0,5) false) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: (Bracket.fact (2,6,8) false) :: tb3
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨5, .central true, .hull 3, .hull 4, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩]) ht3 (by rfl)
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,4,2) false) :: (Bracket.fact (6,4,0) false) :: tb11
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨346, false, (11653351101/15750250000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨46, false, (84237837781/173252750000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (279/1000)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,4,6) true (11653351101/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 6 true
              [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3])] ((11653351101/15750250000))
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,4,1,6,9⟩
def clause : Clause := [[(-1,[14, 69]), (-1,[46, 19]), (1,[49, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,0,3,6,8⟩
def clause : Clause := [[(-1,[34, 468]), (-1,[46, 348]), (1,[48, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,0,1,6,7⟩
def clause : Clause := [[(-1,[14, 467]), (1,[46, 147]), (-1,[47, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,3,4,6⟩
def clause : Clause := [[(1,[13, 146]), (-1,[14, 136]), (-1,[16, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (-1,[136, 149]), (1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨6,0,4,1,7⟩
def clause : Clause := [[(-1,[46, 167]), (-1,[16, 467]), (1,[67, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 4 2 1 6 8
def clause : Clause := [[(-1,[126, 48]), (-1,[168, 24]), (1,[268, 14]), (-1,[128, 46])]]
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
def rel : Relation := Relation.six 6 7 0 4 1 9
def clause : Clause := [[(1,[14, 679]), (-1,[149, 67]), (-1,[19, 467]), (-1,[49, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(1,[46]), (-1,[67]), (-1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.supportPent (4,8,2,0,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.supportPent (4,8,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,4,9)]), (-1,[(4,6,7)]), (-1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (0,4,6) 7
def clause : Clause := [[(1,[46]), (-1,[47]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (1,[124, 36]), (-1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨0,3,4,1,6⟩
def clause : Clause := [[(-1,[34, 16]), (-1,[13, 46]), (1,[36, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.supportQuad (4,0,1,9) [6, 7] false 2
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(-1,[46, 128]), (-1,[468, 12]), (1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.supportPent (2,3,8,7,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C39

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,2,0,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C24.terms (by
      have hS := p.triangle_spread (i := 0) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 0) (W 4) (W 9) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C24.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (4,0,1,9) [6, 7] false 2 (by decide +kernel) (by decide +kernel),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,7,6) true (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 39, 34], ⟨146, false, (380989/1000000)⟩⟩, ⟨.polynomial 1, [41, 33, 40, 34, 7], ⟨16, true, (107811/1000000)⟩⟩, ⟨.polynomial 2, [33, 30, 32, 31, 3], ⟨234, true, (108087/1000000)⟩⟩, ⟨.polynomial 3, [44, 18, 42, 26, 3], ⟨48, true, (141743/1000000)⟩⟩, ⟨.polynomial 4, [44, 20, 42, 21, 11], ⟨147, true, (37633/250000)⟩⟩, ⟨.polynomial 5, [45, 26, 3, 29, 14], ⟨146, true, (33849/200000)⟩⟩, ⟨.polynomial 6, [46, 20, 39, 26, 11], ⟨149, true, (23039/200000)⟩⟩, ⟨.polynomial 7, [31, 18, 28, 0, 6], ⟨139, true, (134893/1000000)⟩⟩]
def state0 : List Endpoint := [⟨139, true, (134893/1000000)⟩, ⟨149, true, (23039/200000)⟩, ⟨146, true, (33849/200000)⟩, ⟨147, true, (37633/250000)⟩, ⟨48, true, (141743/1000000)⟩, ⟨234, true, (108087/1000000)⟩, ⟨16, true, (107811/1000000)⟩, ⟨146, false, (380989/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [47, 21, 6, 24, 7], ⟨67, true, (94421/1000000)⟩⟩, ⟨.polynomial 9, [40, 48, 30, 54, 35, 50, 17], ⟨236, true, (158159/1000000)⟩⟩, ⟨.polynomial 10, [36, 6, 22, 55, 35, 49, 18], ⟨268, true, (70363/500000)⟩⟩, ⟨.polynomial 11, [50, 3, 43, 35, 48, 32, 20], ⟨469, true, (216453/1000000)⟩⟩, ⟨.polynomial 12, [48, 4, 44, 34, 47, 33, 21], ⟨569, true, (119959/1000000)⟩⟩, ⟨.polynomial 13, [6, 4, 46, 29, 50, 26, 21], ⟨679, true, (22329/200000)⟩⟩, ⟨.polynomial 14, [22, 12, 8], ⟨46, false, (475933/1000000)⟩⟩, ⟨.polynomial 15, [23, 53, 10], ⟨17, false, (509457/1000000)⟩⟩]
def state1 : List Endpoint := [⟨17, false, (509457/1000000)⟩, ⟨46, false, (475933/1000000)⟩, ⟨679, true, (22329/200000)⟩, ⟨569, true, (119959/1000000)⟩, ⟨469, true, (216453/1000000)⟩, ⟨268, true, (70363/500000)⟩, ⟨236, true, (158159/1000000)⟩, ⟨67, true, (94421/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [54, 7, 32], ⟨46, true, (280421/1000000)⟩⟩, ⟨.polynomial 17, [53, 49, 4], ⟨59, true, (305959/1000000)⟩⟩, ⟨.polynomial 18, [16, 9, 31], ⟨17, true, (4613/15625)⟩⟩, ⟨.polynomial 19, [9, 45, 40], ⟨123, true, (344159/1000000)⟩⟩, ⟨.polynomial 20, [22, 46, 14], ⟨246, false, (2457/4000)⟩⟩, ⟨.polynomial 21, [47, 10, 33], ⟨128, true, (163363/500000)⟩⟩, ⟨.polynomial 22, [37, 7], ⟨48, true, (373/2500)⟩⟩, ⟨.polynomial 23, [38, 2], ⟨248, true, (111477/1000000)⟩⟩]
def state2 : List Endpoint := [⟨248, true, (111477/1000000)⟩, ⟨48, true, (373/2500)⟩, ⟨128, true, (163363/500000)⟩, ⟨246, false, (2457/4000)⟩, ⟨123, true, (344159/1000000)⟩, ⟨17, true, (4613/15625)⟩, ⟨59, true, (305959/1000000)⟩, ⟨46, true, (280421/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [32, 18, 22, 7, 70, 21, 4], ⟨236, true, (94347/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [33, 19, 23, 8, 67, 1, 3], ⟨268, true, (182687/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [34, 20, 24, 9, 8, 44, 40], ⟨569, true, (28173/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [35, 22, 8, 65, 72, 56], ⟨247, true, (58917/500000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 5,9, false⟩, [13, 44, 19, 66, 10, 46, 1], ⟨579, true, (71983/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,1, true⟩, [35, 17, 61, 12, 69, 62], ⟨16, true, (1687/15625)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [14, 43, 21, 0, 12, 44, 1], ⟨569, true, (35669/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [34, 50, 58, 3, 74, 14, 67], ⟨67, true, (118261/1000000)⟩⟩]
def state3 : List Endpoint := [⟨67, true, (118261/1000000)⟩, ⟨569, true, (35669/250000)⟩, ⟨16, true, (1687/15625)⟩, ⟨579, true, (71983/500000)⟩, ⟨247, true, (58917/500000)⟩, ⟨569, true, (28173/200000)⟩, ⟨268, true, (182687/1000000)⟩, ⟨236, true, (94347/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨67, true, (118261/1000000)⟩, ⟨569, true, (35669/250000)⟩, ⟨16, true, (1687/15625)⟩, ⟨268, true, (182687/1000000)⟩, ⟨236, true, (94347/500000)⟩, ⟨248, true, (111477/1000000)⟩, ⟨48, true, (373/2500)⟩, ⟨679, true, (22329/200000)⟩, ⟨149, true, (23039/200000)⟩, ⟨146, true, (33849/200000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 6, 7, 8, 9, 18, 25, 26, 33, 34, 35, 36, 38, 40, 41, 42, 44, 45, 46, 47, 48, 50, 51, 53, 55, 56, 58, 59, 61, 62, 64, 65, 68, 70, 72, 73, 74, 75, 76, 77, 78] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 24, [22, 7], ⟨49, true, (142299/200000)⟩⟩, ⟨.polynomial 0, [16, 3, 10], ⟨46, false, (7434/15625)⟩⟩, ⟨.polynomial 25, [37, 2, 24], ⟨46, true, (304261/1000000)⟩⟩, ⟨.polynomial 26, [37, 35, 4], ⟨59, true, (82169/250000)⟩⟩, ⟨.polynomial 27, [8, 32, 29], ⟨123, true, (187347/500000)⟩⟩, ⟨.polynomial 28, [33, 8, 23], ⟨128, true, (368687/1000000)⟩⟩, ⟨.polynomial 1, [42, 38, 3, 39, 20], ⟨16, true, (11061/100000)⟩⟩, ⟨.polynomial 2, [2, 12, 38, 37, 17], ⟨234, true, (126987/1000000)⟩⟩]
def state4 : List Endpoint := [⟨234, true, (126987/1000000)⟩, ⟨16, true, (11061/100000)⟩, ⟨128, true, (368687/1000000)⟩, ⟨123, true, (187347/500000)⟩, ⟨59, true, (82169/250000)⟩, ⟨46, true, (304261/1000000)⟩, ⟨46, false, (7434/15625)⟩, ⟨49, true, (142299/200000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 4, [44, 30, 43, 17, 6], ⟨147, true, (84369/500000)⟩⟩, ⟨.polynomial 5, [45, 34, 2, 36, 25], ⟨146, true, (1711/10000)⟩⟩, ⟨.polynomial 9, [5, 7, 35, 51, 38, 47, 25], ⟨236, true, (103093/500000)⟩⟩, ⟨.polynomial 10, [39, 17, 29, 52, 5, 8, 26], ⟨268, true, (187247/1000000)⟩⟩, ⟨.polynomial 29, [4, 5, 39, 51, 7, 9, 23], ⟨36, true, (96253/500000)⟩⟩, ⟨.polynomial 13, [21, 13, 46, 35, 12, 32, 28], ⟨679, true, (117453/1000000)⟩⟩, ⟨.polynomial 30, [1, 7, 39], ⟨13, true, (99029/250000)⟩⟩, ⟨.polynomial 14, [30, 8, 5], ⟨46, false, (471279/1000000)⟩⟩]
def state5 : List Endpoint := [⟨46, false, (471279/1000000)⟩, ⟨13, true, (99029/250000)⟩, ⟨679, true, (117453/1000000)⟩, ⟨36, true, (96253/500000)⟩, ⟨268, true, (187247/1000000)⟩, ⟨236, true, (103093/500000)⟩, ⟨146, true, (1711/10000)⟩, ⟨147, true, (84369/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 15, [31, 51, 7], ⟨17, false, (491251/1000000)⟩⟩, ⟨.polynomial 18, [10, 17, 36], ⟨17, true, (321871/1000000)⟩⟩, ⟨.polynomial 19, [7, 46, 43], ⟨123, true, (196093/500000)⟩⟩, ⟨.polynomial 20, [30, 47, 9], ⟨246, false, (122479/200000)⟩⟩, ⟨.polynomial 21, [48, 8, 38], ⟨128, true, (373247/1000000)⟩⟩, ⟨.polynomial 23, [42, 1], ⟨248, true, (111983/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,3, false⟩, [37, 12, 15, 19, 59, 7], ⟨36, true, (100807/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [38, 13, 16, 20, 65, 15, 4], ⟨236, true, (43777/200000)⟩⟩]
def state6 : List Endpoint := [⟨236, true, (43777/200000)⟩, ⟨36, true, (100807/500000)⟩, ⟨248, true, (111983/1000000)⟩, ⟨128, true, (373247/1000000)⟩, ⟨246, false, (122479/200000)⟩, ⟨123, true, (196093/500000)⟩, ⟨17, true, (321871/1000000)⟩, ⟨17, false, (491251/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [39, 14, 17, 21, 62, 2, 3], ⟨268, true, (52257/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [40, 15, 18, 22, 21, 48, 45], ⟨569, true, (18319/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [41, 17, 8, 61, 67, 56], ⟨247, true, (121719/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,1, false⟩, [11, 49, 27, 62, 63, 17], ⟨147, true, (85357/500000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 5,9, false⟩, [12, 50, 28, 63, 24, 51, 2], ⟨579, true, (75037/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [12, 48, 29, 22, 25, 49, 0], ⟨569, true, (150467/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [43, 55, 58, 6, 22, 41], ⟨246, false, (122317/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [43, 55, 60, 4, 70, 28, 65], ⟨67, true, (60737/500000)⟩⟩]
def state7 : List Endpoint := [⟨67, true, (60737/500000)⟩, ⟨246, false, (122317/200000)⟩, ⟨569, true, (150467/1000000)⟩, ⟨579, true, (75037/500000)⟩, ⟨147, true, (85357/500000)⟩, ⟨247, true, (121719/1000000)⟩, ⟨569, true, (18319/125000)⟩, ⟨268, true, (52257/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 24, [54, 18], ⟨49, true, (717303/1000000)⟩⟩, ⟨.polynomial 31, [10, 26, 58], ⟨13, true, (50653/125000)⟩⟩, ⟨.polynomial 32, [49, 69, 6], ⟨17, false, (19571/40000)⟩⟩, ⟨.polynomial 25, [70, 3, 57], ⟨46, true, (153737/500000)⟩⟩, ⟨.polynomial 26, [70, 68, 6], ⟨59, true, (336467/1000000)⟩⟩, ⟨.polynomial 27, [13, 65, 62], ⟨123, true, (80977/200000)⟩⟩, ⟨.polynomial 28, [66, 13, 56], ⟨128, true, (98757/250000)⟩⟩, ⟨.polynomial 33, [76, 32, 5, 3, 54], ⟨36, true, (207023/1000000)⟩⟩]
def state8 : List Endpoint := [⟨36, true, (207023/1000000)⟩, ⟨128, true, (98757/250000)⟩, ⟨123, true, (80977/200000)⟩, ⟨59, true, (336467/1000000)⟩, ⟨46, true, (153737/500000)⟩, ⟨17, false, (19571/40000)⟩, ⟨13, true, (50653/125000)⟩, ⟨49, true, (717303/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨36, true, (207023/1000000)⟩, ⟨128, true, (98757/250000)⟩, ⟨123, true, (80977/200000)⟩, ⟨59, true, (336467/1000000)⟩, ⟨46, true, (153737/500000)⟩, ⟨17, false, (19571/40000)⟩, ⟨49, true, (717303/1000000)⟩, ⟨67, true, (60737/500000)⟩, ⟨246, false, (122317/200000)⟩, ⟨569, true, (150467/1000000)⟩, ⟨147, true, (85357/500000)⟩, ⟨248, true, (111983/1000000)⟩, ⟨149, true, (23039/200000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 18, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 1, [39, 35, 4, 36, 17], ⟨16, true, (55483/500000)⟩⟩, ⟨.polynomial 2, [3, 12, 35, 34, 14], ⟨234, true, (32813/250000)⟩⟩, ⟨.polynomial 34, [46, 12, 40, 35, 20], ⟨247, true, (6107/50000)⟩⟩, ⟨.polynomial 5, [42, 31, 2, 33, 22], ⟨146, true, (21417/125000)⟩⟩, ⟨.polynomial 9, [6, 8, 32, 48, 35, 44, 22], ⟨236, true, (220113/1000000)⟩⟩, ⟨.polynomial 13, [17, 12, 41, 30, 11, 27, 23], ⟨679, true, (59331/500000)⟩⟩, ⟨.polynomial 30, [6, 5, 34], ⟨13, true, (410989/1000000)⟩⟩, ⟨.polynomial 14, [25, 6, 3], ⟨46, false, (470687/1000000)⟩⟩]
def state9 : List Endpoint := [⟨46, false, (470687/1000000)⟩, ⟨13, true, (410989/1000000)⟩, ⟨679, true, (59331/500000)⟩, ⟨236, true, (220113/1000000)⟩, ⟨146, true, (21417/125000)⟩, ⟨247, true, (6107/50000)⟩, ⟨234, true, (32813/250000)⟩, ⟨16, true, (55483/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 19, [3, 39, 36], ⟨123, true, (406113/1000000)⟩⟩, ⟨.polynomial 23, [33, 17], ⟨248, true, (28051/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,3, false⟩, [28, 6, 9, 14, 50, 3], ⟨36, true, (209511/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [29, 7, 10, 15, 56, 9, 2], ⟨236, true, (226493/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [30, 8, 11, 16, 53, 2, 13], ⟨268, true, (219159/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,1, false⟩, [5, 38, 20, 51, 52, 9], ⟨147, true, (5343/31250)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 5,9, false⟩, [6, 39, 21, 52, 17, 40, 23], ⟨579, true, (152459/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [20, 37, 22, 14, 18, 38, 0], ⟨569, true, (76381/500000)⟩⟩]
def state10 : List Endpoint := [⟨569, true, (76381/500000)⟩, ⟨579, true, (152459/1000000)⟩, ⟨147, true, (5343/31250)⟩, ⟨268, true, (219159/1000000)⟩, ⟨236, true, (226493/1000000)⟩, ⟨36, true, (209511/1000000)⟩, ⟨248, true, (28051/250000)⟩, ⟨123, true, (406113/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [32, 44, 47, 4, 14, 30], ⟨246, false, (76373/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [32, 44, 49, 14, 59, 21, 54], ⟨67, true, (121907/1000000)⟩⟩, ⟨.polynomial 24, [43, 12], ⟨49, true, (44907/62500)⟩⟩, ⟨.polynomial 31, [8, 18, 47], ⟨13, true, (413477/1000000)⟩⟩, ⟨.polynomial 32, [38, 58, 6], ⟨17, false, (489013/1000000)⟩⟩, ⟨.polynomial 25, [59, 3, 46], ⟨46, true, (307907/1000000)⟩⟩, ⟨.polynomial 26, [59, 57, 6], ⟨59, true, (169381/500000)⟩⟩, ⟨.polynomial 27, [11, 54, 51], ⟨123, true, (412493/1000000)⟩⟩]
def state11 : List Endpoint := [⟨123, true, (412493/1000000)⟩, ⟨59, true, (169381/500000)⟩, ⟨46, true, (307907/1000000)⟩, ⟨17, false, (489013/1000000)⟩, ⟨13, true, (413477/1000000)⟩, ⟨49, true, (44907/62500)⟩, ⟨67, true, (121907/1000000)⟩, ⟨246, false, (76373/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 28, [55, 11, 45], ⟨128, true, (405159/1000000)⟩⟩, ⟨.polynomial 33, [65, 24, 5, 3, 43], ⟨36, true, (42153/200000)⟩⟩, ⟨.polynomial 1, [65, 61, 4, 62, 43], ⟨16, true, (55507/500000)⟩⟩, ⟨.polynomial 2, [3, 17, 61, 60, 40], ⟨234, true, (132379/1000000)⟩⟩, ⟨.polynomial 34, [72, 14, 66, 61, 46], ⟨247, true, (30549/250000)⟩⟩, ⟨.polynomial 5, [68, 57, 2, 59, 48], ⟨146, true, (21421/125000)⟩⟩, ⟨.polynomial 13, [42, 12, 66, 55, 11, 52, 48], ⟨679, true, (118877/1000000)⟩⟩, ⟨.polynomial 30, [5, 4, 59], ⟨13, true, (414779/1000000)⟩⟩]
def state12 : List Endpoint := [⟨13, true, (414779/1000000)⟩, ⟨679, true, (118877/1000000)⟩, ⟨146, true, (21421/125000)⟩, ⟨247, true, (30549/250000)⟩, ⟨234, true, (132379/1000000)⟩, ⟨16, true, (55507/500000)⟩, ⟨36, true, (42153/200000)⟩, ⟨128, true, (405159/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 14, [50, 5, 2], ⟨46, false, (470607/1000000)⟩⟩, ⟨.polynomial 35, [14, 51], ⟨149, true, (23071/200000)⟩⟩, ⟨.polynomial 23, [58, 17], ⟨248, true, (7023/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,3, false⟩, [53, 5, 8, 13, 75, 3], ⟨36, true, (42263/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [54, 6, 9, 14, 81, 8, 12], ⟨236, true, (4589/20000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [55, 7, 10, 15, 78, 2, 12], ⟨268, true, (223501/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,1, false⟩, [5, 63, 20, 76, 77, 8], ⟨147, true, (171011/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 5,9, false⟩, [6, 64, 21, 77, 16, 65, 23], ⟨579, true, (4793/31250)⟩⟩]
def state13 : List Endpoint := [⟨579, true, (4793/31250)⟩, ⟨147, true, (171011/1000000)⟩, ⟨268, true, (223501/1000000)⟩, ⟨236, true, (4589/20000)⟩, ⟨36, true, (42263/200000)⟩, ⟨248, true, (7023/62500)⟩, ⟨149, true, (23071/200000)⟩, ⟨46, false, (470607/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨579, true, (4793/31250)⟩, ⟨147, true, (171011/1000000)⟩, ⟨268, true, (223501/1000000)⟩, ⟨236, true, (4589/20000)⟩, ⟨36, true, (42263/200000)⟩, ⟨248, true, (7023/62500)⟩, ⟨149, true, (23071/200000)⟩, ⟨679, true, (118877/1000000)⟩, ⟨247, true, (30549/250000)⟩, ⟨234, true, (132379/1000000)⟩, ⟨16, true, (55507/500000)⟩, ⟨59, true, (169381/500000)⟩, ⟨46, true, (307907/1000000)⟩, ⟨17, false, (489013/1000000)⟩, ⟨67, true, (121907/1000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 17, 18, 19, 22, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [13, 24, 14, 10, 11, 25, 0], ⟨569, true, (30689/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [19, 31, 34, 4, 10, 17], ⟨246, false, (24433/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [19, 31, 36, 10, 46, 14, 41], ⟨67, true, (24393/200000)⟩⟩, ⟨.polynomial 24, [30, 10], ⟨49, true, (718727/1000000)⟩⟩, ⟨.polynomial 31, [8, 14, 34], ⟨13, true, (415329/1000000)⟩⟩, ⟨.polynomial 32, [25, 45, 6], ⟨17, false, (244489/500000)⟩⟩, ⟨.polynomial 25, [46, 3, 33], ⟨46, true, (61593/200000)⟩⟩, ⟨.polynomial 26, [46, 44, 6], ⟨59, true, (67889/200000)⟩⟩]
def state14 : List Endpoint := [⟨59, true, (67889/200000)⟩, ⟨46, true, (61593/200000)⟩, ⟨17, false, (244489/500000)⟩, ⟨13, true, (415329/1000000)⟩, ⟨49, true, (718727/1000000)⟩, ⟨67, true, (24393/200000)⟩, ⟨246, false, (24433/40000)⟩, ⟨569, true, (30689/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 27, [11, 41, 38], ⟨123, true, (8309/20000)⟩⟩, ⟨.polynomial 28, [42, 11, 32], ⟨128, true, (409501/1000000)⟩⟩, ⟨.polynomial 33, [52, 20, 5, 3, 30], ⟨36, true, (52893/250000)⟩⟩, ⟨.polynomial 1, [52, 48, 4, 49, 30], ⟨16, true, (5551/50000)⟩⟩, ⟨.polynomial 2, [3, 17, 48, 47, 27], ⟨234, true, (132857/1000000)⟩⟩, ⟨.polynomial 34, [59, 14, 53, 48, 33], ⟨247, true, (30551/250000)⟩⟩, ⟨.polynomial 5, [55, 44, 2, 46, 35], ⟨146, true, (42843/250000)⟩⟩, ⟨.polynomial 13, [21, 12, 53, 42, 11, 39, 35], ⟨679, true, (118939/1000000)⟩⟩]
def state15 : List Endpoint := [⟨679, true, (118939/1000000)⟩, ⟨146, true, (42843/250000)⟩, ⟨247, true, (30551/250000)⟩, ⟨234, true, (132857/1000000)⟩, ⟨16, true, (5551/50000)⟩, ⟨36, true, (52893/250000)⟩, ⟨128, true, (409501/1000000)⟩, ⟨123, true, (8309/20000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 30, [5, 4, 46], ⟨13, true, (51949/125000)⟩⟩, ⟨.polynomial 14, [37, 5, 2], ⟨46, false, (470597/1000000)⟩⟩, ⟨.polynomial 35, [14, 38], ⟨149, true, (11539/100000)⟩⟩, ⟨.polynomial 22, [45, 1], ⟨48, true, (30131/200000)⟩⟩, ⟨.polynomial 23, [46, 18], ⟨248, true, (112411/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,3, false⟩, [41, 6, 9, 14, 63, 4], ⟨36, true, (105841/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [42, 7, 10, 15, 69, 9, 13], ⟨236, true, (46151/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [43, 8, 11, 16, 66, 2, 13], ⟨268, true, (225307/1000000)⟩⟩]
def state16 : List Endpoint := [⟨268, true, (225307/1000000)⟩, ⟨236, true, (46151/200000)⟩, ⟨36, true, (105841/500000)⟩, ⟨248, true, (112411/1000000)⟩, ⟨48, true, (30131/200000)⟩, ⟨149, true, (11539/100000)⟩, ⟨46, false, (470597/1000000)⟩, ⟨13, true, (51949/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,4,6), 7, 4,1, false⟩, [6, 51, 21, 64, 65, 9], ⟨147, true, (34203/200000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 5,9, false⟩, [7, 52, 22, 65, 17, 53, 24], ⟨579, true, (9603/62500)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [20, 50, 23, 14, 18, 51, 0], ⟨569, true, (153641/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [45, 57, 60, 4, 14, 43], ⟨246, false, (305379/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [45, 57, 62, 14, 72, 21, 67], ⟨67, true, (121973/1000000)⟩⟩, ⟨.polynomial 24, [56, 13], ⟨49, true, (718789/1000000)⟩⟩, ⟨.polynomial 31, [8, 18, 60], ⟨13, true, (207851/500000)⟩⟩, ⟨.polynomial 32, [51, 71, 6], ⟨17, false, (244487/500000)⟩⟩]
def state17 : List Endpoint := [⟨17, false, (244487/500000)⟩, ⟨13, true, (207851/500000)⟩, ⟨49, true, (718789/1000000)⟩, ⟨67, true, (121973/1000000)⟩, ⟨246, false, (305379/500000)⟩, ⟨569, true, (153641/1000000)⟩, ⟨579, true, (9603/62500)⟩, ⟨147, true, (34203/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨17, false, (244487/500000)⟩, ⟨13, true, (207851/500000)⟩, ⟨49, true, (718789/1000000)⟩, ⟨67, true, (121973/1000000)⟩, ⟨246, false, (305379/500000)⟩, ⟨569, true, (153641/1000000)⟩, ⟨147, true, (34203/200000)⟩, ⟨268, true, (225307/1000000)⟩, ⟨236, true, (46151/200000)⟩, ⟨248, true, (112411/1000000)⟩, ⟨48, true, (30131/200000)⟩, ⟨149, true, (11539/100000)⟩, ⟨16, true, (5551/50000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 20, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 25, [38, 3, 25], ⟨46, true, (307973/1000000)⟩⟩, ⟨.polynomial 26, [38, 36, 6], ⟨59, true, (339641/1000000)⟩⟩, ⟨.polynomial 27, [10, 33, 30], ⟨123, true, (83351/200000)⟩⟩, ⟨.polynomial 28, [34, 10, 24], ⟨128, true, (411307/1000000)⟩⟩, ⟨.polynomial 33, [44, 16, 5, 3, 22], ⟨36, true, (211731/1000000)⟩⟩, ⟨.polynomial 1, [44, 40, 4, 41, 22], ⟨16, true, (111021/1000000)⟩⟩, ⟨.polynomial 2, [3, 15, 40, 39, 19], ⟨234, true, (133053/1000000)⟩⟩, ⟨.polynomial 34, [51, 13, 45, 40, 25], ⟨247, true, (24441/200000)⟩⟩]
def state18 : List Endpoint := [⟨247, true, (24441/200000)⟩, ⟨234, true, (133053/1000000)⟩, ⟨16, true, (111021/1000000)⟩, ⟨36, true, (211731/1000000)⟩, ⟨128, true, (411307/1000000)⟩, ⟨123, true, (83351/200000)⟩, ⟨59, true, (339641/1000000)⟩, ⟨46, true, (307973/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 5, [47, 36, 2, 38, 27], ⟨146, true, (171373/1000000)⟩⟩, ⟨.polynomial 13, [20, 12, 45, 34, 11, 31, 27], ⟨679, true, (118953/1000000)⟩⟩, ⟨.polynomial 30, [5, 4, 38], ⟨13, true, (51969/125000)⟩⟩, ⟨.polynomial 14, [29, 5, 2], ⟨46, false, (94119/200000)⟩⟩, ⟨.polynomial 35, [14, 30], ⟨149, true, (577/5000)⟩⟩, ⟨.polynomial 23, [37, 17], ⟨248, true, (112429/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,3, false⟩, [32, 5, 8, 13, 54, 3], ⟨36, true, (26469/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [33, 6, 9, 14, 60, 8, 12], ⟨236, true, (231321/1000000)⟩⟩]
def state19 : List Endpoint := [⟨236, true, (231321/1000000)⟩, ⟨36, true, (26469/125000)⟩, ⟨248, true, (112429/1000000)⟩, ⟨149, true, (577/5000)⟩, ⟨46, false, (94119/200000)⟩, ⟨13, true, (51969/125000)⟩, ⟨679, true, (118953/1000000)⟩, ⟨146, true, (171373/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [34, 7, 10, 15, 57, 2, 12], ⟨268, true, (56513/250000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,1, false⟩, [5, 42, 20, 55, 56, 8], ⟨147, true, (21377/125000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 5,9, false⟩, [6, 43, 21, 56, 16, 44, 23], ⟨579, true, (6149/40000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [19, 41, 22, 13, 17, 42, 0], ⟨569, true, (153697/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [36, 48, 51, 4, 13, 34], ⟨246, false, (61073/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [36, 48, 53, 13, 63, 20, 58], ⟨67, true, (60987/500000)⟩⟩, ⟨.polynomial 24, [47, 12], ⟨49, true, (718803/1000000)⟩⟩, ⟨.polynomial 31, [8, 17, 51], ⟨13, true, (415773/1000000)⟩⟩]
def state20 : List Endpoint := [⟨13, true, (415773/1000000)⟩, ⟨49, true, (718803/1000000)⟩, ⟨67, true, (60987/500000)⟩, ⟨246, false, (61073/100000)⟩, ⟨569, true, (153697/1000000)⟩, ⟨579, true, (6149/40000)⟩, ⟨147, true, (21377/125000)⟩, ⟨268, true, (56513/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 32, [42, 62, 6], ⟨17, false, (488973/1000000)⟩⟩, ⟨.polynomial 25, [63, 3, 50], ⟨46, true, (153987/500000)⟩⟩, ⟨.polynomial 26, [63, 61, 6], ⟨59, true, (339697/1000000)⟩⟩, ⟨.polynomial 36, [21, 5, 49], ⟨17, true, (65199/200000)⟩⟩, ⟨.polynomial 27, [12, 59, 56], ⟨123, true, (417321/1000000)⟩⟩, ⟨.polynomial 28, [60, 12, 50], ⟨128, true, (103013/250000)⟩⟩, ⟨.polynomial 33, [70, 24, 6, 4, 48], ⟨36, true, (211761/1000000)⟩⟩, ⟨.polynomial 2, [2, 17, 65, 64, 44], ⟨234, true, (66569/500000)⟩⟩]
def state21 : List Endpoint := [⟨234, true, (66569/500000)⟩, ⟨36, true, (211761/1000000)⟩, ⟨128, true, (103013/250000)⟩, ⟨123, true, (417321/1000000)⟩, ⟨17, true, (65199/200000)⟩, ⟨59, true, (339697/1000000)⟩, ⟨46, true, (153987/500000)⟩, ⟨17, false, (488973/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨234, true, (66569/500000)⟩, ⟨36, true, (211761/1000000)⟩, ⟨128, true, (103013/250000)⟩, ⟨123, true, (417321/1000000)⟩, ⟨17, true, (65199/200000)⟩, ⟨59, true, (339697/1000000)⟩, ⟨46, true, (153987/500000)⟩, ⟨17, false, (488973/1000000)⟩, ⟨49, true, (718803/1000000)⟩, ⟨67, true, (60987/500000)⟩, ⟨246, false, (61073/100000)⟩, ⟨569, true, (153697/1000000)⟩, ⟨147, true, (21377/125000)⟩, ⟨149, true, (577/5000)⟩, ⟨46, false, (94119/200000)⟩, ⟨146, true, (171373/1000000)⟩, ⟨16, true, (111021/1000000)⟩, ⟨48, true, (30131/200000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 19, 20, 23, 26, 42, 45, 46, 48, 50, 52, 53, 54, 55, 56, 57, 58, 60, 61, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 13, [13, 9, 35, 27, 8, 24, 21], ⟨679, true, (118957/1000000)⟩⟩, ⟨.polynomial 30, [2, 17, 30], ⟨13, true, (207891/500000)⟩⟩, ⟨.polynomial 14, [23, 8, 17], ⟨16, false, (136821/500000)⟩⟩, ⟨.polynomial 14, [24, 9, 19], ⟨146, false, (166997/500000)⟩⟩, ⟨.polynomial 35, [12, 25], ⟨149, true, (57701/500000)⟩⟩, ⟨.polynomial 23, [31, 15], ⟨248, true, (112437/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,3, false⟩, [27, 21, 22, 12, 45, 4], ⟨36, true, (42353/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [28, 22, 23, 13, 50, 7, 10], ⟨236, true, (115783/500000)⟩⟩]
def state22 : List Endpoint := [⟨236, true, (115783/500000)⟩, ⟨36, true, (42353/200000)⟩, ⟨248, true, (112437/1000000)⟩, ⟨149, true, (57701/500000)⟩, ⟨146, false, (166997/500000)⟩, ⟨16, false, (136821/500000)⟩, ⟨13, true, (207891/500000)⟩, ⟨679, true, (118957/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [29, 23, 24, 14, 48, 2, 10], ⟨268, true, (113179/500000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 5,9, false⟩, [23, 36, 18, 46, 14, 37, 20], ⟨579, true, (153747/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [17, 34, 19, 26, 15, 35, 0], ⟨569, true, (9607/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [31, 40, 42, 3, 11, 30], ⟨246, false, (305359/500000)⟩⟩, ⟨.polynomial 24, [39, 11], ⟨49, true, (718807/1000000)⟩⟩, ⟨.polynomial 31, [6, 29, 42], ⟨13, true, (207893/500000)⟩⟩, ⟨.polynomial 26, [50, 48, 3], ⟨59, true, (5308/15625)⟩⟩, ⟨.polynomial 27, [7, 46, 44], ⟨123, true, (208783/500000)⟩⟩]
def state23 : List Endpoint := [⟨123, true, (208783/500000)⟩, ⟨59, true, (5308/15625)⟩, ⟨13, true, (207893/500000)⟩, ⟨49, true, (718807/1000000)⟩, ⟨246, false, (305359/500000)⟩, ⟨569, true, (9607/62500)⟩, ⟨579, true, (153747/1000000)⟩, ⟨268, true, (113179/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 28, [47, 7, 39], ⟨128, true, (206179/500000)⟩⟩, ⟨.polynomial 33, [56, 33, 3, 23, 38], ⟨36, true, (211767/1000000)⟩⟩, ⟨.polynomial 2, [2, 12, 51, 50, 36], ⟨234, true, (5327/40000)⟩⟩, ⟨.polynomial 13, [14, 28, 54, 46, 6, 43, 40], ⟨679, true, (59479/500000)⟩⟩, ⟨.polynomial 30, [2, 36, 49], ⟨13, true, (103947/250000)⟩⟩, ⟨.polynomial 23, [47, 9], ⟨248, true, (2811/25000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [43, 37, 38, 28, 65, 3, 6], ⟨236, true, (231671/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [44, 38, 39, 29, 63, 1, 6], ⟨268, true, (56621/250000)⟩⟩]
def state24 : List Endpoint := [⟨268, true, (56621/250000)⟩, ⟨236, true, (231671/1000000)⟩, ⟨248, true, (2811/25000)⟩, ⟨13, true, (103947/250000)⟩, ⟨679, true, (59479/500000)⟩, ⟨234, true, (5327/40000)⟩, ⟨36, true, (211767/1000000)⟩, ⟨128, true, (206179/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,4,6), 7, 5,9, false⟩, [38, 51, 33, 61, 9, 52, 13], ⟨579, true, (153753/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [32, 49, 34, 41, 10, 50, 0], ⟨569, true, (153717/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [46, 55, 57, 3, 7, 45], ⟨246, false, (610713/1000000)⟩⟩, ⟨.polynomial 24, [54, 7], ⟨49, true, (89851/125000)⟩⟩, ⟨.polynomial 26, [64, 62, 2], ⟨59, true, (339717/1000000)⟩⟩, ⟨.polynomial 27, [6, 60, 58], ⟨123, true, (417671/1000000)⟩⟩, ⟨.polynomial 28, [61, 6, 53], ⟨128, true, (103121/250000)⟩⟩, ⟨.polynomial 2, [1, 9, 64, 63, 49], ⟨234, true, (133191/1000000)⟩⟩]
def state25 : List Endpoint := [⟨234, true, (133191/1000000)⟩, ⟨128, true, (103121/250000)⟩, ⟨123, true, (417671/1000000)⟩, ⟨59, true, (339717/1000000)⟩, ⟨49, true, (89851/125000)⟩, ⟨246, false, (610713/1000000)⟩, ⟨569, true, (153717/1000000)⟩, ⟨579, true, (153753/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨234, true, (133191/1000000)⟩, ⟨128, true, (103121/250000)⟩, ⟨123, true, (417671/1000000)⟩, ⟨59, true, (339717/1000000)⟩, ⟨49, true, (89851/125000)⟩, ⟨246, false, (610713/1000000)⟩, ⟨569, true, (153717/1000000)⟩, ⟨13, true, (103947/250000)⟩, ⟨146, false, (166997/500000)⟩, ⟨16, false, (136821/500000)⟩, ⟨17, true, (65199/200000)⟩, ⟨46, true, (153987/500000)⟩, ⟨17, false, (488973/1000000)⟩, ⟨67, true, (60987/500000)⟩, ⟨147, true, (21377/125000)⟩, ⟨46, false, (94119/200000)⟩, ⟨146, true, (171373/1000000)⟩, ⟨16, true, (111021/1000000)⟩, ⟨48, true, (30131/200000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 11, 28, 29, 36, 38, 39, 41, 44, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 72, 73, 74, 75] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 23, [26, 5], ⟨248, true, (112441/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [22, 17, 18, 12, 42, 1, 3], ⟨236, true, (231717/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [23, 18, 19, 13, 40, 1, 3], ⟨268, true, (28317/125000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 2,6, false⟩, [18, 30, 16, 39, 42, 8], ⟨267, false, (175477/500000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 5,9, false⟩, [19, 31, 17, 40, 7, 32, 10], ⟨579, true, (30751/200000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [17, 29, 18, 22, 8, 30, 0], ⟨569, true, (76859/500000)⟩⟩, ⟨.polynomial 26, [41, 40, 0], ⟨59, true, (169859/500000)⟩⟩, ⟨.polynomial 27, [5, 38, 36], ⟨123, true, (417717/1000000)⟩⟩]
def state26 : List Endpoint := [⟨123, true, (417717/1000000)⟩, ⟨59, true, (169859/500000)⟩, ⟨569, true, (76859/500000)⟩, ⟨579, true, (30751/200000)⟩, ⟨267, false, (175477/500000)⟩, ⟨268, true, (28317/125000)⟩, ⟨236, true, (231717/1000000)⟩, ⟨248, true, (112441/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 28, [39, 5, 31], ⟨128, true, (51567/125000)⟩⟩, ⟨.polynomial 2, [1, 8, 42, 41, 28], ⟨234, true, (133197/1000000)⟩⟩, ⟨.polynomial 37, [21, 1, 36, 50, 28, 41, 30], ⟨68, true, (190541/1000000)⟩⟩, ⟨.polynomial 38, [28, 0, 34], ⟨18, true, (197281/500000)⟩⟩, ⟨.polynomial 39, [10, 8], ⟨237, true, (152223/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [34, 29, 30, 24, 54, 3, 5], ⟨236, true, (28967/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,8, false⟩, [35, 28, 24, 50, 32, 2], ⟨78, true, (22791/200000)⟩⟩]
def state27 : List Endpoint := [⟨78, true, (22791/200000)⟩, ⟨236, true, (28967/125000)⟩, ⟨237, true, (152223/1000000)⟩, ⟨18, true, (197281/500000)⟩, ⟨68, true, (190541/1000000)⟩, ⟨234, true, (133197/1000000)⟩, ⟨128, true, (51567/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-103947/250000),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-89851/125000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-169859/500000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-417717/1000000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-28967/125000),[])]
def factor8 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-111021/1000000),[])]
def factor9 : Polynomial := [(-1,[5, 6]), (1,[0, 6]), ((136821/500000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6]), ((166997/500000),[])]
def factor12 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-152223/1000000),[])]
def factor13 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-65199/200000),[])]
def factor14 : Polynomial := [(-1,[5, 8]), (1,[0, 8]), ((488973/1000000),[])]
def factor15 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-21377/125000),[])]
def factor16 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-22791/200000),[])]
def factor17 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-153987/500000),[])]
def factor22 : Polynomial := [(1,[2]),(-1,[4])]
def factor23 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-279/1000),[])]
def factor25 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state27, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (103947/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((103947/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (89851/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((89851/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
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
  · have he := hb (⟨59, true, (169859/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((169859/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (417717/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((417717/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (28967/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((28967/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (111021/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((111021/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, false, (136821/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,1,6)) ≤ (((136821/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, false, (166997/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,6)) ≤ (((166997/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (152223/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((152223/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (65199/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((65199/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, false, (488973/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,1,7)) ≤ (((488973/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (21377/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((21377/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (22791/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((22791/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨468, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(36499/200000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((23343/55000),(220/251)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((19513/125000),(292043/1000000)), ((478453/1000000),(307319/500000)), ((86587/200000),(30801/40000)), ((346781/1000000),(695007/1000000)), ((79091/100000),1), ((31/251),(546023/1000000)), ((31/251),(91723/250000)), ((237331/250000),1)]

def box0 : Box := [((31/251),(36499/200000)), ((31/251),(31657/55000)), ((69023/125000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((163501/200000),(220/251)), ((31/251),(110777/200000)), ((43301/200000),(161721/250000)), ((370523/1000000),(220/251)), ((147967/1000000),(184509/250000)), ((702049/1000000),1), ((31/251),(558181/1000000)), ((31/251),(524027/1000000)), ((439739/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(201059/500000)⟩, ⟨0,2,true,(69023/125000)⟩, ⟨0,5,true,(298941/500000)⟩, ⟨1,0,false,(261011/1000000)⟩, ⟨1,12,false,(524027/1000000)⟩, ⟨1,13,true,(439739/500000)⟩, ⟨2,0,false,(36499/200000)⟩, ⟨2,5,true,(163501/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsR.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(36499/200000)), ((31/251),(399917/1000000)), ((600083/1000000),(220/251)), ((23343/55000),(220/251)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((31/251),(110777/200000)), ((43301/200000),(161721/250000)), ((370523/1000000),(220/251)), ((147967/1000000),(184509/250000)), ((762539/1000000),1), ((31/251),(558181/1000000)), ((31/251),(91723/250000)), ((237331/250000),1)]
def cutGroup1 : List Cut := [⟨3,4,true,(511093/1000000)⟩, ⟨3,12,false,(488907/1000000)⟩, ⟨4,1,false,(399917/1000000)⟩, ⟨4,2,true,(600083/1000000)⟩, ⟨5,10,true,(762539/1000000)⟩, ⟨6,4,true,(158277/250000)⟩, ⟨6,12,false,(91723/250000)⟩, ⟨6,13,true,(237331/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(36499/200000)), ((31/251),(399917/1000000)), ((600083/1000000),(220/251)), ((23343/55000),(220/251)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((1843/12500),(215463/500000)), ((314119/1000000),(12459/20000)), ((86587/200000),(30801/40000)), ((101079/500000),(184509/250000)), ((762539/1000000),1), ((31/251),(558181/1000000)), ((31/251),(91723/250000)), ((237331/250000),1)]
def cutGroup2 : List Cut := [⟨7,7,true,(61551/200000)⟩, ⟨8,6,true,(1843/12500)⟩, ⟨9,6,false,(215463/500000)⟩, ⟨10,7,false,(12459/20000)⟩, ⟨11,7,true,(314119/1000000)⟩, ⟨12,9,true,(101079/500000)⟩, ⟨13,8,true,(86587/200000)⟩, ⟨14,8,false,(30801/40000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(36499/200000)), ((31/251),(399917/1000000)), ((600083/1000000),(220/251)), ((23343/55000),(220/251)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((1843/12500),(19667/50000)), ((237923/500000),(12459/20000)), ((86587/200000),(30801/40000)), ((346781/1000000),(699019/1000000)), ((762539/1000000),1), ((31/251),(558181/1000000)), ((31/251),(91723/250000)), ((237331/250000),1)]
def cutGroup3 : List Cut := [⟨15,9,false,(705479/1000000)⟩, ⟨16,9,true,(11873/50000)⟩, ⟨17,9,true,(134311/500000)⟩, ⟨18,9,false,(699019/1000000)⟩, ⟨19,6,false,(19667/50000)⟩, ⟨19,7,true,(7541/20000)⟩, ⟨20,9,true,(346781/1000000)⟩, ⟨21,7,true,(237923/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(36499/200000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((23343/55000),(220/251)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((19469/125000),(18409/62500)), ((478347/1000000),(12459/20000)), ((86587/200000),(30801/40000)), ((346781/1000000),(699019/1000000)), ((79091/100000),1), ((31/251),(546023/1000000)), ((31/251),(91723/250000)), ((237331/250000),1)]
def cutGroup4 : List Cut := [⟨22,2,true,(158277/250000)⟩, ⟨23,1,false,(91723/250000)⟩, ⟨5,10,true,(79091/100000)⟩, ⟨24,11,false,(109849/200000)⟩, ⟨10,6,false,(18409/62500)⟩, ⟨25,6,true,(19469/125000)⟩, ⟨21,7,true,(478347/1000000)⟩, ⟨24,11,false,(546023/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨10,6,false,(292043/1000000)⟩, ⟨10,7,false,(307319/500000)⟩, ⟨18,9,false,(695007/1000000)⟩, ⟨25,6,true,(19513/125000)⟩, ⟨21,7,true,(478453/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state27, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBFQ hBHP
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
  exact coordinate_bounds p hbox hs hstate27


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (7,0,5) false, Bracket.fact (2,7,4) false, Bracket.fact (2,7,8) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,4,6) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,9) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-183019253713/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,6) true) := by
    apply Bracket.fact_intro (0,4,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 6 false
            [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6])] ((-4682678241707/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,6) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-143950560411/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-85567801/315005000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((-4724045475731/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-181221657367/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-26620681361327/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-15674051233/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-68213/200000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-662666436039/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-141421329029637/690250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-215646559829/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((9020742574057/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((2119846501999/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (1,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-82875719839677/984390625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb19 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,0,5) false) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,7,8) false) :: tb15
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨5, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht15 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨589, false, (10493577489/15750250000)⟩, ⟨568, false, (43838094327/63001000000)⟩, ⟨156, false, (24252211923/63001000000)⟩, ⟨145, false, (26457069/50200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (2278548587239/3451250000000)⟩, ⟨16, false, (55196127/251000000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨46, false, (766450882041/1725625000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (12813696663/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (141421329029637/690250000000000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (158277/250000)⟩, ⟨134, true, (23742931/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨127, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (6778357642027/12550000000000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (1239095013/12500000000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (10050747777/25000000000)⟩, ⟨49, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (279/1000)⟩, ⟨14, true, (347/500)⟩, ⟨39, true, (31878556051883/62750000000000)⟩, ⟨36, true, (13491348559/62500000000)⟩, ⟨34, true, (1083747377761/3451250000000)⟩, ⟨28, true, (2451821/25100000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (2936553337/15750250000)⟩, ⟨24, true, (556731883/3465055000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (10493577489/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((10493577489/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,6,8) true (43838094327/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 true
              [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10])] ((43838094327/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (24252211923/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((24252211923/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (26457069/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((26457069/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (2278548587239/3451250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((2278548587239/3451250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (55196127/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((55196127/251000000))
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
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,6) true (766450882041/1725625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 6 true
              [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((766450882041/1725625000000))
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
    cap_seed hs (0,3,9) true (12813696663/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((12813696663/15750250000))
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
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,9) false (141421329029637/690250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-141421329029637/690250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (158277/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-158277/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (23742931/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23742931/50200000))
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
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (6778357642027/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-6778357642027/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (1239095013/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-1239095013/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,1) true (10050747777/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 false
              [(-1,[4, 5]), (1,[0, 4])] ((-10050747777/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (31878556051883/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-31878556051883/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (13491348559/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-13491348559/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (1083747377761/3451250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-1083747377761/3451250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (2451821/25100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-2451821/25100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (2936553337/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-2936553337/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,4,1,6,9⟩
def clause : Clause := [[(-1,[14, 69]), (-1,[46, 19]), (1,[49, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,0,1,6,7⟩
def clause : Clause := [[(-1,[14, 467]), (1,[46, 147]), (-1,[47, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,6,7,9⟩
def clause : Clause := [[(1,[46, 479]), (-1,[47, 469]), (-1,[49, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,3,4,6⟩
def clause : Clause := [[(1,[13, 146]), (-1,[14, 136]), (-1,[16, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨6,0,4,1,7⟩
def clause : Clause := [[(-1,[46, 167]), (-1,[16, 467]), (1,[67, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(-1,[247, 167]), (-1,[127, 467]), (1,[267, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (1,[469, 13]), (-1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 4 9 0 2 5 7
def clause : Clause := [[(-1,[25, 479]), (-1,[257, 49]), (1,[57, 249]), (-1,[27, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 6 7 0 4 1 9
def clause : Clause := [[(1,[14, 679]), (-1,[149, 67]), (-1,[19, 467]), (-1,[49, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 6 7 2 4 5 1
def clause : Clause := [[(-1,[245, 167]), (-1,[145, 267]), (-1,[125, 467]), (1,[124, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(1,[46]), (-1,[67]), (-1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,4,9)]), (-1,[(4,6,7)]), (-1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C18

namespace C19
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (0,4,6) 7
def clause : Clause := [[(1,[46]), (-1,[47]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨0,3,4,6,9⟩
def clause : Clause := [[(-1,[34, 69]), (1,[36, 49]), (-1,[39, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨4,0,5,6,7⟩
def clause : Clause := [[(-1,[45, 467]), (1,[46, 457]), (-1,[47, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨1,0,4,6,7⟩
def clause : Clause := [[(-1,[14, 167]), (-1,[16, 147]), (1,[17, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 0 4 5 1
def clause : Clause := [[(-1,[45, 167]), (-1,[145, 67]), (-1,[15, 467]), (1,[14, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.supportQuad (4,0,1,9) [6, 7] false 2
def clause : Clause := [(rel.index facts true).getD []]
end C29

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    signed_clause hs C18.terms (by
      have hS := p.triangle_spread (i := 0) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 0) (W 4) (W 9) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C18.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (4,0,1,9) [6, 7] false 2 (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [12, 46, 41], ⟨146, false, (374861/1000000)⟩⟩, ⟨.polynomial 1, [13, 46, 41], ⟨147, false, (380989/1000000)⟩⟩, ⟨.polynomial 2, [49, 40, 48, 41, 12], ⟨16, true, (107811/1000000)⟩⟩, ⟨.polynomial 3, [58, 26, 48, 39, 15], ⟨247, true, (52779/500000)⟩⟩, ⟨.polynomial 4, [51, 26, 49, 28, 15], ⟨147, true, (32957/200000)⟩⟩, ⟨.polynomial 5, [50, 25, 49, 27, 16], ⟨479, true, (47053/250000)⟩⟩, ⟨.polynomial 6, [53, 35, 3, 37, 20], ⟨146, true, (43763/250000)⟩⟩, ⟨.polynomial 7, [54, 26, 46, 35, 16], ⟨149, true, (23039/200000)⟩⟩]
def state0 : List Endpoint := [⟨149, true, (23039/200000)⟩, ⟨146, true, (43763/250000)⟩, ⟨479, true, (47053/250000)⟩, ⟨147, true, (32957/200000)⟩, ⟨247, true, (52779/500000)⟩, ⟨16, true, (107811/1000000)⟩, ⟨147, false, (380989/1000000)⟩, ⟨146, false, (374861/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [38, 24, 37, 27, 10], ⟨139, true, (8771/50000)⟩⟩, ⟨.polynomial 9, [55, 26, 6, 31, 8], ⟨67, true, (23991/250000)⟩⟩, ⟨.polynomial 10, [6, 27, 43, 32, 8], ⟨267, true, (93871/1000000)⟩⟩, ⟨.polynomial 11, [57, 2, 49, 42, 55, 40, 25], ⟨469, true, (119297/500000)⟩⟩, ⟨.polynomial 12, [66, 6, 46, 56, 64, 37, 16], ⟨57, true, (6177/50000)⟩⟩, ⟨.polynomial 13, [5, 3, 52, 35, 57, 30, 25], ⟨679, true, (111881/1000000)⟩⟩, ⟨.polynomial 14, [51, 31, 42, 3, 49, 36, 19], ⟨567, true, (50069/500000)⟩⟩, ⟨.polynomial 15, [60, 2, 42], ⟨45, true, (15477/50000)⟩⟩]
def state1 : List Endpoint := [⟨45, true, (15477/50000)⟩, ⟨567, true, (50069/500000)⟩, ⟨679, true, (111881/1000000)⟩, ⟨57, true, (6177/50000)⟩, ⟨469, true, (119297/500000)⟩, ⟨267, true, (93871/1000000)⟩, ⟨67, true, (23991/250000)⟩, ⟨139, true, (8771/50000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [61, 6, 38], ⟨46, true, (70491/250000)⟩⟩, ⟨.polynomial 17, [14, 7, 34], ⟨17, true, (11871/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [32, 47, 15, 67, 2, 50, 46], ⟨456, true, (3743/25000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [31, 14, 1, 64, 74, 55], ⟨247, true, (967/8000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 0,1, false⟩, [31, 42, 10, 65, 32, 27], ⟨17, false, (96741/200000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,5, false⟩, [32, 43, 11, 66, 5, 2], ⟨457, true, (48081/500000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,1, false⟩, [33, 44, 12, 67, 69, 15], ⟨147, true, (90983/500000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,9, false⟩, [34, 45, 13, 68, 67, 11], ⟨479, true, (19527/100000)⟩⟩]
def state2 : List Endpoint := [⟨479, true, (19527/100000)⟩, ⟨147, true, (90983/500000)⟩, ⟨457, true, (48081/500000)⟩, ⟨17, false, (96741/200000)⟩, ⟨247, true, (967/8000)⟩, ⟨456, true, (3743/25000)⟩, ⟨17, true, (11871/40000)⟩, ⟨46, true, (70491/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 0,1, true⟩, [34, 12, 62, 7, 71, 63], ⟨16, true, (108139/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,9, false⟩, [4, 42, 15, 0, 69, 17, 1], ⟨469, true, (244381/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [32, 4, 60, 6, 79, 9, 68], ⟨67, true, (59809/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [28, 42, 45, 12, 81, 80, 78], ⟨27, true, (53081/500000)⟩⟩, ⟨.polynomial 18, [50, 14], ⟨49, true, (711731/1000000)⟩⟩, ⟨.polynomial 19, [74, 16, 7], ⟨45, true, (156351/500000)⟩⟩, ⟨.polynomial 1, [42, 75, 7], ⟨17, false, (478023/1000000)⟩⟩, ⟨.polynomial 20, [76, 4, 53], ⟨46, true, (152809/500000)⟩⟩]
def state3 : List Endpoint := [⟨46, true, (152809/500000)⟩, ⟨17, false, (478023/1000000)⟩, ⟨45, true, (156351/500000)⟩, ⟨49, true, (711731/1000000)⟩, ⟨27, true, (53081/500000)⟩, ⟨67, true, (59809/500000)⟩, ⟨469, true, (244381/1000000)⟩, ⟨16, true, (108139/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨46, true, (152809/500000)⟩, ⟨17, false, (478023/1000000)⟩, ⟨45, true, (156351/500000)⟩, ⟨49, true, (711731/1000000)⟩, ⟨27, true, (53081/500000)⟩, ⟨67, true, (59809/500000)⟩, ⟨469, true, (244381/1000000)⟩, ⟨147, true, (90983/500000)⟩, ⟨456, true, (3743/25000)⟩, ⟨139, true, (8771/50000)⟩, ⟨149, true, (23039/200000)⟩, ⟨589, false, (10493577489/15750250000)⟩, ⟨145, false, (26457069/50200000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (2278548587239/3451250000000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨46, false, (766450882041/1725625000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (12813696663/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (158277/250000)⟩, ⟨134, true, (23742931/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (10050747777/25000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨39, true, (31878556051883/62750000000000)⟩, ⟨34, true, (1083747377761/3451250000000)⟩, ⟨28, true, (2451821/25100000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (2936553337/15750250000)⟩, ⟨24, true, (556731883/3465055000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 9, 13, 23, 24, 32, 35, 36, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 57, 58, 60, 61, 62, 63, 64, 66, 68, 70, 71, 74, 75, 77, 79, 80, 82, 83, 85, 86, 87] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 21, [45, 38, 44, 0, 17], ⟨36, true, (3434/15625)⟩⟩, ⟨.polynomial 2, [44, 39, 1, 40, 18], ⟨16, true, (2769/25000)⟩⟩, ⟨.polynomial 3, [51, 9, 44, 39, 21], ⟨247, true, (124541/1000000)⟩⟩, ⟨.polynomial 22, [5, 31, 45, 11, 21], ⟨457, true, (12103/125000)⟩⟩, ⟨.polynomial 5, [46, 10, 7, 32, 22], ⟨479, true, (40039/200000)⟩⟩, ⟨.polynomial 23, [48, 29, 3, 12, 6], ⟨146, true, (8859/50000)⟩⟩, ⟨.polynomial 24, [38, 9, 29, 51, 15, 6, 25], ⟨369, true, (98943/500000)⟩⟩, ⟨.polynomial 11, [7, 16, 45, 41, 10, 39, 28], ⟨469, true, (31021/125000)⟩⟩]
def state4 : List Endpoint := [⟨469, true, (31021/125000)⟩, ⟨369, true, (98943/500000)⟩, ⟨146, true, (8859/50000)⟩, ⟨479, true, (40039/200000)⟩, ⟨457, true, (12103/125000)⟩, ⟨247, true, (124541/1000000)⟩, ⟨16, true, (2769/25000)⟩, ⟨36, true, (3434/15625)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 12, [56, 3, 44, 11, 12, 37, 21], ⟨57, true, (64683/500000)⟩⟩, ⟨.polynomial 25, [11, 33, 40, 14, 50, 37, 28], ⟨567, true, (53947/500000)⟩⟩, ⟨.polynomial 13, [20, 15, 49, 38, 13, 34, 29], ⟨679, true, (11769/100000)⟩⟩, ⟨.polynomial 26, [10, 49, 4], ⟨39, true, (255331/500000)⟩⟩, ⟨.polynomial 15, [54, 3, 8], ⟨45, true, (31919/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [33, 6, 51, 12, 0, 48, 42], ⟨456, true, (9469/62500)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,5, false⟩, [32, 42, 19, 56, 1, 0], ⟨457, true, (24639/250000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,1, false⟩, [33, 43, 20, 57, 58, 9], ⟨147, true, (182411/1000000)⟩⟩]
def state5 : List Endpoint := [⟨147, true, (182411/1000000)⟩, ⟨457, true, (24639/250000)⟩, ⟨456, true, (9469/62500)⟩, ⟨45, true, (31919/100000)⟩, ⟨39, true, (255331/500000)⟩, ⟨679, true, (11769/100000)⟩, ⟨567, true, (53947/500000)⟩, ⟨57, true, (64683/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,6), 7, 4,9, false⟩, [34, 44, 21, 58, 19, 8], ⟨479, true, (50247/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,3, false⟩, [34, 9, 55, 17, 62, 5], ⟨36, true, (3449/15625)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 5,1, true⟩, [35, 10, 56, 18, 34, 30, 44], ⟨156, false, (185539/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 5,8, false⟩, [36, 11, 57, 19, 34, 49, 30], ⟨568, false, (692517/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,1, false⟩, [21, 44, 25, 18, 63, 4], ⟨146, true, (44321/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,9, false⟩, [22, 45, 26, 19, 24, 31, 4], ⟨469, true, (25113/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [36, 7, 58, 19, 69, 22, 62], ⟨67, true, (2459/20000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [3, 45, 48, 13, 71, 70, 69], ⟨27, true, (53139/500000)⟩⟩]
def state6 : List Endpoint := [⟨27, true, (53139/500000)⟩, ⟨67, true, (2459/20000)⟩, ⟨469, true, (25113/100000)⟩, ⟨146, true, (44321/250000)⟩, ⟨568, false, (692517/1000000)⟩, ⟨156, false, (185539/500000)⟩, ⟨36, true, (3449/15625)⟩, ⟨479, true, (50247/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 18, [52, 13], ⟨49, true, (35877/50000)⟩⟩, ⟨.polynomial 27, [7, 63, 18], ⟨39, true, (255811/500000)⟩⟩, ⟨.polynomial 19, [68, 17, 11], ⟨45, true, (160461/500000)⟩⟩, ⟨.polynomial 1, [46, 69, 11], ⟨17, false, (238789/500000)⟩⟩, ⟨.polynomial 20, [70, 5, 56], ⟨46, true, (6179/20000)⟩⟩, ⟨.polynomial 21, [74, 67, 3, 0, 46], ⟨36, true, (223117/1000000)⟩⟩, ⟨.polynomial 2, [73, 68, 1, 69, 47], ⟨16, true, (111129/1000000)⟩⟩, ⟨.polynomial 22, [4, 59, 73, 17, 49], ⟨457, true, (49459/500000)⟩⟩]
def state7 : List Endpoint := [⟨457, true, (49459/500000)⟩, ⟨16, true, (111129/1000000)⟩, ⟨36, true, (223117/1000000)⟩, ⟨46, true, (6179/20000)⟩, ⟨17, false, (238789/500000)⟩, ⟨45, true, (160461/500000)⟩, ⟨39, true, (255811/500000)⟩, ⟨49, true, (35877/50000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 4, [75, 60, 74, 11, 50], ⟨147, true, (182433/1000000)⟩⟩, ⟨.polynomial 5, [75, 11, 8, 61, 51], ⟨479, true, (25353/125000)⟩⟩, ⟨.polynomial 23, [77, 58, 3, 1, 6], ⟨146, true, (35519/200000)⟩⟩, ⟨.polynomial 8, [68, 58, 67, 61, 16], ⟨139, true, (90989/500000)⟩⟩, ⟨.polynomial 24, [68, 11, 59, 81, 0, 7, 55], ⟨369, true, (20207/100000)⟩⟩, ⟨.polynomial 11, [8, 1, 75, 71, 12, 69, 58], ⟨469, true, (126471/500000)⟩⟩, ⟨.polynomial 12, [86, 4, 74, 13, 14, 67, 51], ⟨57, true, (65277/500000)⟩⟩, ⟨.polynomial 25, [12, 63, 70, 16, 80, 67, 58], ⟨567, true, (6841/62500)⟩⟩]
def state8 : List Endpoint := [⟨567, true, (6841/62500)⟩, ⟨57, true, (65277/500000)⟩, ⟨469, true, (126471/500000)⟩, ⟨369, true, (20207/100000)⟩, ⟨139, true, (90989/500000)⟩, ⟨146, true, (35519/200000)⟩, ⟨479, true, (25353/125000)⟩, ⟨147, true, (182433/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨567, true, (6841/62500)⟩, ⟨57, true, (65277/500000)⟩, ⟨469, true, (126471/500000)⟩, ⟨369, true, (20207/100000)⟩, ⟨146, true, (35519/200000)⟩, ⟨147, true, (182433/1000000)⟩, ⟨457, true, (49459/500000)⟩, ⟨16, true, (111129/1000000)⟩, ⟨36, true, (223117/1000000)⟩, ⟨46, true, (6179/20000)⟩, ⟨49, true, (35877/50000)⟩, ⟨67, true, (2459/20000)⟩, ⟨149, true, (23039/200000)⟩, ⟨589, false, (10493577489/15750250000)⟩, ⟨145, false, (26457069/50200000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (2278548587239/3451250000000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨46, false, (766450882041/1725625000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (12813696663/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (158277/250000)⟩, ⟨134, true, (23742931/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (10050747777/25000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (1083747377761/3451250000000)⟩, ⟨28, true, (2451821/25100000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (2936553337/15750250000)⟩, ⟨24, true, (556731883/3465055000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 15, 17, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 13, [12, 11, 41, 30, 10, 26, 21], ⟨679, true, (118917/1000000)⟩⟩, ⟨.polynomial 26, [9, 41, 4], ⟨39, true, (518187/1000000)⟩⟩, ⟨.polynomial 15, [46, 3, 8], ⟨45, true, (40309/125000)⟩⟩, ⟨.polynomial 28, [24, 47, 8], ⟨17, false, (119389/250000)⟩⟩, ⟨.polynomial 17, [11, 15, 30], ⟨17, true, (327079/1000000)⟩⟩, ⟨.polynomial 29, [15, 26], ⟨149, true, (115199/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [28, 9, 46, 14, 3, 43, 37], ⟨456, true, (153483/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [28, 12, 2, 51, 57, 46], ⟨247, true, (124641/1000000)⟩⟩]
def state9 : List Endpoint := [⟨247, true, (124641/1000000)⟩, ⟨456, true, (153483/1000000)⟩, ⟨149, true, (115199/1000000)⟩, ⟨17, true, (327079/1000000)⟩, ⟨17, false, (119389/250000)⟩, ⟨45, true, (40309/125000)⟩, ⟨39, true, (518187/1000000)⟩, ⟨679, true, (118917/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,4,6), 7, 4,5, false⟩, [28, 38, 19, 52, 5, 1], ⟨457, true, (99657/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,1, false⟩, [29, 39, 20, 53, 54, 13], ⟨147, true, (91249/500000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,9, false⟩, [30, 40, 21, 54, 20, 12], ⟨479, true, (50801/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,3, false⟩, [30, 13, 51, 20, 57, 9], ⟨36, true, (225533/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 5,1, true⟩, [31, 14, 52, 21, 30, 26, 40], ⟨156, false, (368089/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 5,8, false⟩, [32, 15, 53, 22, 30, 45, 26], ⟨568, false, (345841/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,1, false⟩, [10, 40, 25, 21, 59, 4], ⟨146, true, (88809/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,9, false⟩, [11, 41, 26, 22, 25, 9, 4], ⟨469, true, (126489/500000)⟩⟩]
def state10 : List Endpoint := [⟨469, true, (126489/500000)⟩, ⟨146, true, (88809/500000)⟩, ⟨568, false, (345841/500000)⟩, ⟨156, false, (368089/1000000)⟩, ⟨36, true, (225533/1000000)⟩, ⟨479, true, (50801/250000)⟩, ⟨147, true, (91249/500000)⟩, ⟨457, true, (99657/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [32, 7, 54, 8, 64, 25, 58], ⟨67, true, (123419/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [3, 41, 44, 17, 66, 65, 64], ⟨27, true, (21261/200000)⟩⟩, ⟨.polynomial 18, [48, 17], ⟨49, true, (718767/1000000)⟩⟩, ⟨.polynomial 27, [7, 59, 22], ⟨39, true, (520603/1000000)⟩⟩, ⟨.polynomial 19, [64, 21, 11], ⟨45, true, (323211/1000000)⟩⟩, ⟨.polynomial 1, [42, 65, 11], ⟨17, false, (477491/1000000)⟩⟩, ⟨.polynomial 20, [66, 5, 52], ⟨46, true, (309419/1000000)⟩⟩, ⟨.polynomial 21, [69, 63, 3, 0, 42], ⟨36, true, (113357/500000)⟩⟩]
def state11 : List Endpoint := [⟨36, true, (113357/500000)⟩, ⟨46, true, (309419/1000000)⟩, ⟨17, false, (477491/1000000)⟩, ⟨45, true, (323211/1000000)⟩, ⟨39, true, (520603/1000000)⟩, ⟨49, true, (718767/1000000)⟩, ⟨27, true, (21261/200000)⟩, ⟨67, true, (123419/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 2, [69, 64, 1, 65, 43], ⟨16, true, (111181/1000000)⟩⟩, ⟨.polynomial 22, [4, 55, 69, 18, 45], ⟨457, true, (24953/250000)⟩⟩, ⟨.polynomial 4, [71, 56, 70, 11, 46], ⟨147, true, (182503/1000000)⟩⟩, ⟨.polynomial 5, [71, 11, 8, 57, 47], ⟨479, true, (50867/250000)⟩⟩, ⟨.polynomial 23, [73, 54, 3, 1, 6], ⟨146, true, (177663/1000000)⟩⟩, ⟨.polynomial 8, [64, 54, 63, 57, 16], ⟨139, true, (36691/200000)⟩⟩, ⟨.polynomial 24, [64, 11, 55, 76, 0, 7, 51], ⟨369, true, (101471/500000)⟩⟩, ⟨.polynomial 11, [8, 1, 71, 67, 12, 65, 54], ⟨469, true, (15871/62500)⟩⟩]
def state12 : List Endpoint := [⟨469, true, (15871/62500)⟩, ⟨369, true, (101471/500000)⟩, ⟨139, true, (36691/200000)⟩, ⟨146, true, (177663/1000000)⟩, ⟨479, true, (50867/250000)⟩, ⟨147, true, (182503/1000000)⟩, ⟨457, true, (24953/250000)⟩, ⟨16, true, (111181/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 12, [81, 4, 70, 13, 14, 63, 47], ⟨57, true, (16353/125000)⟩⟩, ⟨.polynomial 25, [12, 59, 66, 16, 76, 63, 54], ⟨567, true, (13727/125000)⟩⟩, ⟨.polynomial 13, [28, 17, 75, 64, 15, 60, 55], ⟨679, true, (119141/1000000)⟩⟩, ⟨.polynomial 26, [11, 75, 4], ⟨39, true, (16333/31250)⟩⟩, ⟨.polynomial 15, [80, 3, 10], ⟨45, true, (80909/250000)⟩⟩, ⟨.polynomial 28, [58, 81, 10], ⟨17, false, (238743/500000)⟩⟩, ⟨.polynomial 17, [13, 21, 64], ⟨17, true, (819/2500)⟩⟩, ⟨.polynomial 29, [20, 60], ⟨149, true, (28849/250000)⟩⟩]
def state13 : List Endpoint := [⟨149, true, (28849/250000)⟩, ⟨17, true, (819/2500)⟩, ⟨17, false, (238743/500000)⟩, ⟨45, true, (80909/250000)⟩, ⟨39, true, (16333/31250)⟩, ⟨679, true, (119141/1000000)⟩, ⟨567, true, (13727/125000)⟩, ⟨57, true, (16353/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨149, true, (28849/250000)⟩, ⟨17, true, (819/2500)⟩, ⟨17, false, (238743/500000)⟩, ⟨45, true, (80909/250000)⟩, ⟨39, true, (16333/31250)⟩, ⟨679, true, (119141/1000000)⟩, ⟨567, true, (13727/125000)⟩, ⟨57, true, (16353/125000)⟩, ⟨469, true, (15871/62500)⟩, ⟨369, true, (101471/500000)⟩, ⟨146, true, (177663/1000000)⟩, ⟨147, true, (182503/1000000)⟩, ⟨16, true, (111181/1000000)⟩, ⟨36, true, (113357/500000)⟩, ⟨46, true, (309419/1000000)⟩, ⟨67, true, (123419/1000000)⟩, ⟨589, false, (10493577489/15750250000)⟩, ⟨145, false, (26457069/50200000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (2278548587239/3451250000000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨46, false, (766450882041/1725625000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (12813696663/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (158277/250000)⟩, ⟨134, true, (23742931/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (10050747777/25000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (1083747377761/3451250000000)⟩, ⟨28, true, (2451821/25100000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (2936553337/15750250000)⟩, ⟨24, true, (556731883/3465055000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 16, 17, 23, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [25, 9, 43, 13, 3, 40, 34], ⟨456, true, (154019/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [25, 12, 2, 48, 54, 43], ⟨247, true, (7791/62500)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,5, false⟩, [25, 35, 17, 49, 5, 1], ⟨457, true, (100013/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,1, false⟩, [26, 36, 18, 50, 51, 13], ⟨147, true, (11407/62500)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,3, false⟩, [26, 12, 47, 18, 53, 8], ⟨36, true, (227471/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 5,1, true⟩, [27, 13, 48, 19, 26, 22, 36], ⟨156, false, (91917/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 5,8, false⟩, [28, 14, 49, 20, 26, 41, 22], ⟨568, false, (138313/200000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,1, false⟩, [9, 36, 22, 19, 55, 3], ⟨146, true, (177667/1000000)⟩⟩]
def state14 : List Endpoint := [⟨146, true, (177667/1000000)⟩, ⟨568, false, (138313/200000)⟩, ⟨156, false, (91917/250000)⟩, ⟨36, true, (227471/1000000)⟩, ⟨147, true, (11407/62500)⟩, ⟨457, true, (100013/1000000)⟩, ⟨247, true, (7791/62500)⟩, ⟨456, true, (154019/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [27, 5, 49, 6, 59, 22, 53], ⟨67, true, (24697/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [2, 36, 39, 15, 61, 60, 59], ⟨27, true, (106309/1000000)⟩⟩, ⟨.polynomial 18, [43, 15], ⟨49, true, (718991/1000000)⟩⟩, ⟨.polynomial 27, [6, 54, 20], ⟨39, true, (523413/1000000)⟩⟩, ⟨.polynomial 19, [59, 19, 9], ⟨45, true, (323837/1000000)⟩⟩, ⟨.polynomial 1, [37, 60, 9], ⟨17, false, (477477/1000000)⟩⟩, ⟨.polynomial 20, [61, 5, 47], ⟨46, true, (61897/200000)⟩⟩, ⟨.polynomial 21, [64, 58, 3, 0, 37], ⟨36, true, (227791/1000000)⟩⟩]
def state15 : List Endpoint := [⟨36, true, (227791/1000000)⟩, ⟨46, true, (61897/200000)⟩, ⟨17, false, (477477/1000000)⟩, ⟨45, true, (323837/1000000)⟩, ⟨39, true, (523413/1000000)⟩, ⟨49, true, (718991/1000000)⟩, ⟨27, true, (106309/1000000)⟩, ⟨67, true, (24697/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 2, [64, 59, 1, 60, 38], ⟨16, true, (27797/250000)⟩⟩, ⟨.polynomial 3, [70, 13, 64, 59, 41], ⟨247, true, (62329/500000)⟩⟩, ⟨.polynomial 22, [5, 51, 65, 17, 41], ⟨457, true, (20011/200000)⟩⟩, ⟨.polynomial 4, [67, 52, 66, 11, 42], ⟨147, true, (182513/1000000)⟩⟩, ⟨.polynomial 5, [67, 28, 9, 53, 43], ⟨479, true, (50929/250000)⟩⟩, ⟨.polynomial 23, [69, 50, 4, 1, 7], ⟨146, true, (88837/500000)⟩⟩, ⟨.polynomial 8, [60, 50, 59, 53, 16], ⟨139, true, (36733/200000)⟩⟩, ⟨.polynomial 24, [60, 12, 51, 72, 0, 8, 47], ⟨369, true, (3173/15625)⟩⟩]
def state16 : List Endpoint := [⟨369, true, (3173/15625)⟩, ⟨139, true, (36733/200000)⟩, ⟨146, true, (88837/500000)⟩, ⟨479, true, (50929/250000)⟩, ⟨147, true, (182513/1000000)⟩, ⟨457, true, (20011/200000)⟩, ⟨247, true, (62329/500000)⟩, ⟨16, true, (27797/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 11, [9, 1, 67, 63, 13, 61, 50], ⟨469, true, (50817/200000)⟩⟩, ⟨.polynomial 12, [77, 4, 66, 14, 15, 59, 43], ⟨57, true, (130901/1000000)⟩⟩, ⟨.polynomial 25, [13, 55, 62, 17, 72, 59, 50], ⟨567, true, (6869/62500)⟩⟩, ⟨.polynomial 13, [27, 18, 71, 60, 16, 56, 51], ⟨679, true, (119211/1000000)⟩⟩, ⟨.polynomial 26, [12, 71, 4], ⟨39, true, (523863/1000000)⟩⟩, ⟨.polynomial 15, [76, 3, 10], ⟨45, true, (80989/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [55, 6, 73, 14, 0, 70, 64], ⟨456, true, (19267/125000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,5, false⟩, [54, 64, 22, 78, 1, 0], ⟨457, true, (20021/200000)⟩⟩]
def state17 : List Endpoint := [⟨457, true, (20021/200000)⟩, ⟨456, true, (19267/125000)⟩, ⟨45, true, (80989/250000)⟩, ⟨39, true, (523863/1000000)⟩, ⟨679, true, (119211/1000000)⟩, ⟨567, true, (6869/62500)⟩, ⟨57, true, (130901/1000000)⟩, ⟨469, true, (50817/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨457, true, (20021/200000)⟩, ⟨456, true, (19267/125000)⟩, ⟨39, true, (523863/1000000)⟩, ⟨679, true, (119211/1000000)⟩, ⟨567, true, (6869/62500)⟩, ⟨57, true, (130901/1000000)⟩, ⟨469, true, (50817/200000)⟩, ⟨369, true, (3173/15625)⟩, ⟨146, true, (88837/500000)⟩, ⟨247, true, (62329/500000)⟩, ⟨46, true, (61897/200000)⟩, ⟨67, true, (24697/200000)⟩, ⟨589, false, (10493577489/15750250000)⟩, ⟨145, false, (26457069/50200000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (2278548587239/3451250000000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨46, false, (766450882041/1725625000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (12813696663/15750250000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (158277/250000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (1083747377761/3451250000000)⟩, ⟨28, true, (2451821/25100000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (2936553337/15750250000)⟩, ⟨24, true, (556731883/3465055000)⟩]
theorem retainChecked18 : references state17 [0, 1, 3, 4, 5, 6, 7, 8, 10, 14, 17, 23, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,4,6), 7, 4,1, false⟩, [19, 28, 11, 39, 40, 8], ⟨147, true, (36503/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,3, false⟩, [19, 7, 37, 11, 42, 3], ⟨36, true, (227957/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 5,1, true⟩, [20, 8, 38, 12, 19, 15, 28], ⟨156, false, (367609/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 5,8, false⟩, [21, 9, 39, 13, 19, 33, 15], ⟨568, false, (172887/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [19, 4, 38, 13, 47, 14, 42], ⟨67, true, (24699/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [1, 27, 30, 9, 49, 48, 47], ⟨27, true, (10631/100000)⟩⟩, ⟨.polynomial 18, [34, 9], ⟨49, true, (719061/1000000)⟩⟩, ⟨.polynomial 27, [5, 43, 14], ⟨39, true, (524029/1000000)⟩⟩]
def state18 : List Endpoint := [⟨39, true, (524029/1000000)⟩, ⟨49, true, (719061/1000000)⟩, ⟨27, true, (10631/100000)⟩, ⟨67, true, (24699/200000)⟩, ⟨568, false, (172887/250000)⟩, ⟨156, false, (367609/1000000)⟩, ⟨36, true, (227957/1000000)⟩, ⟨147, true, (36503/200000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 19, [47, 13, 8], ⟨45, true, (162003/500000)⟩⟩, ⟨.polynomial 1, [29, 48, 8], ⟨17, false, (238737/500000)⟩⟩, ⟨.polynomial 20, [49, 5, 38], ⟨46, true, (61899/200000)⟩⟩, ⟨.polynomial 21, [52, 47, 3, 0, 29], ⟨36, true, (28503/125000)⟩⟩, ⟨.polynomial 3, [57, 11, 51, 47, 32], ⟨247, true, (124659/1000000)⟩⟩, ⟨.polynomial 22, [4, 41, 52, 14, 32], ⟨457, true, (20023/200000)⟩⟩, ⟨.polynomial 5, [53, 20, 7, 42, 33], ⟨479, true, (203761/1000000)⟩⟩, ⟨.polynomial 8, [47, 38, 46, 41, 12], ⟨139, true, (36739/200000)⟩⟩]
def state19 : List Endpoint := [⟨139, true, (36739/200000)⟩, ⟨479, true, (203761/1000000)⟩, ⟨457, true, (20023/200000)⟩, ⟨247, true, (124659/1000000)⟩, ⟨36, true, (28503/125000)⟩, ⟨46, true, (61899/200000)⟩, ⟨17, false, (238737/500000)⟩, ⟨45, true, (162003/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 24, [47, 9, 39, 57, 0, 5, 36], ⟨369, true, (40619/200000)⟩⟩, ⟨.polynomial 12, [61, 2, 51, 10, 11, 46, 31], ⟨57, true, (65459/500000)⟩⟩, ⟨.polynomial 15, [57, 0, 4], ⟨45, true, (324033/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [40, 2, 55, 7, 0, 52, 48], ⟨456, true, (77081/500000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,5, false⟩, [39, 48, 15, 59, 1, 0], ⟨457, true, (50063/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [36, 0, 55, 8, 64, 10, 59], ⟨67, true, (15437/125000)⟩⟩, ⟨.polynomial 20, [61, 0, 50], ⟨46, true, (38687/125000)⟩⟩, ⟨.polynomial 2, [63, 59, 0, 60, 41], ⟨16, true, (11119/100000)⟩⟩]
def state20 : List Endpoint := [⟨16, true, (11119/100000)⟩, ⟨46, true, (38687/125000)⟩, ⟨67, true, (15437/125000)⟩, ⟨457, true, (50063/500000)⟩, ⟨456, true, (77081/500000)⟩, ⟨45, true, (324033/1000000)⟩, ⟨57, true, (65459/500000)⟩, ⟨369, true, (40619/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨16, true, (11119/100000)⟩, ⟨46, true, (38687/125000)⟩, ⟨67, true, (15437/125000)⟩, ⟨17, false, (238737/500000)⟩, ⟨147, true, (36503/200000)⟩, ⟨167, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 14, 23, 48, 51, 52, 55, 60, 63] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 17, [0, 2, 5], ⟨17, true, (163843/500000)⟩⟩]
def state21 : List Endpoint := [⟨17, true, (163843/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def factor0 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-279/1000),[])]
def factor1 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-163843/500000),[])]
def factor3 : Polynomial := [(-1,[5, 8]), (1,[0, 8]), ((238737/500000),[])]
def factor4 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-36503/200000),[])]
def factor5 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-38687/125000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state21, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨468, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (163843/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((163843/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, false, (238737/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,1,7)) ≤ (((238737/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (36503/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((36503/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (38687/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((38687/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(36499/200000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((23343/55000),(220/251)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((78167/500000),(145173/500000)), ((120011/250000),(76757/125000)), ((21759/50000),(187979/250000)), ((5429/15625),(68909/100000)), ((79091/100000),1), ((31/251),(109159/200000)), ((31/251),(91723/250000)), ((237331/250000),1)]

def box0 : Box := [((31/251),(36499/200000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((23343/55000),(220/251)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((19513/125000),(291937/1000000)), ((478453/1000000),(307143/500000)), ((21759/50000),(187979/250000)), ((5429/15625),(689209/1000000)), ((79091/100000),1), ((31/251),(109177/200000)), ((31/251),(91723/250000)), ((237331/250000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(109177/200000)⟩, ⟨1,6,false,(291937/1000000)⟩, ⟨1,7,false,(307143/500000)⟩, ⟨2,8,true,(21759/50000)⟩, ⟨3,8,false,(187979/250000)⟩, ⟨4,9,false,(34699/50000)⟩, ⟨5,9,false,(689209/1000000)⟩, ⟨6,9,true,(5429/15625)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(36499/200000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((23343/55000),(220/251)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((78167/500000),(145173/500000)), ((120011/250000),(614271/1000000)), ((21759/50000),(187979/250000)), ((5429/15625),(689209/1000000)), ((79091/100000),1), ((31/251),(109159/200000)), ((31/251),(91723/250000)), ((237331/250000),1)]
def cutGroup1 : List Cut := [⟨7,6,true,(156119/1000000)⟩, ⟨8,7,true,(23999/50000)⟩, ⟨1,6,false,(29041/100000)⟩, ⟨1,7,false,(614271/1000000)⟩, ⟨7,6,true,(78167/500000)⟩, ⟨8,7,true,(120011/250000)⟩, ⟨0,11,false,(109159/200000)⟩, ⟨1,6,false,(145173/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨1,7,false,(76757/125000)⟩, ⟨5,9,false,(68909/100000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state21, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBFQ hBHP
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
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  exact coordinate_bounds p hbox hs hstate21


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsR.bounds_hold p hc
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEQ hAPS hBFQ hBHP
  exact Stage1.phaseOne_box p hc hbox hAFP hAEQ hAPS hBFQ hBHP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRpppmm
