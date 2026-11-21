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

/-! The scalar contradiction of the HA/RE route Rmpmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpmmm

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (1,6,2) false, Bracket.fact (5,7,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,2,1) false, Bracket.fact (7,2,5) false, Bracket.fact (7,0,3) true, Bracket.fact (7,0,4) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,4) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) false, Bracket.fact (3,5,7) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) false :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p hc⟩⟩⟩⟩⟩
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
  let tb11 := (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (7,0,4) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,4) false) :: (Bracket.fact (2,6,8) false) :: tb3
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩]) ht3 (by rfl)
  let tb19 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (1,6,2) false) :: (Bracket.fact (5,7,0) false) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 5, .central true, .hull 4, false, false⟩, ⟨1, .hull 6, .central false, .hull 4, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht11 (by rfl)
  let tb21 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,8) false) :: tb19
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht19 (by rfl)
  exact ht21

def seeds : List Endpoint := [⟨458, false, (1298235891/2761000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,8) true (1298235891/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((1298235891/2761000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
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
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,4,5,7⟩
def clause : Clause := [[(-1,[34, 357]), (-1,[35, 347]), (1,[37, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(1,[345, 137]), (-1,[134, 357]), (-1,[347, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,2,3,1,6⟩
def clause : Clause := [[(1,[235, 156]), (-1,[125, 356]), (-1,[256, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 0 4 2 3 5 6
def clause : Clause := [[(-1,[235, 46]), (-1,[356, 24]), (-1,[256, 34]), (1,[236, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 4 2 5 1 6
def clause : Clause := [[(-1,[125, 46]), (-1,[156, 24]), (1,[126, 45]), (-1,[256, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 2 5 0 3 4 6
def clause : Clause := [[(-1,[34, 256]), (-1,[346, 25]), (-1,[46, 235]), (1,[36, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 5 0 4 6 8
def clause : Clause := [[(-1,[46, 258]), (-1,[468, 25]), (1,[68, 245]), (-1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 5 3 4 1 6
def clause : Clause := [[(-1,[134, 256]), (1,[146, 235]), (-1,[136, 245]), (-1,[346, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 8 0 4 1 6
def clause : Clause := [[(1,[14, 268]), (-1,[146, 28]), (-1,[16, 248]), (-1,[46, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (1,[246, 13]), (-1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (-1,[256, 13]), (1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(-1,[256]), (-1,[267]), (1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,5,7) 6
def clause : Clause := [[(1,[257]), (-1,[256]), (-1,[567]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(-1,[235, 136]), (1,[123, 356]), (-1,[236, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨4,2,3,5,7⟩
def clause : Clause := [[(1,[234, 457]), (-1,[245, 347]), (-1,[247, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 2 5 0 4 1 6
def clause : Clause := [[(-1,[14, 256]), (-1,[146, 25]), (1,[16, 245]), (-1,[46, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 3 4 0 6 7 8
def clause : Clause := [[(-1,[67, 348]), (-1,[678, 34]), (1,[78, 346]), (-1,[68, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 3 1 2 5 6 7
def clause : Clause := [[(-1,[256, 137]), (1,[567, 123]), (-1,[267, 135]), (-1,[257, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 7 8 2 3 4 6
def clause : Clause := [[(-1,[234, 678]), (1,[346, 278]), (-1,[246, 378]), (-1,[236, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (1,[235, 47]), (-1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨3,2,5,7,8⟩
def clause : Clause := [[(-1,[235, 378]), (1,[237, 358]), (-1,[238, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 6 7 2 3 5 8
def clause : Clause := [[(-1,[235, 678]), (-1,[358, 267]), (1,[258, 367]), (-1,[238, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(1,[346]), (-1,[367]), (-1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(1,[235, 147]), (-1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    signed_clause hs C57.terms (by
      have h := p.upper_area.2
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 36, 26], ⟨237, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [56, 24, 55, 27, 3], ⟨37, true, (124611/1000000)⟩⟩, ⟨.polynomial 2, [31, 24, 29, 26, 3], ⟨356, true, (168839/1000000)⟩⟩, ⟨.polynomial 3, [31, 26, 29, 27, 5], ⟨137, true, (72309/500000)⟩⟩, ⟨.polynomial 4, [38, 1, 37, 28, 11], ⟨156, true, (23491/200000)⟩⟩, ⟨.polynomial 5, [46, 54, 2, 66, 38, 60, 16], ⟨236, true, (14381/125000)⟩⟩, ⟨.polynomial 6, [40, 55, 1, 67, 39, 56, 17], ⟨126, true, (103083/1000000)⟩⟩, ⟨.polynomial 7, [62, 40, 34, 67, 56, 48, 12], ⟨36, true, (140699/1000000)⟩⟩]
def state0 : List Endpoint := [⟨36, true, (140699/1000000)⟩, ⟨126, true, (103083/1000000)⟩, ⟨236, true, (14381/125000)⟩, ⟨156, true, (23491/200000)⟩, ⟨137, true, (72309/500000)⟩, ⟨356, true, (168839/1000000)⟩, ⟨37, true, (124611/1000000)⟩, ⟨237, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [61, 41, 30, 68, 0, 42, 15], ⟨16, true, (53581/500000)⟩⟩, ⟨.polynomial 9, [58, 41, 26, 69, 56, 42, 14], ⟨68, true, (5607/40000)⟩⟩, ⟨.polynomial 10, [38, 43, 32, 48, 37, 44, 17], ⟨146, true, (1933/10000)⟩⟩, ⟨.polynomial 11, [0, 67, 2, 46, 60, 42, 21], ⟨268, true, (49019/500000)⟩⟩, ⟨.polynomial 12, [73, 34, 61, 52, 70, 40, 24], ⟨246, true, (123591/1000000)⟩⟩, ⟨.polynomial 13, [73, 35, 46, 66, 71, 37, 19], ⟨56, true, (123591/1000000)⟩⟩, ⟨.polynomial 14, [65, 36, 0, 42, 63, 38, 26], ⟨456, true, (182863/1000000)⟩⟩, ⟨.polynomial 15, [1, 11, 59, 39, 61, 37, 27], ⟨567, true, (4001/31250)⟩⟩]
def state1 : List Endpoint := [⟨567, true, (4001/31250)⟩, ⟨456, true, (182863/1000000)⟩, ⟨56, true, (123591/1000000)⟩, ⟨246, true, (123591/1000000)⟩, ⟨268, true, (49019/500000)⟩, ⟨146, true, (1933/10000)⟩, ⟨68, true, (5607/40000)⟩, ⟨16, true, (53581/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [45, 30, 35, 37, 40, 33, 17], ⟨568, true, (181943/1000000)⟩⟩, ⟨.polynomial 17, [15, 65, 43], ⟨34, true, (310611/1000000)⟩⟩, ⟨.polynomial 18, [67, 4, 3], ⟨45, true, (199727/500000)⟩⟩, ⟨.polynomial 19, [68, 10, 8], ⟨14, true, (196731/500000)⟩⟩, ⟨.polynomial 20, [6, 10, 3], ⟨58, true, (445709/1000000)⟩⟩, ⟨.polynomial 21, [15, 54, 18], ⟨235, true, (376887/1000000)⟩⟩, ⟨.polynomial 22, [9, 55, 7], ⟨245, true, (199727/500000)⟩⟩, ⟨.polynomial 23, [56, 53, 7], ⟨257, true, (19627/62500)⟩⟩]
def state2 : List Endpoint := [⟨257, true, (19627/62500)⟩, ⟨245, true, (199727/500000)⟩, ⟨235, true, (376887/1000000)⟩, ⟨58, true, (445709/1000000)⟩, ⟨14, true, (196731/500000)⟩, ⟨45, true, (199727/500000)⟩, ⟨34, true, (310611/1000000)⟩, ⟨568, true, (181943/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [57, 12, 7], ⟨258, true, (372981/1000000)⟩⟩, ⟨.polynomial 25, [5, 36], ⟨15, true, (128077/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [38, 48, 17, 18, 7, 55, 45], ⟨456, true, (187637/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [38, 0, 13, 76, 89, 69, 5], ⟨236, true, (82289/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,7, false⟩, [39, 1, 14, 77, 85, 64, 4], ⟨267, true, (122791/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [40, 2, 15, 78, 85, 64, 4], ⟨268, true, (41013/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [39, 46, 73, 78, 92, 72, 69], ⟨237, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [39, 57, 67, 0, 89, 23, 80], ⟨67, true, (99721/1000000)⟩⟩]
def state3 : List Endpoint := [⟨67, true, (99721/1000000)⟩, ⟨237, true, (28993/250000)⟩, ⟨268, true, (41013/250000)⟩, ⟨267, true, (122791/1000000)⟩, ⟨236, true, (82289/500000)⟩, ⟨456, true, (187637/1000000)⟩, ⟨15, true, (128077/1000000)⟩, ⟨258, true, (372981/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨67, true, (99721/1000000)⟩, ⟨237, true, (28993/250000)⟩, ⟨268, true, (41013/250000)⟩, ⟨267, true, (122791/1000000)⟩, ⟨236, true, (82289/500000)⟩, ⟨456, true, (187637/1000000)⟩, ⟨15, true, (128077/1000000)⟩, ⟨257, true, (19627/62500)⟩, ⟨245, true, (199727/500000)⟩, ⟨58, true, (445709/1000000)⟩, ⟨14, true, (196731/500000)⟩, ⟨34, true, (310611/1000000)⟩, ⟨568, true, (181943/1000000)⟩, ⟨56, true, (123591/1000000)⟩, ⟨246, true, (123591/1000000)⟩, ⟨146, true, (1933/10000)⟩, ⟨36, true, (140699/1000000)⟩, ⟨126, true, (103083/1000000)⟩, ⟨137, true, (72309/500000)⟩, ⟨356, true, (168839/1000000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 14, 15, 18, 19, 21, 24, 25, 28, 29, 31, 32, 34, 35, 36, 37, 38, 39, 40, 43, 44, 45, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 65, 66, 68, 69, 71, 74, 77, 79, 80, 81, 84, 88, 90, 91, 92, 93, 94] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 4,5, false⟩, [28, 42, 48, 1, 8, 45], ⟨457, true, (95601/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [29, 43, 49, 2, 48, 41, 37], ⟨157, true, (95099/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [28, 40, 19, 6, 9, 41, 0], ⟨567, true, (148383/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [28, 8, 49, 17, 62, 13, 9], ⟨16, true, (139779/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [29, 9, 50, 18, 53, 51], ⟨126, true, (22779/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,4, true⟩, [30, 10, 51, 19, 33, 27], ⟨346, false, (138397/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,8, false⟩, [31, 11, 52, 20, 30, 27], ⟨468, false, (537041/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [29, 6, 46, 49, 69, 68, 67], ⟨27, true, (115373/1000000)⟩⟩]
def state4 : List Endpoint := [⟨27, true, (115373/1000000)⟩, ⟨468, false, (537041/1000000)⟩, ⟨346, false, (138397/250000)⟩, ⟨126, true, (22779/200000)⟩, ⟨16, true, (139779/1000000)⟩, ⟨567, true, (148383/1000000)⟩, ⟨157, true, (95099/500000)⟩, ⟨457, true, (95601/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [1, 39, 41, 43, 19, 24, 64], ⟨37, true, (2171/15625)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [2, 40, 42, 44, 60, 13, 59], ⟨237, true, (27521/200000)⟩⟩, ⟨.polynomial 26, [1, 64, 52], ⟨34, true, (20309/62500)⟩⟩, ⟨.polynomial 27, [27, 7, 49], ⟨13, true, (186739/500000)⟩⟩, ⟨.polynomial 28, [67, 25, 17], ⟨45, true, (101057/250000)⟩⟩, ⟨.polynomial 29, [68, 9, 28], ⟨14, true, (426079/1000000)⟩⟩, ⟨.polynomial 0, [4, 62, 56], ⟨234, true, (64721/200000)⟩⟩, ⟨.polynomial 30, [19, 61, 34], ⟨235, true, (426417/1000000)⟩⟩]
def state5 : List Endpoint := [⟨235, true, (426417/1000000)⟩, ⟨234, true, (64721/200000)⟩, ⟨14, true, (426079/1000000)⟩, ⟨45, true, (101057/250000)⟩, ⟨13, true, (186739/500000)⟩, ⟨34, true, (20309/62500)⟩, ⟨237, true, (27521/200000)⟩, ⟨37, true, (2171/15625)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 31, [20, 11, 54], ⟨123, true, (371473/1000000)⟩⟩, ⟨.polynomial 32, [31, 63, 22], ⟨245, true, (101057/250000)⟩⟩, ⟨.polynomial 33, [64, 21, 15], ⟨257, true, (182087/500000)⟩⟩, ⟨.polynomial 34, [65, 21, 31], ⟨258, true, (87799/200000)⟩⟩, ⟨.polynomial 35, [62, 59, 19], ⟨345, true, (281601/1000000)⟩⟩, ⟨.polynomial 36, [4, 62, 71, 65, 49], ⟨138, true, (113981/1000000)⟩⟩, ⟨.polynomial 37, [6, 60, 26, 62, 48], ⟨356, true, (169163/1000000)⟩⟩, ⟨.polynomial 38, [5, 65, 71, 2, 51], ⟨457, true, (96641/1000000)⟩⟩]
def state6 : List Endpoint := [⟨457, true, (96641/1000000)⟩, ⟨356, true, (169163/1000000)⟩, ⟨138, true, (113981/1000000)⟩, ⟨345, true, (281601/1000000)⟩, ⟨258, true, (87799/200000)⟩, ⟨257, true, (182087/500000)⟩, ⟨245, true, (101057/250000)⟩, ⟨123, true, (371473/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 4, [71, 1, 70, 64, 51], ⟨156, true, (117577/1000000)⟩⟩, ⟨.polynomial 6, [72, 80, 0, 86, 71, 11, 54], ⟨126, true, (24587/200000)⟩⟩, ⟨.polynomial 7, [15, 72, 69, 86, 81, 10, 51], ⟨36, true, (166237/1000000)⟩⟩, ⟨.polynomial 39, [13, 73, 42, 87, 82, 74, 52], ⟨16, true, (140567/1000000)⟩⟩, ⟨.polynomial 9, [83, 8, 62, 88, 81, 74, 53], ⟨68, true, (161739/1000000)⟩⟩, ⟨.polynomial 10, [73, 75, 67, 11, 72, 76, 56], ⟨146, true, (208767/1000000)⟩⟩, ⟨.polynomial 40, [30, 71, 61, 19, 1, 72, 24], ⟨78, true, (6157/62500)⟩⟩, ⟨.polynomial 12, [92, 69, 86, 14, 89, 75, 61], ⟨246, true, (68311/500000)⟩⟩]
def state7 : List Endpoint := [⟨246, true, (68311/500000)⟩, ⟨78, true, (6157/62500)⟩, ⟨146, true, (208767/1000000)⟩, ⟨68, true, (161739/1000000)⟩, ⟨16, true, (140567/1000000)⟩, ⟨36, true, (166237/1000000)⟩, ⟨126, true, (24587/200000)⟩, ⟨156, true, (117577/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨246, true, (68311/500000)⟩, ⟨78, true, (6157/62500)⟩, ⟨146, true, (208767/1000000)⟩, ⟨68, true, (161739/1000000)⟩, ⟨16, true, (140567/1000000)⟩, ⟨36, true, (166237/1000000)⟩, ⟨126, true, (24587/200000)⟩, ⟨457, true, (96641/1000000)⟩, ⟨356, true, (169163/1000000)⟩, ⟨138, true, (113981/1000000)⟩, ⟨257, true, (182087/500000)⟩, ⟨234, true, (64721/200000)⟩, ⟨45, true, (101057/250000)⟩, ⟨13, true, (186739/500000)⟩, ⟨34, true, (20309/62500)⟩, ⟨237, true, (27521/200000)⟩, ⟨27, true, (115373/1000000)⟩, ⟨346, false, (138397/250000)⟩, ⟨157, true, (95099/500000)⟩, ⟨67, true, (99721/1000000)⟩, ⟨268, true, (41013/250000)⟩, ⟨267, true, (122791/1000000)⟩, ⟨236, true, (82289/500000)⟩, ⟨58, true, (445709/1000000)⟩, ⟨137, true, (72309/500000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 13, 17, 19, 20, 21, 22, 24, 26, 30, 32, 34, 35, 36, 41, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 13, [60, 42, 49, 13, 58, 44, 31], ⟨56, true, (17113/125000)⟩⟩, ⟨.polynomial 14, [13, 43, 0, 49, 56, 45, 36], ⟨456, true, (52333/250000)⟩⟩, ⟨.polynomial 41, [1, 11, 5, 46, 25, 44, 37], ⟨568, true, (193643/1000000)⟩⟩, ⟨.polynomial 42, [52, 27, 24, 47, 13, 45, 34], ⟨567, true, (38269/250000)⟩⟩, ⟨.polynomial 43, [15, 40, 4, 45, 26, 42, 21], ⟨278, true, (26241/250000)⟩⟩, ⟨.polynomial 18, [60, 4, 3], ⟨45, true, (109809/250000)⟩⟩, ⟨.polynomial 19, [61, 10, 8], ⟨14, true, (221167/500000)⟩⟩, ⟨.polynomial 44, [61, 8, 45], ⟨48, true, (8891/31250)⟩⟩]
def state8 : List Endpoint := [⟨48, true, (8891/31250)⟩, ⟨14, true, (221167/500000)⟩, ⟨45, true, (109809/250000)⟩, ⟨278, true, (26241/250000)⟩, ⟨567, true, (38269/250000)⟩, ⟨568, true, (193643/1000000)⟩, ⟨456, true, (52333/250000)⟩, ⟨56, true, (17113/125000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [7, 27, 4], ⟨57, true, (389701/1000000)⟩⟩, ⟨.polynomial 20, [8, 12, 6], ⟨58, true, (246143/500000)⟩⟩, ⟨.polynomial 21, [32, 59, 18], ⟨235, true, (426741/1000000)⟩⟩, ⟨.polynomial 22, [11, 60, 9], ⟨245, true, (219477/500000)⟩⟩, ⟨.polynomial 46, [63, 7, 50], ⟨248, true, (72741/250000)⟩⟩, ⟨.polynomial 23, [62, 34, 9], ⟨257, true, (368867/1000000)⟩⟩, ⟨.polynomial 24, [63, 34, 11], ⟨258, true, (90139/200000)⟩⟩, ⟨.polynomial 47, [61, 58, 22], ⟨345, true, (282641/1000000)⟩⟩]
def state9 : List Endpoint := [⟨345, true, (282641/1000000)⟩, ⟨258, true, (90139/200000)⟩, ⟨257, true, (368867/1000000)⟩, ⟨248, true, (72741/250000)⟩, ⟨245, true, (219477/500000)⟩, ⟨235, true, (426741/1000000)⟩, ⟨58, true, (246143/500000)⟩, ⟨57, true, (389701/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 25, [9, 50], ⟨15, true, (28797/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [52, 59, 21, 22, 8, 60, 35], ⟨567, true, (15929/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [52, 16, 17, 73, 80, 29, 7], ⟨236, true, (183737/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,7, false⟩, [53, 17, 18, 74, 35, 70, 5], ⟨267, true, (136969/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [54, 18, 19, 75, 77, 7, 5], ⟨268, true, (180489/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [54, 67, 72, 36, 79, 26, 76], ⟨67, true, (103319/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,5, false⟩, [55, 68, 73, 37, 10, 6], ⟨457, true, (1271/12500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, false⟩, [54, 65, 29, 4, 12, 67], ⟨356, true, (90953/500000)⟩⟩]
def state10 : List Endpoint := [⟨356, true, (90953/500000)⟩, ⟨457, true, (1271/12500)⟩, ⟨67, true, (103319/1000000)⟩, ⟨268, true, (180489/1000000)⟩, ⟨267, true, (136969/1000000)⟩, ⟨236, true, (183737/1000000)⟩, ⟨567, true, (15929/100000)⟩, ⟨15, true, (28797/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [54, 22, 73, 24, 83, 17, 7], ⟨16, true, (150179/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,4, true⟩, [55, 23, 74, 25, 58, 52], ⟨346, false, (137937/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,8, false⟩, [56, 24, 75, 26, 55, 52], ⟨468, false, (533457/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [0, 63, 65, 67, 41, 32, 83], ⟨37, true, (146203/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [1, 64, 66, 68, 39, 9, 80], ⟨237, true, (149021/1000000)⟩⟩, ⟨.polynomial 26, [1, 83, 75], ⟨34, true, (332203/1000000)⟩⟩, ⟨.polynomial 27, [35, 5, 72], ⟨13, true, (51177/125000)⟩⟩, ⟨.polynomial 29, [86, 6, 33], ⟨14, true, (225973/500000)⟩⟩]
def state11 : List Endpoint := [⟨14, true, (225973/500000)⟩, ⟨13, true, (51177/125000)⟩, ⟨34, true, (332203/1000000)⟩, ⟨237, true, (149021/1000000)⟩, ⟨37, true, (146203/1000000)⟩, ⟨468, false, (533457/1000000)⟩, ⟨346, false, (137937/250000)⟩, ⟨16, true, (150179/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨14, true, (225973/500000)⟩, ⟨13, true, (51177/125000)⟩, ⟨34, true, (332203/1000000)⟩, ⟨237, true, (149021/1000000)⟩, ⟨346, false, (137937/250000)⟩, ⟨16, true, (150179/1000000)⟩, ⟨356, true, (90953/500000)⟩, ⟨457, true, (1271/12500)⟩, ⟨67, true, (103319/1000000)⟩, ⟨268, true, (180489/1000000)⟩, ⟨267, true, (136969/1000000)⟩, ⟨236, true, (183737/1000000)⟩, ⟨567, true, (15929/100000)⟩, ⟨245, true, (219477/500000)⟩, ⟨58, true, (246143/500000)⟩, ⟨48, true, (8891/31250)⟩, ⟨45, true, (109809/250000)⟩, ⟨568, true, (193643/1000000)⟩, ⟨126, true, (24587/200000)⟩, ⟨27, true, (115373/1000000)⟩, ⟨137, true, (72309/500000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 20, 22, 24, 26, 29, 38, 48, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 0, [3, 47, 42], ⟨234, true, (335021/1000000)⟩⟩, ⟨.polynomial 30, [12, 46, 7], ⟨235, true, (458643/1000000)⟩⟩, ⟨.polynomial 31, [13, 20, 40], ⟨123, true, (49959/125000)⟩⟩, ⟨.polynomial 33, [48, 13, 15], ⟨257, true, (389259/1000000)⟩⟩, ⟨.polynomial 34, [49, 13, 21], ⟨258, true, (116783/250000)⟩⟩, ⟨.polynomial 35, [47, 44, 12], ⟨345, true, (899/3125)⟩⟩, ⟨.polynomial 36, [3, 47, 54, 50, 35], ⟨138, true, (23591/200000)⟩⟩, ⟨.polynomial 37, [5, 45, 18, 47, 34], ⟨356, true, (93201/500000)⟩⟩]
def state12 : List Endpoint := [⟨356, true, (93201/500000)⟩, ⟨138, true, (23591/200000)⟩, ⟨345, true, (899/3125)⟩, ⟨258, true, (116783/250000)⟩, ⟨257, true, (389259/1000000)⟩, ⟨123, true, (49959/125000)⟩, ⟨235, true, (458643/1000000)⟩, ⟨234, true, (335021/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 38, [21, 50, 55, 2, 37], ⟨457, true, (10239/100000)⟩⟩, ⟨.polynomial 4, [55, 1, 54, 49, 37], ⟨156, true, (124053/1000000)⟩⟩, ⟨.polynomial 6, [56, 61, 0, 67, 55, 10, 40], ⟨126, true, (127929/1000000)⟩⟩, ⟨.polynomial 7, [13, 56, 54, 67, 62, 9, 37], ⟨36, true, (171559/1000000)⟩⟩, ⟨.polynomial 9, [63, 7, 47, 68, 27, 57, 38], ⟨68, true, (6651/40000)⟩⟩, ⟨.polynomial 10, [57, 58, 51, 26, 56, 59, 41], ⟨146, true, (3329/15625)⟩⟩, ⟨.polynomial 40, [22, 55, 46, 16, 1, 56, 18], ⟨78, true, (25359/250000)⟩⟩, ⟨.polynomial 12, [72, 53, 66, 12, 69, 59, 46], ⟨246, true, (28119/200000)⟩⟩]
def state13 : List Endpoint := [⟨246, true, (28119/200000)⟩, ⟨78, true, (25359/250000)⟩, ⟨146, true, (3329/15625)⟩, ⟨68, true, (6651/40000)⟩, ⟨36, true, (171559/1000000)⟩, ⟨126, true, (127929/1000000)⟩, ⟨156, true, (124053/1000000)⟩, ⟨457, true, (10239/100000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 13, [72, 54, 61, 17, 70, 56, 43], ⟨56, true, (8873/62500)⟩⟩, ⟨.polynomial 14, [33, 55, 0, 61, 68, 57, 48], ⟨456, true, (217621/1000000)⟩⟩, ⟨.polynomial 41, [1, 11, 5, 58, 32, 56, 49], ⟨568, true, (102471/500000)⟩⟩, ⟨.polynomial 42, [64, 39, 29, 59, 15, 57, 46], ⟨567, true, (166007/1000000)⟩⟩, ⟨.polynomial 43, [19, 52, 4, 57, 31, 54, 24], ⟨278, true, (111137/1000000)⟩⟩, ⟨.polynomial 18, [72, 4, 3], ⟨45, true, (452589/1000000)⟩⟩, ⟨.polynomial 19, [73, 27, 8], ⟨14, true, (91247/200000)⟩⟩, ⟨.polynomial 44, [73, 8, 57], ⟨48, true, (71859/250000)⟩⟩]
def state14 : List Endpoint := [⟨48, true, (71859/250000)⟩, ⟨14, true, (91247/200000)⟩, ⟨45, true, (452589/1000000)⟩, ⟨278, true, (111137/1000000)⟩, ⟨567, true, (166007/1000000)⟩, ⟨568, true, (102471/500000)⟩, ⟨456, true, (217621/1000000)⟩, ⟨56, true, (8873/62500)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 20, [7, 11, 5], ⟨58, true, (102637/200000)⟩⟩, ⟨.polynomial 21, [36, 70, 17], ⟨235, true, (463139/1000000)⟩⟩, ⟨.polynomial 22, [10, 71, 8], ⟨245, true, (28201/62500)⟩⟩, ⟨.polynomial 46, [74, 6, 61], ⟨248, true, (297137/1000000)⟩⟩, ⟨.polynomial 23, [73, 38, 8], ⟨257, true, (49497/125000)⟩⟩, ⟨.polynomial 24, [74, 38, 10], ⟨258, true, (478431/1000000)⟩⟩, ⟨.polynomial 47, [72, 69, 21], ⟨345, true, (28839/100000)⟩⟩, ⟨.polynomial 25, [8, 61], ⟨15, true, (14851/100000)⟩⟩]
def state15 : List Endpoint := [⟨15, true, (14851/100000)⟩, ⟨345, true, (28839/100000)⟩, ⟨258, true, (478431/1000000)⟩, ⟨257, true, (49497/125000)⟩, ⟨248, true, (297137/1000000)⟩, ⟨245, true, (28201/62500)⟩, ⟨235, true, (463139/1000000)⟩, ⟨58, true, (102637/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [62, 14, 15, 83, 90, 31, 6], ⟨236, true, (48171/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,7, false⟩, [63, 15, 16, 84, 52, 80, 4], ⟨267, true, (35223/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [64, 16, 17, 85, 87, 6, 4], ⟨268, true, (3739/20000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [64, 77, 82, 38, 89, 23, 86], ⟨67, true, (104069/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,5, false⟩, [65, 78, 83, 39, 9, 5], ⟨457, true, (52109/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, false⟩, [64, 75, 26, 4, 11, 77], ⟨356, true, (38593/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [64, 20, 83, 22, 93, 15, 6], ⟨16, true, (38317/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,4, true⟩, [65, 21, 84, 23, 68, 62], ⟨346, false, (551187/1000000)⟩⟩]
def state16 : List Endpoint := [⟨346, false, (551187/1000000)⟩, ⟨16, true, (38317/250000)⟩, ⟨356, true, (38593/200000)⟩, ⟨457, true, (52109/500000)⟩, ⟨67, true, (104069/1000000)⟩, ⟨268, true, (3739/20000)⟩, ⟨267, true, (35223/250000)⟩, ⟨236, true, (48171/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨346, false, (551187/1000000)⟩, ⟨16, true, (38317/250000)⟩, ⟨356, true, (38593/200000)⟩, ⟨457, true, (52109/500000)⟩, ⟨67, true, (104069/1000000)⟩, ⟨268, true, (3739/20000)⟩, ⟨267, true, (35223/250000)⟩, ⟨236, true, (48171/250000)⟩, ⟨245, true, (28201/62500)⟩, ⟨58, true, (102637/200000)⟩, ⟨48, true, (71859/250000)⟩, ⟨45, true, (452589/1000000)⟩, ⟨567, true, (166007/1000000)⟩, ⟨568, true, (102471/500000)⟩, ⟨456, true, (217621/1000000)⟩, ⟨56, true, (8873/62500)⟩, ⟨246, true, (28119/200000)⟩, ⟨146, true, (3329/15625)⟩, ⟨36, true, (171559/1000000)⟩, ⟨126, true, (127929/1000000)⟩, ⟨234, true, (335021/1000000)⟩, ⟨34, true, (332203/1000000)⟩, ⟨27, true, (115373/1000000)⟩, ⟨137, true, (72309/500000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 13, 15, 16, 18, 20, 21, 22, 23, 24, 26, 28, 29, 39, 42, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 4,8, false⟩, [29, 14, 48, 16, 28, 25], ⟨468, false, (133091/250000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [0, 36, 38, 40, 22, 19, 56], ⟨37, true, (14851/100000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [1, 37, 39, 41, 22, 9, 53], ⟨237, true, (152693/1000000)⟩⟩, ⟨.polynomial 26, [1, 56, 48], ⟨34, true, (33451/100000)⟩⟩, ⟨.polynomial 48, [22, 19, 6], ⟨35, true, (126623/250000)⟩⟩, ⟨.polynomial 27, [23, 6, 46], ⟨13, true, (417827/1000000)⟩⟩, ⟨.polynomial 29, [60, 7, 23], ⟨14, true, (114831/250000)⟩⟩, ⟨.polynomial 0, [4, 57, 52], ⟨234, true, (338693/1000000)⟩⟩]
def state17 : List Endpoint := [⟨234, true, (338693/1000000)⟩, ⟨14, true, (114831/250000)⟩, ⟨13, true, (417827/1000000)⟩, ⟨35, true, (126623/250000)⟩, ⟨34, true, (33451/100000)⟩, ⟨237, true, (152693/1000000)⟩, ⟨37, true, (14851/100000)⟩, ⟨468, false, (133091/250000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 30, [15, 56, 10], ⟨235, true, (478649/1000000)⟩⟩, ⟨.polynomial 31, [16, 28, 50], ⟨123, true, (413613/1000000)⟩⟩, ⟨.polynomial 33, [58, 16, 22], ⟨257, true, (399899/1000000)⟩⟩, ⟨.polynomial 34, [59, 16, 24], ⟨258, true, (121223/250000)⟩⟩, ⟨.polynomial 35, [57, 54, 15], ⟨345, true, (145109/500000)⟩⟩, ⟨.polynomial 36, [3, 57, 64, 60, 45], ⟨138, true, (119919/1000000)⟩⟩, ⟨.polynomial 37, [5, 55, 21, 57, 44], ⟨356, true, (195151/1000000)⟩⟩, ⟨.polynomial 38, [23, 60, 65, 2, 47], ⟨457, true, (26119/250000)⟩⟩]
def state18 : List Endpoint := [⟨457, true, (26119/250000)⟩, ⟨356, true, (195151/1000000)⟩, ⟨138, true, (119919/1000000)⟩, ⟨345, true, (145109/500000)⟩, ⟨258, true, (121223/250000)⟩, ⟨257, true, (399899/1000000)⟩, ⟨123, true, (413613/1000000)⟩, ⟨235, true, (478649/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 4, [65, 1, 64, 59, 47], ⟨156, true, (6367/50000)⟩⟩, ⟨.polynomial 6, [66, 71, 0, 77, 65, 10, 50], ⟨126, true, (129689/1000000)⟩⟩, ⟨.polynomial 7, [14, 66, 64, 77, 72, 9, 47], ⟨36, true, (87283/500000)⟩⟩, ⟨.polynomial 9, [73, 7, 57, 78, 29, 67, 48], ⟨68, true, (169063/1000000)⟩⟩, ⟨.polynomial 10, [67, 68, 61, 28, 66, 69, 51], ⟨146, true, (21457/100000)⟩⟩, ⟨.polynomial 40, [25, 65, 56, 17, 1, 66, 21], ⟨78, true, (4101/40000)⟩⟩, ⟨.polynomial 12, [82, 63, 76, 12, 79, 69, 56], ⟨246, true, (891/6250)⟩⟩, ⟨.polynomial 13, [82, 64, 71, 17, 80, 66, 53], ⟨56, true, (143153/1000000)⟩⟩]
def state19 : List Endpoint := [⟨56, true, (143153/1000000)⟩, ⟨246, true, (891/6250)⟩, ⟨78, true, (4101/40000)⟩, ⟨146, true, (21457/100000)⟩, ⟨68, true, (169063/1000000)⟩, ⟨36, true, (87283/500000)⟩, ⟨126, true, (129689/1000000)⟩, ⟨156, true, (6367/50000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 14, [35, 65, 0, 71, 78, 67, 58], ⟨456, true, (3442/15625)⟩⟩, ⟨.polynomial 41, [1, 11, 5, 68, 34, 66, 59], ⟨568, true, (210373/1000000)⟩⟩, ⟨.polynomial 42, [74, 49, 32, 69, 15, 67, 56], ⟨567, true, (85053/500000)⟩⟩, ⟨.polynomial 49, [88, 11, 22, 77, 86, 72, 58], ⟨47, true, (95303/1000000)⟩⟩, ⟨.polynomial 43, [20, 63, 5, 68, 35, 65, 28], ⟨278, true, (113711/1000000)⟩⟩, ⟨.polynomial 17, [27, 1, 74], ⟨34, true, (336813/1000000)⟩⟩, ⟨.polynomial 18, [84, 6, 5], ⟨45, true, (456441/1000000)⟩⟩, ⟨.polynomial 19, [85, 32, 10], ⟨14, true, (230419/500000)⟩⟩]
def state20 : List Endpoint := [⟨14, true, (230419/500000)⟩, ⟨45, true, (456441/1000000)⟩, ⟨34, true, (336813/1000000)⟩, ⟨278, true, (113711/1000000)⟩, ⟨47, true, (95303/1000000)⟩, ⟨567, true, (85053/500000)⟩, ⟨568, true, (210373/1000000)⟩, ⟨456, true, (3442/15625)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨14, true, (230419/500000)⟩, ⟨45, true, (456441/1000000)⟩, ⟨34, true, (336813/1000000)⟩, ⟨278, true, (113711/1000000)⟩, ⟨47, true, (95303/1000000)⟩, ⟨567, true, (85053/500000)⟩, ⟨568, true, (210373/1000000)⟩, ⟨456, true, (3442/15625)⟩, ⟨56, true, (143153/1000000)⟩, ⟨246, true, (891/6250)⟩, ⟨78, true, (4101/40000)⟩, ⟨146, true, (21457/100000)⟩, ⟨68, true, (169063/1000000)⟩, ⟨36, true, (87283/500000)⟩, ⟨126, true, (129689/1000000)⟩, ⟨457, true, (26119/250000)⟩, ⟨356, true, (195151/1000000)⟩, ⟨234, true, (338693/1000000)⟩, ⟨237, true, (152693/1000000)⟩, ⟨268, true, (3739/20000)⟩, ⟨267, true, (35223/250000)⟩, ⟨236, true, (48171/250000)⟩, ⟨27, true, (115373/1000000)⟩, ⟨137, true, (72309/500000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 24, 29, 37, 38, 39, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 44, [4, 10, 37], ⟨48, true, (72707/250000)⟩⟩, ⟨.polynomial 20, [9, 13, 7], ⟨58, true, (522589/1000000)⟩⟩, ⟨.polynomial 21, [23, 50, 18], ⟨235, true, (96167/200000)⟩⟩, ⟨.polynomial 22, [12, 51, 10], ⟨245, true, (56981/125000)⟩⟩, ⟨.polynomial 46, [54, 7, 41], ⟨248, true, (299711/1000000)⟩⟩, ⟨.polynomial 23, [53, 25, 10], ⟨257, true, (201999/500000)⟩⟩, ⟨.polynomial 24, [54, 25, 12], ⟨258, true, (490323/1000000)⟩⟩, ⟨.polynomial 47, [52, 49, 22], ⟨345, true, (72619/250000)⟩⟩]
def state21 : List Endpoint := [⟨345, true, (72619/250000)⟩, ⟨258, true, (490323/1000000)⟩, ⟨257, true, (201999/500000)⟩, ⟨248, true, (299711/1000000)⟩, ⟨245, true, (56981/125000)⟩, ⟨235, true, (96167/200000)⟩, ⟨58, true, (522589/1000000)⟩, ⟨48, true, (72707/250000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 25, [8, 41], ⟨15, true, (18751/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [42, 16, 17, 62, 69, 26, 6], ⟨236, true, (98123/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,7, false⟩, [43, 17, 18, 63, 32, 60, 4], ⟨267, true, (142059/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [44, 18, 19, 64, 66, 6, 4], ⟨268, true, (94719/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [44, 57, 62, 30, 68, 25, 65], ⟨67, true, (104493/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,5, false⟩, [45, 58, 63, 31, 9, 5], ⟨457, true, (21033/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, false⟩, [44, 55, 28, 4, 11, 57], ⟨356, true, (197819/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [44, 22, 63, 24, 72, 15, 6], ⟨16, true, (38589/250000)⟩⟩]
def state22 : List Endpoint := [⟨16, true, (38589/250000)⟩, ⟨356, true, (197819/1000000)⟩, ⟨457, true, (21033/200000)⟩, ⟨67, true, (104493/1000000)⟩, ⟨268, true, (94719/500000)⟩, ⟨267, true, (142059/1000000)⟩, ⟨236, true, (98123/500000)⟩, ⟨15, true, (18751/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 3,4, true⟩, [45, 23, 64, 25, 48, 42], ⟨346, false, (55091/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,8, false⟩, [46, 24, 65, 26, 45, 42], ⟨468, false, (33239/62500)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [0, 53, 55, 57, 20, 31, 72], ⟨37, true, (74949/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [1, 54, 56, 58, 36, 9, 70], ⟨237, true, (77009/500000)⟩⟩, ⟨.polynomial 26, [1, 24, 65], ⟨34, true, (338201/1000000)⟩⟩, ⟨.polynomial 48, [34, 29, 6], ⟨35, true, (257769/500000)⟩⟩, ⟨.polynomial 27, [35, 6, 63], ⟨13, true, (210961/500000)⟩⟩, ⟨.polynomial 29, [76, 7, 34], ⟨14, true, (230963/500000)⟩⟩]
def state23 : List Endpoint := [⟨14, true, (230963/500000)⟩, ⟨13, true, (210961/500000)⟩, ⟨35, true, (257769/500000)⟩, ⟨34, true, (338201/1000000)⟩, ⟨237, true, (77009/500000)⟩, ⟨37, true, (74949/500000)⟩, ⟨468, false, (33239/62500)⟩, ⟨346, false, (55091/100000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 0, [4, 74, 69], ⟨234, true, (170009/500000)⟩⟩, ⟨.polynomial 30, [15, 73, 10], ⟨235, true, (97413/200000)⟩⟩, ⟨.polynomial 31, [16, 40, 67], ⟨123, true, (83787/200000)⟩⟩, ⟨.polynomial 33, [75, 16, 32], ⟨257, true, (81033/200000)⟩⟩, ⟨.polynomial 34, [76, 16, 34], ⟨258, true, (492811/1000000)⟩⟩, ⟨.polynomial 35, [74, 71, 15], ⟨345, true, (58233/200000)⟩⟩, ⟨.polynomial 36, [3, 74, 81, 77, 62], ⟨138, true, (120669/1000000)⟩⟩, ⟨.polynomial 37, [5, 72, 21, 74, 61], ⟨356, true, (198697/1000000)⟩⟩]
def state24 : List Endpoint := [⟨356, true, (198697/1000000)⟩, ⟨138, true, (120669/1000000)⟩, ⟨345, true, (58233/200000)⟩, ⟨258, true, (492811/1000000)⟩, ⟨257, true, (81033/200000)⟩, ⟨123, true, (83787/200000)⟩, ⟨235, true, (97413/200000)⟩, ⟨234, true, (170009/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 38, [28, 77, 82, 2, 64], ⟨457, true, (52631/500000)⟩⟩, ⟨.polynomial 4, [82, 1, 81, 76, 64], ⟨156, true, (128673/1000000)⟩⟩, ⟨.polynomial 6, [83, 87, 0, 93, 82, 10, 67], ⟨126, true, (2607/20000)⟩⟩, ⟨.polynomial 7, [14, 83, 81, 93, 88, 9, 64], ⟨36, true, (88099/500000)⟩⟩, ⟨.polynomial 9, [89, 7, 74, 94, 35, 84, 65], ⟨68, true, (170587/1000000)⟩⟩, ⟨.polynomial 10, [84, 85, 78, 33, 83, 86, 68], ⟨146, true, (215143/1000000)⟩⟩, ⟨.polynomial 40, [25, 82, 73, 17, 1, 83, 21], ⟨78, true, (12941/125000)⟩⟩, ⟨.polynomial 12, [98, 80, 92, 12, 95, 86, 73], ⟨246, true, (14331/100000)⟩⟩]
def state25 : List Endpoint := [⟨246, true, (14331/100000)⟩, ⟨78, true, (12941/125000)⟩, ⟨146, true, (215143/1000000)⟩, ⟨68, true, (170587/1000000)⟩, ⟨36, true, (88099/500000)⟩, ⟨126, true, (2607/20000)⟩, ⟨156, true, (128673/1000000)⟩, ⟨457, true, (52631/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨246, true, (14331/100000)⟩, ⟨78, true, (12941/125000)⟩, ⟨146, true, (215143/1000000)⟩, ⟨68, true, (170587/1000000)⟩, ⟨36, true, (88099/500000)⟩, ⟨126, true, (2607/20000)⟩, ⟨457, true, (52631/500000)⟩, ⟨356, true, (198697/1000000)⟩, ⟨138, true, (120669/1000000)⟩, ⟨257, true, (81033/200000)⟩, ⟨234, true, (170009/500000)⟩, ⟨13, true, (210961/500000)⟩, ⟨35, true, (257769/500000)⟩, ⟨237, true, (77009/500000)⟩, ⟨37, true, (74949/500000)⟩, ⟨346, false, (55091/100000)⟩, ⟨16, true, (38589/250000)⟩, ⟨268, true, (94719/500000)⟩, ⟨267, true, (142059/1000000)⟩, ⟨236, true, (98123/500000)⟩, ⟨58, true, (522589/1000000)⟩, ⟨45, true, (456441/1000000)⟩, ⟨27, true, (115373/1000000)⟩, ⟨137, true, (72309/500000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 15, 17, 18, 20, 21, 23, 24, 28, 29, 30, 38, 41, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 13, [58, 41, 48, 11, 56, 43, 30], ⟨56, true, (14373/100000)⟩⟩, ⟨.polynomial 14, [22, 42, 0, 48, 54, 44, 35], ⟨456, true, (221213/1000000)⟩⟩, ⟨.polynomial 41, [1, 10, 5, 45, 22, 43, 36], ⟨568, true, (13311/62500)⟩⟩, ⟨.polynomial 42, [51, 26, 21, 46, 12, 44, 33], ⟨567, true, (85811/500000)⟩⟩, ⟨.polynomial 49, [64, 10, 16, 54, 62, 49, 35], ⟨47, true, (96517/1000000)⟩⟩, ⟨.polynomial 43, [15, 40, 5, 45, 24, 42, 20], ⟨278, true, (114719/1000000)⟩⟩, ⟨.polynomial 17, [20, 1, 51], ⟨34, true, (67883/200000)⟩⟩, ⟨.polynomial 18, [60, 6, 5], ⟨45, true, (457943/1000000)⟩⟩]
def state26 : List Endpoint := [⟨45, true, (457943/1000000)⟩, ⟨34, true, (67883/200000)⟩, ⟨278, true, (114719/1000000)⟩, ⟨47, true, (96517/1000000)⟩, ⟨567, true, (85811/500000)⟩, ⟨568, true, (13311/62500)⟩, ⟨456, true, (221213/1000000)⟩, ⟨56, true, (14373/100000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 19, [61, 24, 10], ⟨14, true, (462499/1000000)⟩⟩, ⟨.polynomial 44, [4, 10, 46], ⟨48, true, (58609/200000)⟩⟩, ⟨.polynomial 20, [9, 13, 7], ⟨58, true, (527293/1000000)⟩⟩, ⟨.polynomial 21, [30, 59, 18], ⟨235, true, (487943/1000000)⟩⟩, ⟨.polynomial 22, [12, 60, 10], ⟨245, true, (457523/1000000)⟩⟩, ⟨.polynomial 46, [63, 7, 50], ⟨248, true, (300719/1000000)⟩⟩, ⟨.polynomial 23, [62, 32, 10], ⟨257, true, (406681/1000000)⟩⟩, ⟨.polynomial 24, [63, 32, 12], ⟨258, true, (247707/500000)⟩⟩]
def state27 : List Endpoint := [⟨258, true, (247707/500000)⟩, ⟨257, true, (406681/1000000)⟩, ⟨248, true, (300719/1000000)⟩, ⟨245, true, (457523/1000000)⟩, ⟨235, true, (487943/1000000)⟩, ⟨58, true, (527293/1000000)⟩, ⟨48, true, (58609/200000)⟩, ⟨14, true, (462499/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 47, [61, 58, 22], ⟨345, true, (145631/500000)⟩⟩, ⟨.polynomial 25, [8, 50], ⟨15, true, (150549/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [51, 16, 17, 71, 78, 28, 6], ⟨236, true, (98843/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,7, false⟩, [52, 17, 18, 72, 41, 69, 4], ⟨267, true, (142451/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [53, 18, 19, 73, 75, 6, 4], ⟨268, true, (190507/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [53, 66, 71, 34, 77, 25, 74], ⟨67, true, (104723/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,5, false⟩, [54, 67, 72, 35, 9, 5], ⟨457, true, (13189/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, false⟩, [53, 64, 28, 4, 11, 66], ⟨356, true, (7991/40000)⟩⟩]
def state28 : List Endpoint := [⟨356, true, (7991/40000)⟩, ⟨457, true, (13189/125000)⟩, ⟨67, true, (104723/1000000)⟩, ⟨268, true, (190507/1000000)⟩, ⟨267, true, (142451/1000000)⟩, ⟨236, true, (98843/500000)⟩, ⟨15, true, (150549/1000000)⟩, ⟨345, true, (145631/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [53, 22, 72, 24, 81, 15, 6], ⟨16, true, (77377/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,4, true⟩, [54, 23, 73, 25, 57, 51], ⟨346, false, (137701/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,8, false⟩, [55, 24, 74, 26, 54, 51], ⟨468, false, (531617/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [0, 62, 64, 66, 20, 31, 81], ⟨37, true, (150661/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [1, 63, 65, 67, 38, 9, 79], ⟨237, true, (77263/500000)⟩⟩, ⟨.polynomial 26, [1, 24, 74], ⟨34, true, (170089/500000)⟩⟩, ⟨.polynomial 48, [34, 29, 6], ⟨35, true, (519703/1000000)⟩⟩, ⟨.polynomial 27, [35, 6, 72], ⟨13, true, (26497/62500)⟩⟩]
def state29 : List Endpoint := [⟨13, true, (26497/62500)⟩, ⟨35, true, (519703/1000000)⟩, ⟨34, true, (170089/500000)⟩, ⟨237, true, (77263/500000)⟩, ⟨37, true, (150661/1000000)⟩, ⟨468, false, (531617/1000000)⟩, ⟨346, false, (137701/250000)⟩, ⟨16, true, (77377/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨13, true, (26497/62500)⟩, ⟨35, true, (519703/1000000)⟩, ⟨34, true, (170089/500000)⟩, ⟨237, true, (77263/500000)⟩, ⟨37, true, (150661/1000000)⟩, ⟨346, false, (137701/250000)⟩, ⟨16, true, (77377/500000)⟩, ⟨356, true, (7991/40000)⟩, ⟨457, true, (13189/125000)⟩, ⟨67, true, (104723/1000000)⟩, ⟨268, true, (190507/1000000)⟩, ⟨267, true, (142451/1000000)⟩, ⟨236, true, (98843/500000)⟩, ⟨245, true, (457523/1000000)⟩, ⟨58, true, (527293/1000000)⟩, ⟨48, true, (58609/200000)⟩, ⟨45, true, (457943/1000000)⟩, ⟨567, true, (85811/500000)⟩, ⟨568, true, (13311/62500)⟩, ⟨146, true, (215143/1000000)⟩, ⟨126, true, (2607/20000)⟩, ⟨27, true, (115373/1000000)⟩, ⟨137, true, (72309/500000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 19, 21, 22, 24, 28, 29, 34, 37, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 29, [52, 6, 19], ⟨14, true, (462897/1000000)⟩⟩, ⟨.polynomial 0, [4, 50, 45], ⟨234, true, (170263/500000)⟩⟩, ⟨.polynomial 30, [14, 49, 9], ⟨235, true, (490461/1000000)⟩⟩, ⟨.polynomial 31, [15, 23, 43], ⟨123, true, (105259/250000)⟩⟩, ⟨.polynomial 33, [51, 15, 21], ⟨257, true, (407073/1000000)⟩⟩, ⟨.polynomial 34, [52, 15, 23], ⟨258, true, (496483/1000000)⟩⟩, ⟨.polynomial 35, [50, 47, 14], ⟨345, true, (36439/125000)⟩⟩, ⟨.polynomial 36, [3, 50, 57, 53, 38], ⟨138, true, (24193/200000)⟩⟩]
def state30 : List Endpoint := [⟨138, true, (24193/200000)⟩, ⟨345, true, (36439/125000)⟩, ⟨258, true, (496483/1000000)⟩, ⟨257, true, (407073/1000000)⟩, ⟨123, true, (105259/250000)⟩, ⟨235, true, (490461/1000000)⟩, ⟨234, true, (170263/500000)⟩, ⟨14, true, (462897/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 37, [5, 48, 20, 50, 37], ⟨356, true, (20013/100000)⟩⟩, ⟨.polynomial 38, [22, 53, 58, 2, 40], ⟨457, true, (105547/1000000)⟩⟩, ⟨.polynomial 4, [58, 1, 57, 52, 40], ⟨156, true, (129211/1000000)⟩⟩, ⟨.polynomial 6, [59, 63, 0, 69, 58, 10, 43], ⟨126, true, (65303/500000)⟩⟩, ⟨.polynomial 7, [14, 59, 57, 69, 64, 9, 40], ⟨36, true, (88461/500000)⟩⟩, ⟨.polynomial 9, [65, 7, 50, 70, 28, 60, 41], ⟨68, true, (171381/1000000)⟩⟩, ⟨.polynomial 10, [60, 61, 54, 27, 59, 62, 44], ⟨146, true, (215349/1000000)⟩⟩, ⟨.polynomial 40, [24, 58, 49, 17, 1, 59, 20], ⟨78, true, (20811/200000)⟩⟩]
def state31 : List Endpoint := [⟨78, true, (20811/200000)⟩, ⟨146, true, (215349/1000000)⟩, ⟨68, true, (171381/1000000)⟩, ⟨36, true, (88461/500000)⟩, ⟨126, true, (65303/500000)⟩, ⟨156, true, (129211/1000000)⟩, ⟨457, true, (105547/1000000)⟩, ⟨356, true, (20013/100000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 12, [74, 56, 68, 12, 71, 62, 49], ⟨246, true, (71803/500000)⟩⟩, ⟨.polynomial 13, [74, 57, 64, 17, 72, 59, 46], ⟨56, true, (144017/1000000)⟩⟩, ⟨.polynomial 14, [34, 58, 0, 64, 70, 60, 51], ⟨456, true, (44323/200000)⟩⟩, ⟨.polynomial 41, [1, 11, 5, 61, 33, 59, 52], ⟨568, true, (107141/500000)⟩⟩, ⟨.polynomial 42, [67, 42, 31, 62, 15, 60, 49], ⟨567, true, (3443/20000)⟩⟩, ⟨.polynomial 49, [80, 11, 22, 70, 78, 65, 51], ⟨47, true, (97067/1000000)⟩⟩, ⟨.polynomial 43, [20, 56, 5, 61, 34, 58, 27], ⟨278, true, (1439/12500)⟩⟩, ⟨.polynomial 17, [27, 1, 67], ⟨34, true, (42591/125000)⟩⟩]
def state32 : List Endpoint := [⟨34, true, (42591/125000)⟩, ⟨278, true, (1439/12500)⟩, ⟨47, true, (97067/1000000)⟩, ⟨567, true, (3443/20000)⟩, ⟨568, true, (107141/500000)⟩, ⟨456, true, (44323/200000)⟩, ⟨56, true, (144017/1000000)⟩, ⟨246, true, (71803/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 18, [76, 6, 5], ⟨45, true, (57329/125000)⟩⟩, ⟨.polynomial 19, [77, 31, 10], ⟨14, true, (463103/1000000)⟩⟩, ⟨.polynomial 44, [4, 10, 62], ⟨48, true, (147061/500000)⟩⟩, ⟨.polynomial 20, [9, 13, 7], ⟨58, true, (6621/12500)⟩⟩, ⟨.polynomial 21, [40, 75, 19], ⟨235, true, (7669/15625)⟩⟩, ⟨.polynomial 22, [12, 76, 10], ⟨245, true, (458221/1000000)⟩⟩, ⟨.polynomial 46, [79, 7, 66], ⟨248, true, (941/3125)⟩⟩, ⟨.polynomial 23, [78, 42, 10], ⟨257, true, (407601/1000000)⟩⟩]
def state33 : List Endpoint := [⟨257, true, (407601/1000000)⟩, ⟨248, true, (941/3125)⟩, ⟨245, true, (458221/1000000)⟩, ⟨235, true, (7669/15625)⟩, ⟨58, true, (6621/12500)⟩, ⟨48, true, (147061/500000)⟩, ⟨14, true, (463103/1000000)⟩, ⟨45, true, (57329/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 24, [79, 42, 12], ⟨258, true, (497789/1000000)⟩⟩, ⟨.polynomial 47, [77, 74, 23], ⟨345, true, (291547/1000000)⟩⟩, ⟨.polynomial 25, [8, 66], ⟨15, true, (75373/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [67, 16, 17, 87, 94, 33, 6], ⟨236, true, (99141/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,7, false⟩, [68, 17, 18, 88, 57, 85, 4], ⟨267, true, (35647/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [69, 18, 19, 89, 91, 6, 4], ⟨268, true, (190997/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [69, 82, 87, 41, 93, 25, 90], ⟨67, true, (4193/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,5, false⟩, [70, 83, 88, 42, 9, 5], ⟨457, true, (2113/20000)⟩⟩]
def state34 : List Endpoint := [⟨457, true, (2113/20000)⟩, ⟨67, true, (4193/40000)⟩, ⟨268, true, (190997/1000000)⟩, ⟨267, true, (35647/250000)⟩, ⟨236, true, (99141/500000)⟩, ⟨15, true, (75373/500000)⟩, ⟨345, true, (291547/1000000)⟩, ⟨258, true, (497789/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨457, true, (2113/20000)⟩, ⟨67, true, (4193/40000)⟩, ⟨268, true, (190997/1000000)⟩, ⟨267, true, (35647/250000)⟩, ⟨236, true, (99141/500000)⟩, ⟨15, true, (75373/500000)⟩, ⟨245, true, (458221/1000000)⟩, ⟨235, true, (7669/15625)⟩, ⟨58, true, (6621/12500)⟩, ⟨48, true, (147061/500000)⟩, ⟨14, true, (463103/1000000)⟩, ⟨45, true, (57329/125000)⟩, ⟨34, true, (42591/125000)⟩, ⟨47, true, (97067/1000000)⟩, ⟨567, true, (3443/20000)⟩, ⟨568, true, (107141/500000)⟩, ⟨456, true, (44323/200000)⟩, ⟨56, true, (144017/1000000)⟩, ⟨246, true, (71803/500000)⟩, ⟨146, true, (215349/1000000)⟩, ⟨36, true, (88461/500000)⟩, ⟨126, true, (65303/500000)⟩, ⟨234, true, (170263/500000)⟩, ⟨27, true, (115373/1000000)⟩, ⟨137, true, (72309/500000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 25, 27, 28, 38, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 3,5, false⟩, [31, 42, 21, 4, 7, 44], ⟨356, true, (8023/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [31, 17, 50, 19, 59, 11, 6], ⟨16, true, (154901/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,4, true⟩, [32, 18, 51, 20, 35, 29], ⟨346, false, (275381/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,8, false⟩, [33, 19, 52, 21, 32, 29], ⟨468, false, (33221/62500)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [0, 40, 42, 44, 16, 24, 59], ⟨37, true, (151027/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [1, 41, 43, 45, 27, 9, 57], ⟨237, true, (19341/125000)⟩⟩, ⟨.polynomial 26, [1, 19, 52], ⟨34, true, (170547/500000)⟩⟩, ⟨.polynomial 48, [27, 24, 6], ⟨35, true, (260757/500000)⟩⟩]
def state35 : List Endpoint := [⟨35, true, (260757/500000)⟩, ⟨34, true, (170547/500000)⟩, ⟨237, true, (19341/125000)⟩, ⟨37, true, (151027/1000000)⟩, ⟨468, false, (33221/62500)⟩, ⟨346, false, (275381/500000)⟩, ⟨16, true, (154901/1000000)⟩, ⟨356, true, (8023/40000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 27, [28, 6, 50], ⟨13, true, (424823/1000000)⟩⟩, ⟨.polynomial 29, [63, 7, 28], ⟨14, true, (1853/4000)⟩⟩, ⟨.polynomial 0, [4, 61, 56], ⟨234, true, (42591/125000)⟩⟩, ⟨.polynomial 30, [15, 60, 10], ⟨235, true, (491857/1000000)⟩⟩, ⟨.polynomial 31, [16, 33, 54], ⟨123, true, (6592/15625)⟩⟩, ⟨.polynomial 33, [62, 16, 27], ⟨257, true, (203869/500000)⟩⟩, ⟨.polynomial 34, [63, 16, 29], ⟨258, true, (498279/1000000)⟩⟩, ⟨.polynomial 35, [61, 58, 15], ⟨345, true, (5833/20000)⟩⟩]
def state36 : List Endpoint := [⟨345, true, (5833/20000)⟩, ⟨258, true, (498279/1000000)⟩, ⟨257, true, (203869/500000)⟩, ⟨123, true, (6592/15625)⟩, ⟨235, true, (491857/1000000)⟩, ⟨234, true, (42591/125000)⟩, ⟨14, true, (1853/4000)⟩, ⟨13, true, (424823/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 36, [3, 61, 68, 64, 49], ⟨138, true, (24217/200000)⟩⟩, ⟨.polynomial 37, [5, 59, 21, 61, 48], ⟨356, true, (100361/500000)⟩⟩, ⟨.polynomial 50, [6, 59, 70, 61, 43], ⟨358, true, (1793/15625)⟩⟩, ⟨.polynomial 38, [25, 65, 70, 3, 52], ⟨457, true, (21133/200000)⟩⟩, ⟨.polynomial 4, [70, 2, 69, 64, 52], ⟨156, true, (129433/1000000)⟩⟩, ⟨.polynomial 6, [71, 75, 0, 81, 70, 11, 55], ⟨126, true, (26141/200000)⟩⟩, ⟨.polynomial 7, [15, 71, 69, 81, 76, 10, 52], ⟨36, true, (88617/500000)⟩⟩, ⟨.polynomial 9, [77, 8, 62, 82, 32, 72, 53], ⟨68, true, (21471/125000)⟩⟩]
def state37 : List Endpoint := [⟨68, true, (21471/125000)⟩, ⟨36, true, (88617/500000)⟩, ⟨126, true, (26141/200000)⟩, ⟨156, true, (129433/1000000)⟩, ⟨457, true, (21133/200000)⟩, ⟨358, true, (1793/15625)⟩, ⟨356, true, (100361/500000)⟩, ⟨138, true, (24217/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 10, [72, 73, 66, 30, 71, 74, 56], ⟨146, true, (53859/250000)⟩⟩, ⟨.polynomial 40, [26, 70, 61, 18, 1, 71, 22], ⟨78, true, (1043/10000)⟩⟩, ⟨.polynomial 12, [86, 68, 80, 13, 83, 74, 61], ⟨246, true, (71863/500000)⟩⟩, ⟨.polynomial 13, [86, 69, 76, 18, 84, 71, 58], ⟨56, true, (144139/1000000)⟩⟩, ⟨.polynomial 14, [39, 70, 0, 76, 82, 72, 63], ⟨456, true, (221793/1000000)⟩⟩, ⟨.polynomial 41, [1, 12, 5, 73, 37, 71, 64], ⟨568, true, (53731/250000)⟩⟩, ⟨.polynomial 42, [79, 54, 33, 74, 16, 72, 61], ⟨567, true, (34467/200000)⟩⟩, ⟨.polynomial 49, [92, 11, 23, 82, 90, 77, 63], ⟨47, true, (19461/200000)⟩⟩]
def state38 : List Endpoint := [⟨47, true, (19461/200000)⟩, ⟨567, true, (34467/200000)⟩, ⟨568, true, (53731/250000)⟩, ⟨456, true, (221793/1000000)⟩, ⟨56, true, (144139/1000000)⟩, ⟨246, true, (71863/500000)⟩, ⟨78, true, (1043/10000)⟩, ⟨146, true, (53859/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨47, true, (19461/200000)⟩, ⟨567, true, (34467/200000)⟩, ⟨568, true, (53731/250000)⟩, ⟨456, true, (221793/1000000)⟩, ⟨56, true, (144139/1000000)⟩, ⟨246, true, (71863/500000)⟩, ⟨78, true, (1043/10000)⟩, ⟨146, true, (53859/250000)⟩, ⟨68, true, (21471/125000)⟩, ⟨36, true, (88617/500000)⟩, ⟨126, true, (26141/200000)⟩, ⟨457, true, (21133/200000)⟩, ⟨358, true, (1793/15625)⟩, ⟨356, true, (100361/500000)⟩, ⟨235, true, (491857/1000000)⟩, ⟨234, true, (42591/125000)⟩, ⟨237, true, (19341/125000)⟩, ⟨37, true, (151027/1000000)⟩, ⟨346, false, (275381/500000)⟩, ⟨16, true, (154901/1000000)⟩, ⟨268, true, (190997/1000000)⟩, ⟨267, true, (35647/250000)⟩, ⟨236, true, (99141/500000)⟩, ⟨27, true, (115373/1000000)⟩, ⟨137, true, (72309/500000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 20, 21, 26, 27, 29, 30, 34, 35, 36, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 51, [14, 36, 12, 21, 51, 1, 28], ⟨367, true, (2909/31250)⟩⟩, ⟨.polynomial 43, [16, 37, 6, 42, 23, 39, 19], ⟨278, true, (28821/250000)⟩⟩, ⟨.polynomial 17, [19, 2, 48], ⟨34, true, (85333/250000)⟩⟩, ⟨.polynomial 18, [56, 7, 6], ⟨45, true, (114733/250000)⟩⟩, ⟨.polynomial 19, [57, 23, 11], ⟨14, true, (463337/1000000)⟩⟩, ⟨.polynomial 44, [5, 11, 43], ⟨48, true, (58921/200000)⟩⟩, ⟨.polynomial 20, [10, 14, 8], ⟨58, true, (530831/1000000)⟩⟩, ⟨.polynomial 21, [29, 55, 20], ⟨235, true, (123001/250000)⟩⟩]
def state39 : List Endpoint := [⟨235, true, (123001/250000)⟩, ⟨58, true, (530831/1000000)⟩, ⟨48, true, (58921/200000)⟩, ⟨14, true, (463337/1000000)⟩, ⟨45, true, (114733/250000)⟩, ⟨34, true, (85333/250000)⟩, ⟨278, true, (28821/250000)⟩, ⟨367, true, (2909/31250)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 22, [13, 56, 11], ⟨245, true, (458519/1000000)⟩⟩, ⟨.polynomial 46, [59, 7, 47], ⟨248, true, (75321/250000)⟩⟩, ⟨.polynomial 23, [58, 31, 11], ⟨257, true, (407923/1000000)⟩⟩, ⟨.polynomial 24, [59, 31, 13], ⟨258, true, (498921/1000000)⟩⟩, ⟨.polynomial 47, [58, 55, 23], ⟨345, true, (58333/200000)⟩⟩, ⟨.polynomial 52, [59, 12, 53], ⟨346, true, (17443/62500)⟩⟩, ⟨.polynomial 25, [9, 48], ⟨15, true, (75411/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [49, 18, 19, 68, 75, 30, 7], ⟨236, true, (3102/15625)⟩⟩]
def state40 : List Endpoint := [⟨236, true, (3102/15625)⟩, ⟨15, true, (75411/500000)⟩, ⟨346, true, (17443/62500)⟩, ⟨345, true, (58333/200000)⟩, ⟨258, true, (498921/1000000)⟩, ⟨257, true, (407923/1000000)⟩, ⟨248, true, (75321/250000)⟩, ⟨245, true, (458519/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,7, false⟩, [50, 19, 20, 69, 39, 66, 5], ⟨267, true, (142637/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [51, 20, 21, 70, 72, 7, 5], ⟨268, true, (191221/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [51, 64, 68, 34, 74, 27, 71], ⟨67, true, (104869/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,5, false⟩, [52, 65, 69, 35, 10, 6], ⟨457, true, (105709/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, false⟩, [51, 62, 30, 4, 12, 64], ⟨356, true, (100453/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [51, 24, 69, 26, 78, 16, 6], ⟨16, true, (154959/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,4, true⟩, [52, 25, 70, 27, 55, 49], ⟨346, false, (110149/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,8, false⟩, [53, 26, 71, 28, 52, 49], ⟨468, false, (531503/1000000)⟩⟩]
def state41 : List Endpoint := [⟨468, false, (531503/1000000)⟩, ⟨346, false, (110149/200000)⟩, ⟨16, true, (154959/1000000)⟩, ⟨356, true, (100453/500000)⟩, ⟨457, true, (105709/1000000)⟩, ⟨67, true, (104869/1000000)⟩, ⟨268, true, (191221/1000000)⟩, ⟨267, true, (142637/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [0, 60, 62, 64, 21, 33, 78], ⟨37, true, (15119/100000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [1, 61, 63, 65, 40, 9, 76], ⟨237, true, (154811/1000000)⟩⟩, ⟨.polynomial 26, [1, 26, 72], ⟨34, true, (68299/200000)⟩⟩, ⟨.polynomial 48, [36, 31, 6], ⟨35, true, (522279/1000000)⟩⟩, ⟨.polynomial 27, [37, 6, 70], ⟨13, true, (425193/1000000)⟩⟩, ⟨.polynomial 29, [82, 7, 36], ⟨14, true, (92679/200000)⟩⟩, ⟨.polynomial 0, [4, 80, 76], ⟨234, true, (340811/1000000)⟩⟩, ⟨.polynomial 30, [15, 79, 10], ⟨235, true, (246217/500000)⟩⟩]
def state42 : List Endpoint := [⟨235, true, (246217/500000)⟩, ⟨234, true, (340811/1000000)⟩, ⟨14, true, (92679/200000)⟩, ⟨13, true, (425193/1000000)⟩, ⟨35, true, (522279/1000000)⟩, ⟨34, true, (68299/200000)⟩, ⟨237, true, (154811/1000000)⟩, ⟨37, true, (15119/100000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨235, true, (246217/500000)⟩, ⟨234, true, (340811/1000000)⟩, ⟨14, true, (92679/200000)⟩, ⟨13, true, (425193/1000000)⟩, ⟨35, true, (522279/1000000)⟩, ⟨34, true, (68299/200000)⟩, ⟨237, true, (154811/1000000)⟩, ⟨37, true, (15119/100000)⟩, ⟨346, false, (110149/200000)⟩, ⟨16, true, (154959/1000000)⟩, ⟨457, true, (105709/1000000)⟩, ⟨67, true, (104869/1000000)⟩, ⟨268, true, (191221/1000000)⟩, ⟨267, true, (142637/1000000)⟩, ⟨236, true, (3102/15625)⟩, ⟨346, true, (17443/62500)⟩, ⟨245, true, (458519/1000000)⟩, ⟨58, true, (530831/1000000)⟩, ⟨48, true, (58921/200000)⟩, ⟨45, true, (114733/250000)⟩, ⟨567, true, (34467/200000)⟩, ⟨568, true, (53731/250000)⟩, ⟨126, true, (26141/200000)⟩, ⟨27, true, (115373/1000000)⟩, ⟨137, true, (72309/500000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 18, 23, 25, 26, 28, 33, 34, 42, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 31, [14, 22, 42], ⟨123, true, (422233/1000000)⟩⟩, ⟨.polynomial 33, [49, 14, 21], ⟨257, true, (101993/250000)⟩⟩, ⟨.polynomial 34, [50, 14, 23], ⟨258, true, (99829/200000)⟩⟩, ⟨.polynomial 35, [49, 46, 13], ⟨345, true, (291709/1000000)⟩⟩, ⟨.polynomial 36, [3, 49, 55, 51, 37], ⟨138, true, (60567/500000)⟩⟩, ⟨.polynomial 37, [5, 47, 19, 49, 36], ⟨356, true, (100483/500000)⟩⟩, ⟨.polynomial 50, [6, 47, 57, 49, 31], ⟨358, true, (57433/500000)⟩⟩, ⟨.polynomial 38, [23, 53, 57, 3, 40], ⟨457, true, (21143/200000)⟩⟩]
def state43 : List Endpoint := [⟨457, true, (21143/200000)⟩, ⟨358, true, (57433/500000)⟩, ⟨356, true, (100483/500000)⟩, ⟨138, true, (60567/500000)⟩, ⟨345, true, (291709/1000000)⟩, ⟨258, true, (99829/200000)⟩, ⟨257, true, (101993/250000)⟩, ⟨123, true, (422233/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 4, [57, 2, 56, 52, 40], ⟨156, true, (5181/40000)⟩⟩, ⟨.polynomial 6, [58, 62, 0, 68, 57, 11, 43], ⟨126, true, (65373/500000)⟩⟩, ⟨.polynomial 7, [15, 58, 25, 68, 63, 10, 40], ⟨36, true, (88693/500000)⟩⟩, ⟨.polynomial 9, [64, 8, 50, 69, 29, 59, 41], ⟨68, true, (3439/20000)⟩⟩, ⟨.polynomial 10, [59, 60, 54, 28, 27, 61, 44], ⟨146, true, (43101/200000)⟩⟩, ⟨.polynomial 40, [24, 58, 49, 18, 1, 59, 21], ⟨78, true, (104409/1000000)⟩⟩, ⟨.polynomial 12, [73, 56, 67, 13, 70, 61, 49], ⟨246, true, (71887/500000)⟩⟩, ⟨.polynomial 13, [73, 57, 63, 18, 71, 59, 46], ⟨56, true, (144191/1000000)⟩⟩]
def state44 : List Endpoint := [⟨56, true, (144191/1000000)⟩, ⟨246, true, (71887/500000)⟩, ⟨78, true, (104409/1000000)⟩, ⟨146, true, (43101/200000)⟩, ⟨68, true, (3439/20000)⟩, ⟨36, true, (88693/500000)⟩, ⟨126, true, (65373/500000)⟩, ⟨156, true, (5181/40000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 14, [35, 58, 0, 63, 69, 60, 51], ⟨456, true, (22187/100000)⟩⟩, ⟨.polynomial 41, [1, 12, 5, 61, 34, 59, 52], ⟨568, true, (215227/1000000)⟩⟩, ⟨.polynomial 42, [66, 42, 31, 62, 16, 60, 49], ⟨567, true, (431/2500)⟩⟩, ⟨.polynomial 49, [79, 11, 23, 69, 77, 65, 51], ⟨47, true, (48703/500000)⟩⟩, ⟨.polynomial 51, [20, 56, 13, 33, 71, 1, 48], ⟨367, true, (18637/200000)⟩⟩, ⟨.polynomial 43, [22, 57, 6, 62, 35, 59, 29], ⟨278, true, (115351/1000000)⟩⟩, ⟨.polynomial 17, [29, 2, 68], ⟨34, true, (85399/250000)⟩⟩, ⟨.polynomial 18, [76, 7, 6], ⟨45, true, (459061/1000000)⟩⟩]
def state45 : List Endpoint := [⟨45, true, (459061/1000000)⟩, ⟨34, true, (85399/250000)⟩, ⟨278, true, (115351/1000000)⟩, ⟨367, true, (18637/200000)⟩, ⟨47, true, (48703/500000)⟩, ⟨567, true, (431/2500)⟩, ⟨568, true, (215227/1000000)⟩, ⟨456, true, (22187/100000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 19, [77, 33, 11], ⟨14, true, (57933/125000)⟩⟩, ⟨.polynomial 44, [5, 11, 63], ⟨48, true, (58963/200000)⟩⟩, ⟨.polynomial 20, [10, 14, 8], ⟨58, true, (66421/125000)⟩⟩, ⟨.polynomial 21, [41, 75, 21], ⟨235, true, (246247/500000)⟩⟩, ⟨.polynomial 22, [13, 76, 11], ⟨245, true, (114661/250000)⟩⟩, ⟨.polynomial 46, [79, 7, 67], ⟨248, true, (301351/1000000)⟩⟩, ⟨.polynomial 23, [78, 43, 11], ⟨257, true, (408037/1000000)⟩⟩, ⟨.polynomial 24, [79, 43, 13], ⟨258, true, (62431/125000)⟩⟩]
def state46 : List Endpoint := [⟨258, true, (62431/125000)⟩, ⟨257, true, (408037/1000000)⟩, ⟨248, true, (301351/1000000)⟩, ⟨245, true, (114661/250000)⟩, ⟨235, true, (246247/500000)⟩, ⟨58, true, (66421/125000)⟩, ⟨48, true, (58963/200000)⟩, ⟨14, true, (57933/125000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨258, true, (62431/125000)⟩, ⟨257, true, (408037/1000000)⟩, ⟨248, true, (301351/1000000)⟩, ⟨245, true, (114661/250000)⟩, ⟨235, true, (246247/500000)⟩, ⟨58, true, (66421/125000)⟩, ⟨48, true, (58963/200000)⟩, ⟨14, true, (57933/125000)⟩, ⟨45, true, (459061/1000000)⟩, ⟨34, true, (85399/250000)⟩, ⟨367, true, (18637/200000)⟩, ⟨47, true, (48703/500000)⟩, ⟨567, true, (431/2500)⟩, ⟨568, true, (215227/1000000)⟩, ⟨456, true, (22187/100000)⟩, ⟨56, true, (144191/1000000)⟩, ⟨246, true, (71887/500000)⟩, ⟨146, true, (43101/200000)⟩, ⟨36, true, (88693/500000)⟩, ⟨126, true, (65373/500000)⟩, ⟨457, true, (21143/200000)⟩, ⟨234, true, (340811/1000000)⟩, ⟨237, true, (154811/1000000)⟩, ⟨27, true, (115373/1000000)⟩, ⟨137, true, (72309/500000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 24, 33, 38, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 47, [46, 43, 20], ⟨345, true, (58343/200000)⟩⟩, ⟨.polynomial 52, [47, 11, 41], ⟨346, true, (55837/200000)⟩⟩, ⟨.polynomial 25, [9, 36], ⟨15, true, (150863/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [37, 17, 18, 56, 63, 24, 7], ⟨236, true, (19863/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,7, false⟩, [38, 18, 19, 57, 27, 54, 5], ⟨267, true, (28531/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [39, 19, 20, 58, 60, 7, 5], ⟨268, true, (191321/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [39, 52, 56, 28, 62, 24, 59], ⟨67, true, (10489/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,5, false⟩, [40, 53, 57, 29, 10, 6], ⟨457, true, (52867/500000)⟩⟩]
def state47 : List Endpoint := [⟨457, true, (52867/500000)⟩, ⟨67, true, (10489/100000)⟩, ⟨268, true, (191321/1000000)⟩, ⟨267, true, (28531/200000)⟩, ⟨236, true, (19863/100000)⟩, ⟨15, true, (150863/1000000)⟩, ⟨346, true, (55837/200000)⟩, ⟨345, true, (58343/200000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 3,5, false⟩, [39, 50, 27, 4, 12, 52], ⟨356, true, (100521/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [39, 23, 57, 25, 66, 16, 6], ⟨16, true, (38747/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,4, true⟩, [40, 24, 58, 26, 43, 37], ⟨346, false, (275369/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,8, false⟩, [41, 25, 59, 27, 40, 37], ⟨468, false, (53149/100000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [0, 48, 50, 52, 21, 30, 66], ⟨37, true, (30253/200000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [1, 49, 51, 53, 34, 9, 64], ⟨237, true, (30969/200000)⟩⟩, ⟨.polynomial 26, [1, 25, 60], ⟨34, true, (341671/1000000)⟩⟩, ⟨.polynomial 48, [33, 30, 6], ⟨35, true, (522619/1000000)⟩⟩]
def state48 : List Endpoint := [⟨35, true, (522619/1000000)⟩, ⟨34, true, (341671/1000000)⟩, ⟨237, true, (30969/200000)⟩, ⟨37, true, (30253/200000)⟩, ⟨468, false, (53149/100000)⟩, ⟨346, false, (275369/500000)⟩, ⟨16, true, (38747/250000)⟩, ⟨356, true, (100521/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 27, [34, 6, 58], ⟨13, true, (212687/500000)⟩⟩, ⟨.polynomial 29, [70, 7, 34], ⟨14, true, (463493/1000000)⟩⟩, ⟨.polynomial 0, [4, 68, 64], ⟨234, true, (68169/200000)⟩⟩, ⟨.polynomial 30, [15, 67, 10], ⟨235, true, (7698/15625)⟩⟩, ⟨.polynomial 31, [16, 39, 62], ⟨123, true, (52797/125000)⟩⟩, ⟨.polynomial 33, [69, 16, 33], ⟨257, true, (81611/200000)⟩⟩, ⟨.polynomial 34, [70, 16, 35], ⟨258, true, (124887/250000)⟩⟩, ⟨.polynomial 35, [69, 66, 15], ⟨345, true, (145867/500000)⟩⟩]
def state49 : List Endpoint := [⟨345, true, (145867/500000)⟩, ⟨258, true, (124887/250000)⟩, ⟨257, true, (81611/200000)⟩, ⟨123, true, (52797/125000)⟩, ⟨235, true, (7698/15625)⟩, ⟨234, true, (68169/200000)⟩, ⟨14, true, (463493/1000000)⟩, ⟨13, true, (212687/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 36, [3, 69, 75, 71, 57], ⟨138, true, (60577/500000)⟩⟩, ⟨.polynomial 37, [5, 67, 21, 69, 56], ⟨356, true, (201067/1000000)⟩⟩, ⟨.polynomial 50, [6, 67, 77, 69, 51], ⟨358, true, (3591/31250)⟩⟩, ⟨.polynomial 38, [30, 73, 77, 3, 60], ⟨457, true, (13217/125000)⟩⟩, ⟨.polynomial 4, [77, 2, 76, 72, 60], ⟨156, true, (129563/1000000)⟩⟩, ⟨.polynomial 6, [78, 82, 0, 88, 77, 11, 63], ⟨126, true, (8173/62500)⟩⟩, ⟨.polynomial 7, [15, 78, 28, 88, 83, 10, 60], ⟨36, true, (22183/125000)⟩⟩, ⟨.polynomial 9, [84, 8, 70, 89, 37, 79, 61], ⟨68, true, (172033/1000000)⟩⟩]
def state50 : List Endpoint := [⟨68, true, (172033/1000000)⟩, ⟨36, true, (22183/125000)⟩, ⟨126, true, (8173/62500)⟩, ⟨156, true, (129563/1000000)⟩, ⟨457, true, (13217/125000)⟩, ⟨358, true, (3591/31250)⟩, ⟨356, true, (201067/1000000)⟩, ⟨138, true, (60577/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 10, [79, 80, 74, 35, 30, 81, 64], ⟨146, true, (215557/1000000)⟩⟩, ⟨.polynomial 40, [26, 78, 69, 18, 1, 79, 22], ⟨78, true, (52229/500000)⟩⟩, ⟨.polynomial 12, [93, 76, 87, 13, 90, 81, 69], ⟨246, true, (71897/500000)⟩⟩, ⟨.polynomial 13, [93, 77, 83, 18, 91, 79, 66], ⟨56, true, (144217/1000000)⟩⟩, ⟨.polynomial 14, [44, 78, 0, 83, 89, 80, 71], ⟨456, true, (44381/200000)⟩⟩, ⟨.polynomial 41, [1, 12, 5, 81, 42, 79, 72], ⟨568, true, (107683/500000)⟩⟩, ⟨.polynomial 42, [86, 62, 33, 82, 16, 80, 69], ⟨567, true, (21553/125000)⟩⟩, ⟨.polynomial 49, [99, 11, 23, 89, 97, 85, 71], ⟨47, true, (1949/20000)⟩⟩]
def state51 : List Endpoint := [⟨47, true, (1949/20000)⟩, ⟨567, true, (21553/125000)⟩, ⟨568, true, (107683/500000)⟩, ⟨456, true, (44381/200000)⟩, ⟨56, true, (144217/1000000)⟩, ⟨246, true, (71897/500000)⟩, ⟨78, true, (52229/500000)⟩, ⟨146, true, (215557/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨47, true, (1949/20000)⟩, ⟨567, true, (21553/125000)⟩, ⟨568, true, (107683/500000)⟩, ⟨456, true, (44381/200000)⟩, ⟨56, true, (144217/1000000)⟩, ⟨246, true, (71897/500000)⟩, ⟨78, true, (52229/500000)⟩, ⟨146, true, (215557/1000000)⟩, ⟨36, true, (22183/125000)⟩, ⟨126, true, (8173/62500)⟩, ⟨156, true, (129563/1000000)⟩, ⟨457, true, (13217/125000)⟩, ⟨358, true, (3591/31250)⟩, ⟨356, true, (201067/1000000)⟩, ⟨235, true, (7698/15625)⟩, ⟨234, true, (68169/200000)⟩, ⟨237, true, (30969/200000)⟩, ⟨37, true, (30253/200000)⟩, ⟨346, false, (275369/500000)⟩, ⟨16, true, (38747/250000)⟩, ⟨268, true, (191321/1000000)⟩, ⟨267, true, (28531/200000)⟩, ⟨236, true, (19863/100000)⟩, ⟨27, true, (115373/1000000)⟩, ⟨137, true, (72309/500000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 20, 21, 26, 27, 29, 30, 34, 35, 36, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 51, [14, 35, 12, 21, 50, 1, 27], ⟨367, true, (3729/40000)⟩⟩, ⟨.polynomial 43, [16, 36, 6, 41, 23, 38, 19], ⟨278, true, (115379/1000000)⟩⟩, ⟨.polynomial 17, [19, 2, 47], ⟨34, true, (68343/200000)⟩⟩, ⟨.polynomial 18, [55, 7, 6], ⟨45, true, (229561/500000)⟩⟩, ⟨.polynomial 19, [56, 23, 11], ⟨14, true, (92709/200000)⟩⟩, ⟨.polynomial 44, [5, 11, 42], ⟨48, true, (73727/250000)⟩⟩, ⟨.polynomial 21, [28, 53, 19], ⟨235, true, (492697/1000000)⟩⟩, ⟨.polynomial 22, [12, 54, 10], ⟨245, true, (458699/1000000)⟩⟩]
def state52 : List Endpoint := [⟨245, true, (458699/1000000)⟩, ⟨235, true, (492697/1000000)⟩, ⟨48, true, (73727/250000)⟩, ⟨14, true, (92709/200000)⟩, ⟨45, true, (229561/500000)⟩, ⟨34, true, (68343/200000)⟩, ⟨278, true, (115379/1000000)⟩, ⟨367, true, (3729/40000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 46, [57, 6, 45], ⟨248, true, (301379/1000000)⟩⟩, ⟨.polynomial 23, [56, 30, 10], ⟨257, true, (408079/1000000)⟩⟩, ⟨.polynomial 24, [57, 30, 12], ⟨258, true, (499687/1000000)⟩⟩, ⟨.polynomial 47, [56, 53, 22], ⟨345, true, (36467/125000)⟩⟩, ⟨.polynomial 52, [57, 11, 51], ⟨346, true, (11169/40000)⟩⟩, ⟨.polynomial 25, [8, 46], ⟨15, true, (15089/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [47, 17, 18, 66, 73, 29, 7], ⟨236, true, (99337/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,7, false⟩, [48, 18, 19, 67, 38, 64, 5], ⟨267, true, (71331/500000)⟩⟩]
def state53 : List Endpoint := [⟨267, true, (71331/500000)⟩, ⟨236, true, (99337/500000)⟩, ⟨15, true, (15089/100000)⟩, ⟨346, true, (11169/40000)⟩, ⟨345, true, (36467/125000)⟩, ⟨258, true, (499687/1000000)⟩, ⟨257, true, (408079/1000000)⟩, ⟨248, true, (301379/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [49, 19, 20, 68, 70, 7, 5], ⟨268, true, (191367/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [49, 62, 66, 33, 72, 25, 69], ⟨67, true, (104901/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,5, false⟩, [50, 63, 67, 34, 10, 6], ⟨457, true, (6609/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, false⟩, [49, 60, 28, 4, 12, 62], ⟨356, true, (2011/10000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [49, 23, 67, 25, 76, 15, 6], ⟨16, true, (155007/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,4, true⟩, [50, 24, 68, 26, 53, 47], ⟨346, false, (34421/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,8, false⟩, [51, 25, 69, 27, 50, 47], ⟨468, false, (132871/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [49, 4, 65, 68, 64, 30, 33], ⟨167, true, (119303/1000000)⟩⟩]
def state54 : List Endpoint := [⟨167, true, (119303/1000000)⟩, ⟨468, false, (132871/250000)⟩, ⟨346, false, (34421/62500)⟩, ⟨16, true, (155007/1000000)⟩, ⟨356, true, (2011/10000)⟩, ⟨457, true, (6609/62500)⟩, ⟨67, true, (104901/1000000)⟩, ⟨268, true, (191367/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [1, 59, 61, 63, 21, 32, 77], ⟨37, true, (1513/10000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [2, 60, 62, 64, 40, 10, 75], ⟨237, true, (154859/1000000)⟩⟩, ⟨.polynomial 26, [1, 26, 71], ⟨34, true, (1367/4000)⟩⟩, ⟨.polynomial 48, [35, 31, 7], ⟨35, true, (522781/1000000)⟩⟩, ⟨.polynomial 27, [36, 7, 69], ⟨13, true, (425471/1000000)⟩⟩, ⟨.polynomial 29, [81, 8, 36], ⟨14, true, (115891/250000)⟩⟩, ⟨.polynomial 53, [9, 12, 6], ⟨17, true, (379211/1000000)⟩⟩, ⟨.polynomial 0, [5, 80, 76], ⟨234, true, (340859/1000000)⟩⟩]
def state55 : List Endpoint := [⟨234, true, (340859/1000000)⟩, ⟨17, true, (379211/1000000)⟩, ⟨14, true, (115891/250000)⟩, ⟨13, true, (425471/1000000)⟩, ⟨35, true, (522781/1000000)⟩, ⟨34, true, (1367/4000)⟩, ⟨237, true, (154859/1000000)⟩, ⟨37, true, (1513/10000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨234, true, (340859/1000000)⟩, ⟨17, true, (379211/1000000)⟩, ⟨14, true, (115891/250000)⟩, ⟨13, true, (425471/1000000)⟩, ⟨35, true, (522781/1000000)⟩, ⟨34, true, (1367/4000)⟩, ⟨237, true, (154859/1000000)⟩, ⟨346, false, (34421/62500)⟩, ⟨16, true, (155007/1000000)⟩, ⟨356, true, (2011/10000)⟩, ⟨457, true, (6609/62500)⟩, ⟨67, true, (104901/1000000)⟩, ⟨268, true, (191367/1000000)⟩, ⟨267, true, (71331/500000)⟩, ⟨236, true, (99337/500000)⟩, ⟨346, true, (11169/40000)⟩, ⟨245, true, (458699/1000000)⟩, ⟨48, true, (73727/250000)⟩, ⟨45, true, (229561/500000)⟩, ⟨567, true, (21553/125000)⟩, ⟨568, true, (107683/500000)⟩, ⟨126, true, (8173/62500)⟩, ⟨137, true, (72309/500000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19, 24, 26, 28, 33, 34, 41, 56, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 87, 88, 89, 90, 91] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 30, [14, 43, 9], ⟨235, true, (246387/500000)⟩⟩, ⟨.polynomial 31, [15, 22, 38], ⟨123, true, (211221/500000)⟩⟩, ⟨.polynomial 33, [45, 15, 21], ⟨257, true, (204043/500000)⟩⟩, ⟨.polynomial 34, [46, 15, 23], ⟨258, true, (499733/1000000)⟩⟩, ⟨.polynomial 35, [45, 42, 14], ⟨345, true, (9117/31250)⟩⟩, ⟨.polynomial 37, [4, 42, 19, 44, 31], ⟨356, true, (201111/1000000)⟩⟩, ⟨.polynomial 38, [22, 47, 51, 1, 34], ⟨457, true, (21149/200000)⟩⟩, ⟨.polynomial 4, [51, 1, 50, 46, 34], ⟨156, true, (6479/50000)⟩⟩]
def state56 : List Endpoint := [⟨156, true, (6479/50000)⟩, ⟨457, true, (21149/200000)⟩, ⟨356, true, (201111/1000000)⟩, ⟨345, true, (9117/31250)⟩, ⟨258, true, (499733/1000000)⟩, ⟨257, true, (204043/500000)⟩, ⟨123, true, (211221/500000)⟩, ⟨235, true, (246387/500000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 6, [52, 56, 0, 60, 51, 10, 37], ⟨126, true, (65391/500000)⟩⟩, ⟨.polynomial 7, [14, 52, 24, 60, 57, 8, 34], ⟨36, true, (88749/500000)⟩⟩, ⟨.polynomial 9, [58, 6, 44, 61, 27, 53, 35], ⟨68, true, (17207/100000)⟩⟩, ⟨.polynomial 10, [53, 54, 48, 27, 26, 55, 38], ⟨146, true, (215579/1000000)⟩⟩, ⟨.polynomial 40, [23, 52, 43, 17, 1, 53, 19], ⟨78, true, (653/6250)⟩⟩, ⟨.polynomial 12, [65, 50, 61, 11, 62, 55, 43], ⟨246, true, (35951/250000)⟩⟩, ⟨.polynomial 13, [65, 51, 57, 17, 63, 53, 40], ⟨56, true, (144231/1000000)⟩⟩, ⟨.polynomial 14, [33, 52, 0, 57, 63, 54, 45], ⟨456, true, (221923/1000000)⟩⟩]
def state57 : List Endpoint := [⟨456, true, (221923/1000000)⟩, ⟨56, true, (144231/1000000)⟩, ⟨246, true, (35951/250000)⟩, ⟨78, true, (653/6250)⟩, ⟨146, true, (215579/1000000)⟩, ⟨68, true, (17207/100000)⟩, ⟨36, true, (88749/500000)⟩, ⟨126, true, (65391/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 42, [59, 38, 29, 55, 13, 53, 42], ⟨567, true, (172433/1000000)⟩⟩, ⟨.polynomial 49, [70, 10, 21, 62, 68, 58, 44], ⟨47, true, (1523/15625)⟩⟩, ⟨.polynomial 54, [57, 63, 62, 59, 16, 11, 45], ⟨147, true, (2317/15625)⟩⟩, ⟨.polynomial 43, [19, 50, 5, 55, 33, 52, 26], ⟨278, true, (115391/1000000)⟩⟩, ⟨.polynomial 55, [10, 28, 57], ⟨13, true, (85101/200000)⟩⟩, ⟨.polynomial 19, [69, 29, 9], ⟨14, true, (231793/500000)⟩⟩, ⟨.polynomial 44, [4, 9, 55], ⟨48, true, (36869/125000)⟩⟩, ⟨.polynomial 21, [37, 66, 17], ⟨235, true, (98557/200000)⟩⟩]
def state58 : List Endpoint := [⟨235, true, (98557/200000)⟩, ⟨48, true, (36869/125000)⟩, ⟨14, true, (231793/500000)⟩, ⟨13, true, (85101/200000)⟩, ⟨278, true, (115391/1000000)⟩, ⟨147, true, (2317/15625)⟩, ⟨47, true, (1523/15625)⟩, ⟨567, true, (172433/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨235, true, (98557/200000)⟩, ⟨48, true, (36869/125000)⟩, ⟨14, true, (231793/500000)⟩, ⟨13, true, (85101/200000)⟩, ⟨278, true, (115391/1000000)⟩, ⟨147, true, (2317/15625)⟩, ⟨567, true, (172433/1000000)⟩, ⟨456, true, (221923/1000000)⟩, ⟨56, true, (144231/1000000)⟩, ⟨246, true, (35951/250000)⟩, ⟨78, true, (653/6250)⟩, ⟨68, true, (17207/100000)⟩, ⟨36, true, (88749/500000)⟩, ⟨126, true, (65391/500000)⟩, ⟨457, true, (21149/200000)⟩, ⟨234, true, (340859/1000000)⟩, ⟨17, true, (379211/1000000)⟩, ⟨237, true, (154859/1000000)⟩, ⟨267, true, (71331/500000)⟩, ⟨236, true, (99337/500000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 17, 24, 25, 30, 37, 38, 47, 48, 49, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 67, 69, 70, 71, 72, 73, 74, 77] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 56, [19, 13, 31], ⟨123, true, (52807/125000)⟩⟩, ⟨.polynomial 46, [37, 5, 28], ⟨248, true, (301391/1000000)⟩⟩, ⟨.polynomial 23, [37, 20, 8], ⟨257, true, (81619/200000)⟩⟩, ⟨.polynomial 47, [37, 35, 17], ⟨345, true, (58349/200000)⟩⟩, ⟨.polynomial 25, [6, 28], ⟨15, true, (150903/1000000)⟩⟩, ⟨.polynomial 57, [1], ⟨135, false, (141651/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [30, 13, 14, 45, 48, 21, 6], ⟨236, true, (99347/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [30, 41, 43, 24, 47, 19, 46], ⟨67, true, (52453/500000)⟩⟩]
def state59 : List Endpoint := [⟨67, true, (52453/500000)⟩, ⟨236, true, (99347/500000)⟩, ⟨135, false, (141651/200000)⟩, ⟨15, true, (150903/1000000)⟩, ⟨345, true, (58349/200000)⟩, ⟨257, true, (81619/200000)⟩, ⟨248, true, (301391/1000000)⟩, ⟨123, true, (52807/125000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [30, 15, 43, 17, 49, 10, 3], ⟨16, true, (19377/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,8, false⟩, [31, 16, 44, 18, 30, 29], ⟨468, false, (265741/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [0, 35, 37, 39, 25, 3, 47], ⟨237, true, (30973/200000)⟩⟩]
def state60 : List Endpoint := [⟨237, true, (30973/200000)⟩, ⟨468, false, (265741/500000)⟩, ⟨16, true, (19377/125000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-85101/200000),[])]
def factor1 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-340859/1000000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[1]), ((-98557/200000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-301391/1000000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [((141651/200000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor6 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((141651/200000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-99347/500000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-19377/125000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-17207/100000),[])]
def factor12 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-30973/200000),[])]
def factor13 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-379211/1000000),[])]
def factor14 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-2317/15625),[])]
def factor15 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-653/6250),[])]
def factor16 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-81619/200000),[])]
def factor21 : Polynomial := [(1,[5]),(-1,[3])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation26
def factor26 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
def factor27 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-36869/125000),[])]
def factor30 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-52807/125000),[])]
def factor33 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-279/1000),[])]
def factor34 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor35 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor40 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-93/1000),[])]
def factor42 : Polynomial := [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8]), ((-52453/500000),[])]
def factor43 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
namespace CoordinateRelation44
def rel : Relation := Relation.quad (0,8,4,6) [7] false
end CoordinateRelation44
def factor44 : Polynomial := [(1,[7]), (-1,[3, 6]), (1,[0, 6]), (-1,[11]), (1,[3, 10]), (-1,[0, 10]), ((-449/1000),[])]
namespace CoordinateRelation45
def rel : Relation := Relation.quad (3,8,4,5) [7] false
end CoordinateRelation45
def factor45 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
namespace CoordinateRelation46
def rel : Relation := Relation.quad (3,8,4,6) [7] false
end CoordinateRelation46
def factor46 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (-1,[11]), (1,[2, 11]), (1,[3, 10]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state60, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (85101/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((85101/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (340859/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((340859/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (98557/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((98557/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (301391/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((301391/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (58349/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((58349/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (141651/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((141651/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (99347/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((99347/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (19377/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((19377/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨68, true, (17207/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((17207/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (30973/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((30973/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (379211/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((379211/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (2317/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((2317/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (653/6250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((653/6250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (81619/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((81619/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation26.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation26.rel.index facts true).getD [] = (CoordinateRelation26.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.rel.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (36869/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((36869/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (52807/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((52807/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨378, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (52453/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)
    change (((52453/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,8,4,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation44.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation44.rel.index facts true).getD [] = (CoordinateRelation44.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation44.rel.terms) hs (by decide +kernel) hr
    unfold factor44
    norm_num [CoordinateRelation44.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation45.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation45.rel.index facts true).getD [] = (CoordinateRelation45.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation45.rel.terms) hs (by decide +kernel) hr
    unfold factor45
    norm_num [CoordinateRelation45.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,4,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation46.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation46.rel.index facts true).getD [] = (CoordinateRelation46.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation46.rel.terms) hs (by decide +kernel) hr
    unfold factor46
    norm_num [CoordinateRelation46.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((128181/1000000),(3883/20000)), ((135873/1000000),(22571/125000)), ((745817/1000000),(402769/500000)), ((598219/1000000),(624503/1000000)), ((137149/250000),(624503/1000000)), ((93107/125000),(406321/500000)), ((367683/1000000),(49287/125000)), ((362591/1000000),(406467/1000000)), ((744217/1000000),(13033/15625)), ((315843/1000000),(44309/100000)), ((973387/1000000),1), ((128181/1000000),(38713/200000)), ((135873/1000000),(260003/1000000)), ((203941/250000),1)]

def box0 : Box := [((31/251),(48879/125000)), ((31/251),(38371/100000)), ((61629/100000),(220/251)), ((93473/200000),(220/251)), ((23343/55000),(220/251)), ((76121/125000),(220/251)), ((31/251),(110777/200000)), ((43301/200000),(161721/250000)), ((370523/1000000),(220/251)), ((147967/1000000),(184509/250000)), ((702049/1000000),1), ((31/251),(558181/1000000)), ((31/251),(31657/55000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(48879/125000)⟩, ⟨0,2,true,(17659/31250)⟩, ⟨0,5,true,(76121/125000)⟩, ⟨1,1,false,(97521/200000)⟩, ⟨1,3,true,(18107/40000)⟩, ⟨2,1,false,(38371/100000)⟩, ⟨2,2,true,(61629/100000)⟩, ⟨3,3,true,(93473/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsR.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(48879/125000)), ((31/251),(38371/100000)), ((61629/100000),(220/251)), ((93473/200000),(220/251)), ((23343/55000),(191827/250000)), ((76121/125000),(427773/500000)), ((31/251),(110777/200000)), ((131937/500000),(161721/250000)), ((370523/1000000),(220/251)), ((147967/1000000),(184509/250000)), ((388231/500000),1), ((31/251),(106527/200000)), ((31/251),(132369/250000)), ((793111/1000000),1)]
def cutGroup1 : List Cut := [⟨3,11,false,(106527/200000)⟩, ⟨4,10,true,(388231/500000)⟩, ⟨5,4,false,(101633/125000)⟩, ⟨6,4,false,(191827/250000)⟩, ⟨7,5,false,(427773/500000)⟩, ⟨7,12,false,(132369/250000)⟩, ⟨7,13,true,(793111/1000000)⟩, ⟨8,7,true,(131937/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(48879/125000)), ((31/251),(38371/100000)), ((61629/100000),(220/251)), ((93473/200000),(220/251)), ((23343/55000),(191827/250000)), ((76121/125000),(427773/500000)), ((105879/500000),(497457/1000000)), ((11823/40000),(108549/200000)), ((518019/1000000),(220/251)), ((223599/1000000),(725619/1000000)), ((388231/500000),1), ((31/251),(106527/200000)), ((31/251),(132369/250000)), ((793111/1000000),1)]
def cutGroup2 : List Cut := [⟨9,6,true,(105879/500000)⟩, ⟨10,6,false,(497457/1000000)⟩, ⟨10,7,false,(108549/200000)⟩, ⟨11,7,true,(11823/40000)⟩, ⟨12,9,true,(205667/1000000)⟩, ⟨13,8,true,(518019/1000000)⟩, ⟨14,9,false,(725619/1000000)⟩, ⟨15,9,true,(223599/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(48879/125000)), ((31/251),(38371/100000)), ((61629/100000),(436479/500000)), ((93473/200000),(427773/500000)), ((23343/55000),(191827/250000)), ((76121/125000),(427773/500000)), ((38181/125000),(497457/1000000)), ((11823/40000),(108549/200000)), ((149721/250000),(220/251)), ((223599/1000000),(161721/250000)), ((388231/500000),1), ((31/251),(106527/200000)), ((63521/500000),(132369/250000)), ((793111/1000000),1)]
def cutGroup3 : List Cut := [⟨16,9,false,(706217/1000000)⟩, ⟨17,9,false,(161721/250000)⟩, ⟨18,6,true,(38181/125000)⟩, ⟨19,8,true,(585171/1000000)⟩, ⟨20,8,true,(149721/250000)⟩, ⟨21,3,false,(427773/500000)⟩, ⟨22,2,false,(436479/500000)⟩, ⟨23,12,true,(63521/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((62339/500000),(184059/500000)), ((25449/200000),(38371/100000)), ((61629/100000),(436479/500000)), ((532317/1000000),(191827/250000)), ((93473/200000),(191827/250000)), ((306053/500000),(427773/500000)), ((38181/125000),(497457/1000000)), ((11823/40000),(108549/200000)), ((149721/250000),(220/251)), ((223599/1000000),(161721/250000)), ((388231/500000),1), ((31/251),(106527/200000)), ((63521/500000),(132369/250000)), ((793111/1000000),1)]
def cutGroup4 : List Cut := [⟨24,1,true,(63521/500000)⟩, ⟨25,3,false,(191827/250000)⟩, ⟨25,4,true,(93473/200000)⟩, ⟨26,3,true,(532317/1000000)⟩, ⟨27,0,true,(62339/500000)⟩, ⟨28,1,true,(25449/200000)⟩, ⟨0,0,false,(184059/500000)⟩, ⟨0,5,true,(306053/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((62339/500000),(184059/500000)), ((25449/200000),(379173/1000000)), ((62103/100000),(436479/500000)), ((532317/1000000),(191827/250000)), ((93473/200000),(191827/250000)), ((306053/500000),(427773/500000)), ((38181/125000),(497457/1000000)), ((11823/40000),(108549/200000)), ((149721/250000),(220/251)), ((223599/1000000),(161721/250000)), ((388231/500000),1), ((15589/125000),(52747/125000)), ((25449/200000),(132369/250000)), ((793111/1000000),1)]
def cutGroup5 : List Cut := [⟨29,11,false,(118089/250000)⟩, ⟨30,12,true,(25449/200000)⟩, ⟨31,11,true,(15589/125000)⟩, ⟨2,1,false,(380173/1000000)⟩, ⟨2,2,true,(62003/100000)⟩, ⟨32,1,false,(379173/1000000)⟩, ⟨32,2,true,(62103/100000)⟩, ⟨3,11,false,(52747/125000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((62339/500000),(184059/500000)), ((25449/200000),(379173/1000000)), ((126751/200000),(34211/40000)), ((532317/1000000),(191827/250000)), ((93473/200000),(76353/100000)), ((306053/500000),(10673/12500)), ((38181/125000),(497457/1000000)), ((11823/40000),(108549/200000)), ((149721/250000),(220/251)), ((223599/1000000),(161721/250000)), ((803827/1000000),1), ((15589/125000),(365611/1000000)), ((25449/200000),(261887/500000)), ((99819/125000),1)]
def cutGroup6 : List Cut := [⟨4,2,false,(34211/40000)⟩, ⟨4,10,true,(803827/1000000)⟩, ⟨6,4,false,(76353/100000)⟩, ⟨7,5,false,(10673/12500)⟩, ⟨7,12,false,(261887/500000)⟩, ⟨7,13,true,(99819/125000)⟩, ⟨33,11,false,(365611/1000000)⟩, ⟨10,2,true,(126751/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((62339/500000),(184059/500000)), ((25449/200000),(379173/1000000)), ((126751/200000),(34211/40000)), ((532317/1000000),(191827/250000)), ((93473/200000),(76353/100000)), ((628921/1000000),(10673/12500)), ((38181/125000),(112571/250000)), ((148379/500000),(55021/125000)), ((149721/250000),(34211/40000)), ((8711/31250),(565243/1000000)), ((803827/1000000),1), ((15589/125000),(365611/1000000)), ((25449/200000),(261887/500000)), ((99819/125000),1)]
def cutGroup7 : List Cut := [⟨10,5,true,(628921/1000000)⟩, ⟨10,6,false,(112571/250000)⟩, ⟨10,7,false,(55021/125000)⟩, ⟨11,7,true,(148379/500000)⟩, ⟨34,8,false,(34211/40000)⟩, ⟨15,9,true,(114589/500000)⟩, ⟨35,9,true,(8711/31250)⟩, ⟨16,9,false,(565243/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((127741/1000000),(16609/62500)), ((25449/200000),(300021/1000000)), ((126751/200000),(34211/40000)), ((532317/1000000),(191827/250000)), ((93473/200000),(76353/100000)), ((628921/1000000),(10673/12500)), ((33663/100000),(112571/250000)), ((34219/100000),(55021/125000)), ((19937/31250),(34211/40000)), ((8711/31250),(53351/100000)), ((803827/1000000),1), ((127741/1000000),(365611/1000000)), ((25449/200000),(261887/500000)), ((99819/125000),1)]
def cutGroup8 : List Cut := [⟨36,0,false,(16609/62500)⟩, ⟨36,7,true,(34219/100000)⟩, ⟨17,9,false,(53351/100000)⟩, ⟨18,1,false,(300021/1000000)⟩, ⟨18,6,true,(33663/100000)⟩, ⟨19,8,true,(19937/31250)⟩, ⟨37,0,true,(127741/1000000)⟩, ⟨38,11,true,(127741/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((128009/1000000),(16609/62500)), ((128081/1000000),(300021/1000000)), ((126751/200000),(85459/100000)), ((536259/1000000),(76353/100000)), ((532317/1000000),(76353/100000)), ((628921/1000000),(10673/12500)), ((33663/100000),(112571/250000)), ((34219/100000),(55021/125000)), ((19937/31250),(34211/40000)), ((8711/31250),(53351/100000)), ((803827/1000000),1), ((127741/1000000),(365611/1000000)), ((128081/1000000),(51291/100000)), ((99819/125000),1)]
def cutGroup9 : List Cut := [⟨22,2,false,(85459/100000)⟩, ⟨39,12,false,(51291/100000)⟩, ⟨23,12,true,(128081/1000000)⟩, ⟨24,1,true,(128081/1000000)⟩, ⟨25,3,false,(76353/100000)⟩, ⟨25,4,true,(532317/1000000)⟩, ⟨26,3,true,(536259/1000000)⟩, ⟨27,0,true,(128009/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((128009/1000000),(16609/62500)), ((2002/15625),(300021/1000000)), ((126751/200000),(426831/500000)), ((536259/1000000),(76353/100000)), ((532317/1000000),(188053/250000)), ((628921/1000000),(425491/500000)), ((33663/100000),(112571/250000)), ((34219/100000),(55021/125000)), ((19937/31250),(34211/40000)), ((8711/31250),(53351/100000)), ((204241/250000),1), ((128017/1000000),(365611/1000000)), ((2002/15625),(62699/125000)), ((99819/125000),1)]
def cutGroup10 : List Cut := [⟨28,1,true,(2002/15625)⟩, ⟨30,12,true,(2002/15625)⟩, ⟨31,11,true,(128017/1000000)⟩, ⟨4,2,false,(426831/500000)⟩, ⟨4,10,true,(204241/250000)⟩, ⟨6,4,false,(188053/250000)⟩, ⟨7,5,false,(425491/500000)⟩, ⟨7,12,false,(62699/125000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((128009/1000000),(16609/62500)), ((2002/15625),(300021/1000000)), ((745817/1000000),(426831/500000)), ((137149/250000),(76353/100000)), ((532317/1000000),(188053/250000)), ((93107/125000),(425491/500000)), ((33663/100000),(401109/1000000)), ((34219/100000),(406467/1000000)), ((19937/31250),(34211/40000)), ((8711/31250),(53351/100000)), ((850817/1000000),1), ((128017/1000000),(342951/1000000)), ((2002/15625),(62699/125000)), ((203941/250000),1)]
def cutGroup11 : List Cut := [⟨7,13,true,(203941/250000)⟩, ⟨33,3,true,(137149/250000)⟩, ⟨33,11,false,(342951/1000000)⟩, ⟨10,2,true,(745817/1000000)⟩, ⟨10,5,true,(93107/125000)⟩, ⟨10,6,false,(401109/1000000)⟩, ⟨10,7,false,(406467/1000000)⟩, ⟨40,10,true,(850817/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((128009/1000000),(3883/20000)), ((2002/15625),(300021/1000000)), ((745817/1000000),(426831/500000)), ((137149/250000),(135787/200000)), ((532317/1000000),(188053/250000)), ((93107/125000),(425491/500000)), ((33663/100000),(401109/1000000)), ((362591/1000000),(406467/1000000)), ((134141/200000),(13033/15625)), ((315843/1000000),(101269/200000)), ((850817/1000000),1), ((128017/1000000),(342951/1000000)), ((2002/15625),(62699/125000)), ((203941/250000),1)]
def cutGroup12 : List Cut := [⟨34,8,false,(426831/500000)⟩, ⟨41,8,false,(13033/15625)⟩, ⟨42,9,false,(101269/200000)⟩, ⟨35,9,true,(315843/1000000)⟩, ⟨36,0,false,(3883/20000)⟩, ⟨36,3,false,(135787/200000)⟩, ⟨36,7,true,(362591/1000000)⟩, ⟨17,8,true,(134141/200000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((128181/1000000),(3883/20000)), ((2002/15625),(22571/125000)), ((745817/1000000),(831141/1000000)), ((137149/250000),(135787/200000)), ((532317/1000000),(624503/1000000)), ((93107/125000),(425491/500000)), ((367683/1000000),(401109/1000000)), ((362591/1000000),(406467/1000000)), ((744217/1000000),(13033/15625)), ((315843/1000000),(44309/100000)), ((850817/1000000),1), ((128181/1000000),(342951/1000000)), ((2002/15625),(62699/125000)), ((203941/250000),1)]
def cutGroup13 : List Cut := [⟨17,9,false,(44309/100000)⟩, ⟨18,1,false,(22571/125000)⟩, ⟨18,4,false,(624503/1000000)⟩, ⟨18,6,true,(367683/1000000)⟩, ⟨19,8,true,(744217/1000000)⟩, ⟨37,0,true,(128181/1000000)⟩, ⟨38,11,true,(128181/1000000)⟩, ⟨22,2,false,(831141/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def box14 : Box := [((128181/1000000),(3883/20000)), ((135873/1000000),(22571/125000)), ((745817/1000000),(831141/1000000)), ((137149/250000),(624503/1000000)), ((137149/250000),(624503/1000000)), ((93107/125000),(406321/500000)), ((367683/1000000),(401109/1000000)), ((362591/1000000),(406467/1000000)), ((744217/1000000),(13033/15625)), ((315843/1000000),(44309/100000)), ((850817/1000000),1), ((128181/1000000),(313057/1000000)), ((135873/1000000),(260003/1000000)), ((203941/250000),1)]
def cutGroup14 : List Cut := [⟨22,11,false,(313057/1000000)⟩, ⟨43,12,false,(5231/12500)⟩, ⟨39,5,false,(406321/500000)⟩, ⟨39,12,false,(260003/1000000)⟩, ⟨23,12,true,(135873/1000000)⟩, ⟨24,1,true,(135873/1000000)⟩, ⟨25,3,false,(624503/1000000)⟩, ⟨25,4,true,(137149/250000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some box14 := by
  decide +kernel

def box15 : Box := [((128181/1000000),(3883/20000)), ((135873/1000000),(22571/125000)), ((745817/1000000),(402769/500000)), ((598219/1000000),(624503/1000000)), ((137149/250000),(624503/1000000)), ((93107/125000),(406321/500000)), ((367683/1000000),(49287/125000)), ((362591/1000000),(406467/1000000)), ((744217/1000000),(13033/15625)), ((315843/1000000),(44309/100000)), ((973387/1000000),1), ((128181/1000000),(2713/10000)), ((135873/1000000),(260003/1000000)), ((203941/250000),1)]
def cutGroup15 : List Cut := [⟨44,11,false,(2713/10000)⟩, ⟨26,10,true,(889503/1000000)⟩, ⟨45,2,false,(50521/62500)⟩, ⟨45,10,true,(912723/1000000)⟩, ⟨46,2,false,(402769/500000)⟩, ⟨46,3,true,(598219/1000000)⟩, ⟨46,6,false,(49287/125000)⟩, ⟨46,10,true,(973387/1000000)⟩]
theorem cutCheck15 : refineBox coordinateFactors box14 cutGroup15 = some box15 := by
  decide +kernel

def cutGroup16 : List Cut := [⟨46,11,false,(38713/200000)⟩]
theorem cutCheck16 : refineBox coordinateFactors box15 cutGroup16 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state60, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck14
  have hbox := refineBox_sound hbox hf cutCheck15
  have hbox := refineBox_sound hbox hf cutCheck16
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  exact coordinate_bounds p hbox hs hstate60


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,4,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) false, Bracket.fact (3,5,7) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) false :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-235250438731/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,7) false) := by
    apply Bracket.fact_intro (0,4,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 true
            [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8])] ((-17450635123/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-44426349263/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,5,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-173353843411/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-198945279709/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-9496170893/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 true
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((-7338916817/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-12802878883/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,6) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-14902139949/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,7) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-246098773709/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,6,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-24070794943/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,6,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-123903087057/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,7,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-212303854343/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (2,7,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-271357171793/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,5,6) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-9709017299/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (3,6,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((-22196482201/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (3,7,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-17103986339/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb17 := (Bracket.fact (4,6,9) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-150883099573/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb18 := (Bracket.fact (4,7,9) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-376560397103/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (5,6,8) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((6173958897/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb20 := (Bracket.fact (5,7,8) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-86230967743/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb21 := (Bracket.fact (1,6,8) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((36071372291/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb22 := (Bracket.fact (1,7,8) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-165104706049/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb23 := (Bracket.fact (6,8,9) true) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  exact ht23

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hCFQ
  have hm := p.domain.triangle_checked (t := (3,1,6)) (sg := true)
    (ps := []) hs (by decide +kernel)
  have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 6 true
      [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5])] ((995914593/15625000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ,sgArea,Bracket.eval,
    vertices,sixConfig,nConfig,sarea] at hm hcap
  nlinarith only [hm,hcap]


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hCFQ
  exact Stage1.excluded p hc hbox hAFP hAEP hBEQ hBFP hCFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpmmm
