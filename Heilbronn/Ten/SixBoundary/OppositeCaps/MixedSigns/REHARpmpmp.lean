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

/-! The scalar contradiction of the HA/RE route Rpmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmpmp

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (5,7,2) false, Bracket.fact (5,7,0) false, Bracket.fact (6,4,2) false, Bracket.fact (6,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, base_holds p hc⟩⟩⟩⟩⟩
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
  let tb11 := (Bracket.fact (6,4,2) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: (Bracket.fact (2,6,8) false) :: tb3
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 2, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 3, .hull 4, false, false⟩]) ht3 (by rfl)
  let tb19 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,2) false) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,7,2) false) :: (Bracket.fact (5,7,0) false) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 5, .central true, .hull 4, false, false⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨1, .central false, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨148, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨249, true, (690175889/3150050000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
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
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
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
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((31657/55000))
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
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (690175889/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-690175889/3150050000))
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
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (5180129643639/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-5180129643639/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(-1,[35, 16]), (-1,[13, 56]), (1,[36, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [[(-1,[23, 249]), (1,[24, 239]), (-1,[29, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(1,[234, 147]), (-1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,2,3,6⟩
def clause : Clause := [[(1,[12, 136]), (-1,[13, 126]), (-1,[16, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,4,6⟩
def clause : Clause := [[(1,[12, 146]), (-1,[14, 126]), (-1,[16, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,5,6⟩
def clause : Clause := [[(1,[12, 156]), (-1,[15, 126]), (-1,[16, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 1 0 5 6 9
def clause : Clause := [[(-1,[56, 129]), (1,[569, 12]), (-1,[69, 125]), (-1,[59, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (1,[235, 47]), (-1,[35, 247]), (-1,[25, 347])]]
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
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.supportPent (9,5,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C19

namespace C20
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C20

namespace C21
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C21

namespace C22
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def terms : SignedPoly := earSupportTerms (2,3,4,9,1) true (67081/40000)
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨1,2,4,6,9⟩
def clause : Clause := [[(-1,[124, 169]), (-1,[126, 149]), (1,[129, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 2 1 0 3 6 9
def clause : Clause := [[(-1,[36, 129]), (1,[369, 12]), (-1,[69, 123]), (-1,[39, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(-1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 7 0 2 3 1
def clause : Clause := [[(-1,[23, 147]), (1,[123, 47]), (-1,[13, 247]), (-1,[12, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [[(1,[23]), (1,[13]), (-1,[12]), (-1,[123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (1,[269]), (-1,[129]), (1,[169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 0 9 2 5 1 6
def clause : Clause := [[(-1,[125, 69]), (1,[156, 29]), (-1,[126, 59]), (-1,[256, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(1,[235, 147]), (-1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨1,2,3,6,9⟩
def clause : Clause := [[(-1,[123, 169]), (-1,[126, 139]), (1,[129, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,3,2,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C19.terms (by simpa [C19.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C20.terms (by simpa [C20.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C21.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C21.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C22.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C22.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C23.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C23.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C24.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C24.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 2 3 4 9 1 true (66/125) (463/1000) (38/125) (67081/40000) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,9) true (463/1000) (81401818937/379637500000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,4,9) true (81401818937/379637500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-81401818937/379637500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 45, 34], ⟨269, false, (194791/500000)⟩⟩, ⟨.polynomial 1, [7, 39, 37], ⟨156, false, (47399/100000)⟩⟩, ⟨.polynomial 2, [49, 41, 48, 45, 11], ⟨25, true, (59597/250000)⟩⟩, ⟨.polynomial 3, [46, 39, 45, 41, 9], ⟨36, true, (13209/125000)⟩⟩, ⟨.polynomial 4, [51, 34, 50, 36, 16], ⟨123, true, (88019/500000)⟩⟩, ⟨.polynomial 5, [52, 32, 49, 37, 17], ⟨239, true, (142343/1000000)⟩⟩, ⟨.polynomial 6, [36, 28, 35, 29, 10], ⟨147, true, (127737/1000000)⟩⟩, ⟨.polynomial 7, [49, 32, 43, 2, 18], ⟨136, true, (97641/1000000)⟩⟩]
def state0 : List Endpoint := [⟨136, true, (97641/1000000)⟩, ⟨147, true, (127737/1000000)⟩, ⟨239, true, (142343/1000000)⟩, ⟨123, true, (88019/500000)⟩, ⟨36, true, (13209/125000)⟩, ⟨25, true, (59597/250000)⟩, ⟨156, false, (47399/100000)⟩, ⟨269, false, (194791/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [49, 33, 44, 38, 19], ⟨146, true, (40131/250000)⟩⟩, ⟨.polynomial 9, [48, 34, 45, 35, 20], ⟨156, true, (12057/100000)⟩⟩, ⟨.polynomial 10, [30, 24, 2, 25, 8], ⟨139, true, (52491/500000)⟩⟩, ⟨.polynomial 11, [3, 48, 25, 54, 0, 49, 17], ⟨369, true, (122427/1000000)⟩⟩, ⟨.polynomial 12, [50, 36, 46, 38, 49, 37, 23], ⟨569, true, (5621/40000)⟩⟩, ⟨.polynomial 13, [60, 31, 56, 42, 10, 35, 16], ⟨47, true, (99091/1000000)⟩⟩, ⟨.polynomial 14, [10, 48, 2], ⟨39, true, (321099/1000000)⟩⟩, ⟨.polynomial 15, [55, 51, 6], ⟨14, true, (86631/250000)⟩⟩]
def state1 : List Endpoint := [⟨14, true, (86631/250000)⟩, ⟨39, true, (321099/1000000)⟩, ⟨47, true, (99091/1000000)⟩, ⟨569, true, (5621/40000)⟩, ⟨369, true, (122427/1000000)⟩, ⟨139, true, (52491/500000)⟩, ⟨156, true, (12057/100000)⟩, ⟨146, true, (40131/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [54, 52, 6], ⟨15, true, (30657/100000)⟩⟩, ⟨.polynomial 17, [55, 51, 4], ⟨59, true, (13061/40000)⟩⟩, ⟨.polynomial 18, [0, 28], ⟨259, true, (17851/125000)⟩⟩, ⟨.polynomial 19, [51], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 20, [3], ⟨13, true, (30657/100000)⟩⟩, ⟨.polynomial 21, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 22, [], ⟨459, false, (249/1000)⟩⟩, ⟨.polynomial 23, [], ⟨159, false, (249/1000)⟩⟩]
def state2 : List Endpoint := [⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨13, true, (30657/100000)⟩, ⟨123, true, (279/1000)⟩, ⟨259, true, (17851/125000)⟩, ⟨59, true, (13061/40000)⟩, ⟨15, true, (30657/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [], ⟨19, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,1, false⟩, [36, 50, 61, 70, 4, 5], ⟨136, true, (125651/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [37, 51, 62, 71, 11, 20, 15], ⟨369, true, (159373/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,1, false⟩, [38, 52, 63, 72, 11, 57], ⟨146, true, (175013/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, true⟩, [39, 53, 64, 73, 14, 57, 21], ⟨467, true, (318/3125)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,1, false⟩, [40, 54, 65, 74, 12, 55], ⟨156, true, (63243/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [41, 55, 66, 75, 12, 11, 45], ⟨569, true, (153797/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [39, 3, 67, 71, 78, 63, 11], ⟨236, true, (2171/15625)⟩⟩]
def state3 : List Endpoint := [⟨236, true, (2171/15625)⟩, ⟨569, true, (153797/1000000)⟩, ⟨156, true, (63243/500000)⟩, ⟨467, true, (318/3125)⟩, ⟨146, true, (175013/1000000)⟩, ⟨369, true, (159373/1000000)⟩, ⟨136, true, (125651/1000000)⟩, ⟨19, false, (249/1000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 4,8, false⟩, [40, 4, 68, 72, 39, 32], ⟨468, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 1,9, false⟩, [39, 3, 69, 71, 8, 9], ⟨169, false, (106957/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [39, 3, 68, 72, 77, 19], ⟨36, true, (27901/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,1, true⟩, [40, 4, 69, 73, 43, 54, 52], ⟨146, false, (510271/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 5,1, true⟩, [41, 5, 70, 74, 42, 51], ⟨156, false, (92177/200000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [4, 50, 53, 8, 69, 5, 68], ⟨237, true, (125683/1000000)⟩⟩, ⟨.polynomial 25, [18, 39], ⟨239, true, (91621/500000)⟩⟩, ⟨.polynomial 26, [4, 75, 13], ⟨13, true, (66051/200000)⟩⟩]
def state4 : List Endpoint := [⟨13, true, (66051/200000)⟩, ⟨239, true, (91621/500000)⟩, ⟨237, true, (125683/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨146, false, (510271/1000000)⟩, ⟨36, true, (27901/250000)⟩, ⟨169, false, (106957/500000)⟩, ⟨468, false, (659989/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨13, true, (66051/200000)⟩, ⟨239, true, (91621/500000)⟩, ⟨237, true, (125683/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨146, false, (510271/1000000)⟩, ⟨36, true, (27901/250000)⟩, ⟨169, false, (106957/500000)⟩, ⟨468, false, (659989/1000000)⟩, ⟨236, true, (2171/15625)⟩, ⟨569, true, (153797/1000000)⟩, ⟨156, true, (63243/500000)⟩, ⟨146, true, (175013/1000000)⟩, ⟨369, true, (159373/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨147, true, (127737/1000000)⟩, ⟨269, false, (194791/500000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 17, 18, 20, 33, 39, 42, 43, 45, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 65, 68, 69, 70, 71, 73, 74, 75, 76, 78, 80, 83, 85, 86, 87] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 27, [5, 41, 12], ⟨39, true, (363977/1000000)⟩⟩, ⟨.polynomial 28, [46, 44, 12], ⟨14, true, (361013/1000000)⟩⟩, ⟨.polynomial 1, [46, 45, 12], ⟨15, true, (156243/500000)⟩⟩, ⟨.polynomial 29, [47, 44, 12], ⟨59, true, (339797/1000000)⟩⟩, ⟨.polynomial 30, [6, 41, 37], ⟨234, true, (311683/1000000)⟩⟩, ⟨.polynomial 31, [51, 46, 4, 49, 25], ⟨36, true, (58823/500000)⟩⟩, ⟨.polynomial 32, [54, 37, 3, 21, 28], ⟨125, true, (317009/1000000)⟩⟩, ⟨.polynomial 7, [7, 42, 50, 22, 31], ⟨136, true, (130733/1000000)⟩⟩]
def state5 : List Endpoint := [⟨136, true, (130733/1000000)⟩, ⟨125, true, (317009/1000000)⟩, ⟨36, true, (58823/500000)⟩, ⟨234, true, (311683/1000000)⟩, ⟨59, true, (339797/1000000)⟩, ⟨15, true, (156243/500000)⟩, ⟨14, true, (361013/1000000)⟩, ⟨39, true, (363977/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 8, [6, 43, 51, 46, 32], ⟨146, true, (89061/500000)⟩⟩, ⟨.polynomial 9, [6, 44, 52, 2, 33], ⟨156, true, (33769/250000)⟩⟩, ⟨.polynomial 33, [48, 36, 45, 39, 14], ⟨129, true, (25611/250000)⟩⟩, ⟨.polynomial 10, [42, 37, 3, 38, 14], ⟨139, true, (28661/250000)⟩⟩, ⟨.polynomial 34, [6, 1, 53, 27, 11, 47, 36], ⟨369, true, (165777/1000000)⟩⟩, ⟨.polynomial 12, [57, 2, 54, 6, 9, 48, 37], ⟨569, true, (162919/1000000)⟩⟩, ⟨.polynomial 35, [60, 49, 45, 61, 11, 22, 36], ⟨256, true, (193781/1000000)⟩⟩, ⟨.polynomial 36, [64, 31, 15, 52, 63, 48, 33], ⟨47, true, (2077/20000)⟩⟩]
def state6 : List Endpoint := [⟨47, true, (2077/20000)⟩, ⟨256, true, (193781/1000000)⟩, ⟨569, true, (162919/1000000)⟩, ⟨369, true, (165777/1000000)⟩, ⟨139, true, (28661/250000)⟩, ⟨129, true, (25611/250000)⟩, ⟨156, true, (33769/250000)⟩, ⟨146, true, (89061/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 37, [30, 64, 38], ⟨123, false, (62999/100000)⟩⟩, ⟨.polynomial 38, [11, 60, 9], ⟨13, true, (341379/1000000)⟩⟩, ⟨.polynomial 14, [12, 59, 5], ⟨39, true, (376423/1000000)⟩⟩, ⟨.polynomial 15, [64, 62, 10], ⟨14, true, (182061/500000)⟩⟩, ⟨.polynomial 16, [64, 63, 10], ⟨15, true, (80269/250000)⟩⟩, ⟨.polynomial 17, [65, 62, 7], ⟨59, true, (348919/1000000)⟩⟩, ⟨.polynomial 39, [57, 39, 28], ⟨129, false, (15953/31250)⟩⟩, ⟨.polynomial 19, [18], ⟨123, true, (311683/1000000)⟩⟩]
def state7 : List Endpoint := [⟨123, true, (311683/1000000)⟩, ⟨129, false, (15953/31250)⟩, ⟨59, true, (348919/1000000)⟩, ⟨15, true, (80269/250000)⟩, ⟨14, true, (182061/500000)⟩, ⟨39, true, (376423/1000000)⟩, ⟨13, true, (341379/1000000)⟩, ⟨123, false, (62999/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 19, [7], ⟨234, false, (62999/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,1, false⟩, [49, 60, 68, 72, 7, 1], ⟨136, true, (140133/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [50, 61, 69, 73, 7, 27, 14], ⟨369, true, (2899/15625)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,1, false⟩, [51, 62, 70, 74, 7, 65], ⟨146, true, (178789/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, true⟩, [52, 63, 71, 75, 12, 65, 44], ⟨467, true, (51391/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,1, false⟩, [53, 64, 72, 76, 8, 22], ⟨156, true, (136919/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [51, 2, 73, 75, 79, 25, 6], ⟨236, true, (73509/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [51, 17, 72, 75, 77, 12], ⟨36, true, (597/5000)⟩⟩]
def state8 : List Endpoint := [⟨36, true, (597/5000)⟩, ⟨236, true, (73509/500000)⟩, ⟨156, true, (136919/1000000)⟩, ⟨467, true, (51391/500000)⟩, ⟨146, true, (178789/1000000)⟩, ⟨369, true, (2899/15625)⟩, ⟨136, true, (140133/1000000)⟩, ⟨234, false, (62999/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨36, true, (597/5000)⟩, ⟨236, true, (73509/500000)⟩, ⟨156, true, (136919/1000000)⟩, ⟨467, true, (51391/500000)⟩, ⟨146, true, (178789/1000000)⟩, ⟨369, true, (2899/15625)⟩, ⟨136, true, (140133/1000000)⟩, ⟨234, false, (62999/100000)⟩, ⟨123, true, (311683/1000000)⟩, ⟨129, false, (15953/31250)⟩, ⟨59, true, (348919/1000000)⟩, ⟨123, false, (62999/100000)⟩, ⟨256, true, (193781/1000000)⟩, ⟨129, true, (25611/250000)⟩, ⟨234, true, (311683/1000000)⟩, ⟨237, true, (125683/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨468, false, (659989/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 17, 21, 27, 34, 35, 39, 45, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 4,1, false⟩, [7, 33, 37, 15, 38, 34], ⟨147, true, (133819/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [18, 26, 29, 4, 15, 2, 40], ⟨237, true, (65713/500000)⟩⟩, ⟨.polynomial 25, [10, 11], ⟨239, true, (54201/250000)⟩⟩, ⟨.polynomial 26, [3, 46, 9], ⟨13, true, (352533/1000000)⟩⟩, ⟨.polynomial 27, [4, 45, 9], ⟨39, true, (24871/62500)⟩⟩, ⟨.polynomial 28, [50, 48, 9], ⟨14, true, (364789/1000000)⟩⟩, ⟨.polynomial 1, [50, 49, 8], ⟨15, true, (322919/1000000)⟩⟩, ⟨.polynomial 30, [5, 44, 40], ⟨234, true, (158713/500000)⟩⟩]
def state9 : List Endpoint := [⟨234, true, (158713/500000)⟩, ⟨15, true, (322919/1000000)⟩, ⟨14, true, (364789/1000000)⟩, ⟨39, true, (24871/62500)⟩, ⟨13, true, (352533/1000000)⟩, ⟨239, true, (54201/250000)⟩, ⟨237, true, (65713/500000)⟩, ⟨147, true, (133819/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 31, [54, 49, 3, 52, 28], ⟨36, true, (122431/1000000)⟩⟩, ⟨.polynomial 32, [57, 40, 2, 17, 31], ⟨125, true, (337411/1000000)⟩⟩, ⟨.polynomial 7, [6, 45, 53, 18, 34], ⟨136, true, (71263/500000)⟩⟩, ⟨.polynomial 8, [5, 46, 54, 49, 35], ⟨146, true, (178933/1000000)⟩⟩, ⟨.polynomial 10, [43, 38, 1, 39, 28], ⟨139, true, (3657/31250)⟩⟩, ⟨.polynomial 40, [3, 54, 48, 23, 25, 55, 36], ⟨156, true, (35551/250000)⟩⟩, ⟨.polynomial 12, [58, 27, 55, 4, 24, 49, 38], ⟨569, true, (84627/500000)⟩⟩, ⟨.polynomial 35, [61, 50, 46, 62, 8, 16, 37], ⟨256, true, (199927/1000000)⟩⟩]
def state10 : List Endpoint := [⟨256, true, (199927/1000000)⟩, ⟨569, true, (84627/500000)⟩, ⟨156, true, (35551/250000)⟩, ⟨139, true, (3657/31250)⟩, ⟨146, true, (178933/1000000)⟩, ⟨136, true, (71263/500000)⟩, ⟨125, true, (337411/1000000)⟩, ⟨36, true, (122431/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 36, [65, 15, 12, 53, 64, 49, 27], ⟨47, true, (56491/500000)⟩⟩, ⟨.polynomial 41, [48, 54, 7, 50, 25, 47, 36], ⟨147, true, (8387/62500)⟩⟩, ⟨.polynomial 38, [9, 61, 7], ⟨13, true, (357957/1000000)⟩⟩, ⟨.polynomial 14, [10, 60, 24], ⟨39, true, (400967/1000000)⟩⟩, ⟨.polynomial 15, [65, 63, 8], ⟨14, true, (364933/1000000)⟩⟩, ⟨.polynomial 16, [65, 64, 7], ⟨15, true, (82051/250000)⟩⟩, ⟨.polynomial 17, [66, 63, 7], ⟨59, true, (177627/500000)⟩⟩, ⟨.polynomial 19, [15], ⟨123, true, (158713/500000)⟩⟩]
def state11 : List Endpoint := [⟨123, true, (158713/500000)⟩, ⟨59, true, (177627/500000)⟩, ⟨15, true, (82051/250000)⟩, ⟨14, true, (364933/1000000)⟩, ⟨39, true, (400967/1000000)⟩, ⟨13, true, (357957/1000000)⟩, ⟨147, true, (8387/62500)⟩, ⟨47, true, (56491/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,1, false⟩, [48, 59, 67, 71, 5, 0], ⟨136, true, (144923/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [49, 60, 68, 72, 5, 22, 12], ⟨369, true, (199363/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,1, false⟩, [50, 61, 69, 73, 5, 64], ⟨146, true, (178963/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, true⟩, [51, 62, 70, 74, 10, 64, 9], ⟨467, true, (53063/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,1, false⟩, [52, 63, 71, 75, 6, 18], ⟨156, true, (142827/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [50, 2, 72, 74, 78, 21, 5], ⟨236, true, (37109/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [50, 15, 71, 74, 76, 10], ⟨36, true, (61429/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [48, 56, 59, 3, 23, 1, 70], ⟨237, true, (26487/200000)⟩⟩]
def state12 : List Endpoint := [⟨237, true, (26487/200000)⟩, ⟨36, true, (61429/500000)⟩, ⟨236, true, (37109/250000)⟩, ⟨156, true, (142827/1000000)⟩, ⟨467, true, (53063/500000)⟩, ⟨146, true, (178963/1000000)⟩, ⟨369, true, (199363/1000000)⟩, ⟨136, true, (144923/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨237, true, (26487/200000)⟩, ⟨36, true, (61429/500000)⟩, ⟨236, true, (37109/250000)⟩, ⟨156, true, (142827/1000000)⟩, ⟨146, true, (178963/1000000)⟩, ⟨369, true, (199363/1000000)⟩, ⟨136, true, (144923/1000000)⟩, ⟨123, true, (158713/500000)⟩, ⟨59, true, (177627/500000)⟩, ⟨147, true, (8387/62500)⟩, ⟨256, true, (199927/1000000)⟩, ⟨234, false, (62999/100000)⟩, ⟨129, false, (15953/31250)⟩, ⟨123, false, (62999/100000)⟩, ⟨129, true, (25611/250000)⟩, ⟨156, false, (92177/200000)⟩, ⟨468, false, (659989/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 5, 6, 7, 8, 9, 14, 16, 39, 41, 43, 45, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 25, [7, 12], ⟨239, true, (220799/1000000)⟩⟩, ⟨.polynomial 26, [2, 42, 7], ⟨13, true, (360781/1000000)⟩⟩, ⟨.polynomial 27, [3, 41, 7], ⟨39, true, (415221/1000000)⟩⟩, ⟨.polynomial 28, [46, 44, 7], ⟨14, true, (364963/1000000)⟩⟩, ⟨.polynomial 1, [46, 45, 7], ⟨15, true, (328827/1000000)⟩⟩, ⟨.polynomial 30, [5, 40, 37], ⟨234, true, (63687/200000)⟩⟩, ⟨.polynomial 31, [50, 45, 3, 48, 25], ⟨36, true, (124867/1000000)⟩⟩, ⟨.polynomial 32, [53, 37, 2, 14, 28], ⟨125, true, (171531/500000)⟩⟩]
def state13 : List Endpoint := [⟨125, true, (171531/500000)⟩, ⟨36, true, (124867/1000000)⟩, ⟨234, true, (63687/200000)⟩, ⟨15, true, (328827/1000000)⟩, ⟨14, true, (364963/1000000)⟩, ⟨39, true, (415221/1000000)⟩, ⟨13, true, (360781/1000000)⟩, ⟨239, true, (220799/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 7, [6, 41, 49, 15, 31], ⟨136, true, (145529/1000000)⟩⟩, ⟨.polynomial 8, [5, 42, 50, 45, 32], ⟨146, true, (17897/100000)⟩⟩, ⟨.polynomial 10, [40, 35, 1, 36, 25], ⟨139, true, (11763/100000)⟩⟩, ⟨.polynomial 40, [3, 50, 44, 19, 21, 51, 33], ⟨156, true, (72567/500000)⟩⟩, ⟨.polynomial 12, [54, 26, 51, 4, 20, 45, 35], ⟨569, true, (85913/500000)⟩⟩, ⟨.polynomial 35, [57, 46, 43, 58, 8, 15, 34], ⟨256, true, (4039/20000)⟩⟩, ⟨.polynomial 36, [61, 23, 12, 49, 60, 46, 27], ⟨47, true, (57127/500000)⟩⟩, ⟨.polynomial 41, [45, 50, 7, 47, 22, 44, 33], ⟨147, true, (339/2500)⟩⟩]
def state14 : List Endpoint := [⟨147, true, (339/2500)⟩, ⟨47, true, (57127/500000)⟩, ⟨256, true, (4039/20000)⟩, ⟨569, true, (85913/500000)⟩, ⟨156, true, (72567/500000)⟩, ⟨139, true, (11763/100000)⟩, ⟨146, true, (17897/100000)⟩, ⟨136, true, (145529/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 38, [9, 57, 7], ⟨13, true, (90849/250000)⟩⟩, ⟨.polynomial 14, [10, 56, 22], ⟨39, true, (41723/100000)⟩⟩, ⟨.polynomial 15, [61, 59, 8], ⟨14, true, (36497/100000)⟩⟩, ⟨.polynomial 16, [61, 60, 7], ⟨15, true, (165567/500000)⟩⟩, ⟨.polynomial 17, [62, 59, 7], ⟨59, true, (178913/500000)⟩⟩, ⟨.polynomial 19, [15], ⟨123, true, (63687/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,1, false⟩, [45, 55, 63, 67, 5, 0], ⟨136, true, (73153/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [46, 56, 64, 68, 5, 22, 12], ⟨369, true, (40811/200000)⟩⟩]
def state15 : List Endpoint := [⟨369, true, (40811/200000)⟩, ⟨136, true, (73153/500000)⟩, ⟨123, true, (63687/200000)⟩, ⟨59, true, (178913/500000)⟩, ⟨15, true, (165567/500000)⟩, ⟨14, true, (36497/100000)⟩, ⟨39, true, (41723/100000)⟩, ⟨13, true, (90849/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,1, false⟩, [47, 57, 65, 69, 5, 60], ⟨146, true, (178971/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, true⟩, [48, 58, 66, 70, 10, 60, 9], ⟨467, true, (106701/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [46, 1, 67, 69, 73, 20, 4], ⟨236, true, (74343/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [46, 14, 66, 69, 71, 9], ⟨36, true, (2503/20000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 3,1, true⟩, [47, 15, 67, 70, 49, 58, 17], ⟨136, false, (197889/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [45, 53, 56, 3, 23, 2, 66], ⟨237, true, (132613/1000000)⟩⟩, ⟨.polynomial 25, [8, 42], ⟨239, true, (221501/1000000)⟩⟩, ⟨.polynomial 26, [3, 72, 8], ⟨13, true, (45557/125000)⟩⟩]
def state16 : List Endpoint := [⟨13, true, (45557/125000)⟩, ⟨239, true, (221501/1000000)⟩, ⟨237, true, (132613/1000000)⟩, ⟨136, false, (197889/500000)⟩, ⟨36, true, (2503/20000)⟩, ⟨236, true, (74343/500000)⟩, ⟨467, true, (106701/1000000)⟩, ⟨146, true, (178971/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 27, [4, 71, 8], ⟨39, true, (84441/200000)⟩⟩, ⟨.polynomial 28, [76, 74, 8], ⟨14, true, (364971/1000000)⟩⟩, ⟨.polynomial 30, [4, 69, 66], ⟨234, true, (318613/1000000)⟩⟩, ⟨.polynomial 31, [79, 74, 2, 77, 54], ⟨36, true, (125851/1000000)⟩⟩, ⟨.polynomial 32, [82, 66, 16, 14, 57], ⟨125, true, (172339/500000)⟩⟩, ⟨.polynomial 7, [5, 70, 78, 15, 60], ⟨136, true, (73267/500000)⟩⟩, ⟨.polynomial 8, [4, 71, 79, 74, 61], ⟨146, true, (44743/250000)⟩⟩, ⟨.polynomial 42, [17, 64, 72, 28, 10], ⟨129, true, (51233/500000)⟩⟩]
def state17 : List Endpoint := [⟨129, true, (51233/500000)⟩, ⟨146, true, (44743/250000)⟩, ⟨136, true, (73267/500000)⟩, ⟨125, true, (172339/500000)⟩, ⟨36, true, (125851/1000000)⟩, ⟨234, true, (318613/1000000)⟩, ⟨14, true, (364971/1000000)⟩, ⟨39, true, (84441/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨129, true, (51233/500000)⟩, ⟨146, true, (44743/250000)⟩, ⟨136, true, (73267/500000)⟩, ⟨125, true, (172339/500000)⟩, ⟨36, true, (125851/1000000)⟩, ⟨234, true, (318613/1000000)⟩, ⟨13, true, (45557/125000)⟩, ⟨239, true, (221501/1000000)⟩, ⟨236, true, (74343/500000)⟩, ⟨369, true, (40811/200000)⟩, ⟨123, true, (63687/200000)⟩, ⟨59, true, (178913/500000)⟩, ⟨15, true, (165567/500000)⟩, ⟨147, true, (339/2500)⟩, ⟨256, true, (4039/20000)⟩, ⟨234, false, (62999/100000)⟩, ⟨129, false, (15953/31250)⟩, ⟨123, false, (62999/100000)⟩, ⟨156, false, (92177/200000)⟩, ⟨468, false, (659989/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 8, 9, 13, 16, 18, 19, 20, 24, 26, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 10, [33, 28, 2, 29, 18], ⟨139, true, (117833/1000000)⟩⟩, ⟨.polynomial 40, [4, 42, 37, 12, 15, 43, 26], ⟨156, true, (146137/1000000)⟩⟩, ⟨.polynomial 12, [46, 2, 43, 5, 13, 38, 28], ⟨569, true, (172729/1000000)⟩⟩, ⟨.polynomial 35, [49, 39, 36, 50, 15, 11, 27], ⟨256, true, (101297/500000)⟩⟩, ⟨.polynomial 36, [53, 17, 10, 42, 52, 39, 21], ⟨47, true, (23001/200000)⟩⟩, ⟨.polynomial 41, [38, 43, 8, 40, 15, 37, 26], ⟨147, true, (33981/250000)⟩⟩, ⟨.polynomial 38, [10, 49, 8], ⟨13, true, (73077/200000)⟩⟩, ⟨.polynomial 14, [11, 48, 16], ⟨39, true, (211453/500000)⟩⟩]
def state18 : List Endpoint := [⟨39, true, (211453/500000)⟩, ⟨13, true, (73077/200000)⟩, ⟨147, true, (33981/250000)⟩, ⟨47, true, (23001/200000)⟩, ⟨256, true, (101297/500000)⟩, ⟨569, true, (172729/1000000)⟩, ⟨156, true, (146137/1000000)⟩, ⟨139, true, (117833/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 15, [53, 51, 9], ⟨14, true, (91243/250000)⟩⟩, ⟨.polynomial 16, [53, 52, 7], ⟨15, true, (332137/1000000)⟩⟩, ⟨.polynomial 17, [54, 51, 7], ⟨59, true, (358729/1000000)⟩⟩, ⟨.polynomial 19, [16], ⟨123, true, (318613/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,1, false⟩, [38, 48, 55, 59, 5, 0], ⟨136, true, (146771/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [39, 49, 56, 60, 5, 20, 12], ⟨369, true, (10277/50000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, true⟩, [40, 50, 57, 61, 9, 52, 8], ⟨467, true, (26733/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [38, 16, 58, 60, 64, 20, 3], ⟨236, true, (148729/1000000)⟩⟩]
def state19 : List Endpoint := [⟨236, true, (148729/1000000)⟩, ⟨467, true, (26733/250000)⟩, ⟨369, true, (10277/50000)⟩, ⟨136, true, (146771/1000000)⟩, ⟨123, true, (318613/1000000)⟩, ⟨59, true, (358729/1000000)⟩, ⟨15, true, (332137/1000000)⟩, ⟨14, true, (91243/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [38, 13, 57, 60, 62, 8], ⟨36, true, (2519/20000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 3,1, true⟩, [39, 14, 58, 61, 41, 50, 16], ⟨136, false, (395749/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [37, 45, 48, 3, 23, 2, 57], ⟨237, true, (33161/250000)⟩⟩, ⟨.polynomial 25, [7, 35], ⟨239, true, (1773/8000)⟩⟩, ⟨.polynomial 26, [3, 63, 7], ⟨13, true, (365721/1000000)⟩⟩, ⟨.polynomial 27, [4, 62, 7], ⟨39, true, (42449/100000)⟩⟩, ⟨.polynomial 30, [3, 60, 57], ⟨234, true, (79661/250000)⟩⟩, ⟨.polynomial 31, [69, 64, 1, 67, 45], ⟨36, true, (126173/1000000)⟩⟩]
def state20 : List Endpoint := [⟨36, true, (126173/1000000)⟩, ⟨234, true, (79661/250000)⟩, ⟨39, true, (42449/100000)⟩, ⟨13, true, (365721/1000000)⟩, ⟨239, true, (1773/8000)⟩, ⟨237, true, (33161/250000)⟩, ⟨136, false, (395749/1000000)⟩, ⟨36, true, (2519/20000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 32, [72, 57, 14, 12, 48], ⟨125, true, (345251/1000000)⟩⟩, ⟨.polynomial 7, [4, 61, 68, 13, 51], ⟨136, true, (146843/1000000)⟩⟩, ⟨.polynomial 42, [14, 54, 62, 25, 8], ⟨129, true, (102563/1000000)⟩⟩, ⟨.polynomial 10, [60, 55, 1, 56, 45], ⟨139, true, (23579/200000)⟩⟩, ⟨.polynomial 40, [3, 69, 64, 17, 24, 70, 53], ⟨156, true, (1831/12500)⟩⟩, ⟨.polynomial 12, [73, 2, 70, 4, 18, 65, 55], ⟨569, true, (173067/1000000)⟩⟩, ⟨.polynomial 35, [76, 66, 63, 77, 20, 14, 54], ⟨256, true, (101421/500000)⟩⟩, ⟨.polynomial 36, [80, 25, 10, 69, 79, 66, 48], ⟨47, true, (115239/1000000)⟩⟩]
def state21 : List Endpoint := [⟨47, true, (115239/1000000)⟩, ⟨256, true, (101421/500000)⟩, ⟨569, true, (173067/1000000)⟩, ⟨156, true, (1831/12500)⟩, ⟨139, true, (23579/200000)⟩, ⟨129, true, (102563/1000000)⟩, ⟨136, true, (146843/1000000)⟩, ⟨125, true, (345251/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨47, true, (115239/1000000)⟩, ⟨256, true, (101421/500000)⟩, ⟨569, true, (173067/1000000)⟩, ⟨156, true, (1831/12500)⟩, ⟨139, true, (23579/200000)⟩, ⟨136, true, (146843/1000000)⟩, ⟨125, true, (345251/1000000)⟩, ⟨36, true, (126173/1000000)⟩, ⟨234, true, (79661/250000)⟩, ⟨239, true, (1773/8000)⟩, ⟨369, true, (10277/50000)⟩, ⟨123, true, (318613/1000000)⟩, ⟨14, true, (91243/250000)⟩, ⟨146, true, (44743/250000)⟩, ⟨234, false, (62999/100000)⟩, ⟨129, false, (15953/31250)⟩, ⟨123, false, (62999/100000)⟩, ⟨156, false, (92177/200000)⟩, ⟨468, false, (659989/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 18, 20, 23, 33, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 41, [32, 37, 6, 34, 11, 31, 20], ⟨147, true, (136017/1000000)⟩⟩, ⟨.polynomial 38, [8, 43, 6], ⟨13, true, (5719/15625)⟩⟩, ⟨.polynomial 14, [9, 42, 12], ⟨39, true, (424713/1000000)⟩⟩, ⟨.polynomial 16, [46, 45, 6], ⟨15, true, (1039/3125)⟩⟩, ⟨.polynomial 17, [47, 44, 6], ⟨59, true, (359067/1000000)⟩⟩, ⟨.polynomial 19, [13], ⟨123, true, (79661/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,1, false⟩, [31, 41, 48, 52, 4, 0], ⟨136, true, (146913/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [32, 42, 49, 53, 4, 16, 11], ⟨369, true, (20599/100000)⟩⟩]
def state22 : List Endpoint := [⟨369, true, (20599/100000)⟩, ⟨136, true, (146913/1000000)⟩, ⟨123, true, (79661/250000)⟩, ⟨59, true, (359067/1000000)⟩, ⟨15, true, (1039/3125)⟩, ⟨39, true, (424713/1000000)⟩, ⟨13, true, (5719/15625)⟩, ⟨147, true, (136017/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,7, true⟩, [33, 43, 50, 54, 8, 45, 7], ⟨467, true, (53501/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [31, 22, 51, 53, 57, 17, 3], ⟨236, true, (148737/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [31, 12, 50, 53, 55, 7], ⟨36, true, (31551/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 3,1, true⟩, [32, 13, 51, 54, 34, 43, 15], ⟨136, false, (19787/50000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [30, 38, 41, 3, 20, 2, 50], ⟨237, true, (132649/1000000)⟩⟩, ⟨.polynomial 25, [7, 28], ⟨239, true, (110823/500000)⟩⟩, ⟨.polynomial 26, [3, 56, 7], ⟨13, true, (366117/1000000)⟩⟩, ⟨.polynomial 27, [4, 55, 7], ⟨39, true, (212597/500000)⟩⟩]
def state23 : List Endpoint := [⟨39, true, (212597/500000)⟩, ⟨13, true, (366117/1000000)⟩, ⟨239, true, (110823/500000)⟩, ⟨237, true, (132649/1000000)⟩, ⟨136, false, (19787/50000)⟩, ⟨36, true, (31551/250000)⟩, ⟨236, true, (148737/1000000)⟩, ⟨467, true, (53501/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 30, [3, 53, 50], ⟨234, true, (318649/1000000)⟩⟩, ⟨.polynomial 31, [62, 57, 1, 60, 38], ⟨36, true, (1973/15625)⟩⟩, ⟨.polynomial 32, [65, 50, 14, 12, 41], ⟨125, true, (345433/1000000)⟩⟩, ⟨.polynomial 7, [4, 54, 61, 13, 44], ⟨136, true, (29387/200000)⟩⟩, ⟨.polynomial 42, [14, 47, 55, 24, 8], ⟨129, true, (102587/1000000)⟩⟩, ⟨.polynomial 10, [53, 48, 1, 49, 38], ⟨139, true, (117913/1000000)⟩⟩, ⟨.polynomial 40, [3, 62, 57, 17, 23, 63, 46], ⟨156, true, (36651/250000)⟩⟩, ⟨.polynomial 12, [66, 2, 63, 4, 18, 58, 48], ⟨569, true, (2706/15625)⟩⟩]
def state24 : List Endpoint := [⟨569, true, (2706/15625)⟩, ⟨156, true, (36651/250000)⟩, ⟨139, true, (117913/1000000)⟩, ⟨129, true, (102587/1000000)⟩, ⟨136, true, (29387/200000)⟩, ⟨125, true, (345433/1000000)⟩, ⟨36, true, (1973/15625)⟩, ⟨234, true, (318649/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 35, [69, 59, 56, 70, 20, 14, 47], ⟨256, true, (202923/1000000)⟩⟩, ⟨.polynomial 36, [73, 24, 10, 62, 72, 59, 41], ⟨47, true, (7207/62500)⟩⟩, ⟨.polynomial 41, [58, 63, 7, 60, 20, 57, 46], ⟨147, true, (136043/1000000)⟩⟩, ⟨.polynomial 38, [9, 69, 7], ⟨13, true, (366207/1000000)⟩⟩, ⟨.polynomial 14, [10, 68, 20], ⟨39, true, (212631/500000)⟩⟩, ⟨.polynomial 16, [72, 71, 6], ⟨15, true, (83151/250000)⟩⟩, ⟨.polynomial 17, [73, 70, 6], ⟨59, true, (22449/62500)⟩⟩, ⟨.polynomial 19, [14], ⟨123, true, (318649/1000000)⟩⟩]
def state25 : List Endpoint := [⟨123, true, (318649/1000000)⟩, ⟨59, true, (22449/62500)⟩, ⟨15, true, (83151/250000)⟩, ⟨39, true, (212631/500000)⟩, ⟨13, true, (366207/1000000)⟩, ⟨147, true, (136043/1000000)⟩, ⟨47, true, (7207/62500)⟩, ⟨256, true, (202923/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨123, true, (318649/1000000)⟩, ⟨59, true, (22449/62500)⟩, ⟨15, true, (83151/250000)⟩, ⟨39, true, (212631/500000)⟩, ⟨13, true, (366207/1000000)⟩, ⟨147, true, (136043/1000000)⟩, ⟨47, true, (7207/62500)⟩, ⟨256, true, (202923/1000000)⟩, ⟨569, true, (2706/15625)⟩, ⟨139, true, (117913/1000000)⟩, ⟨234, true, (318649/1000000)⟩, ⟨239, true, (110823/500000)⟩, ⟨14, true, (91243/250000)⟩, ⟨146, true, (44743/250000)⟩, ⟨234, false, (62999/100000)⟩, ⟨129, false, (15953/31250)⟩, ⟨123, false, (62999/100000)⟩, ⟨156, false, (92177/200000)⟩, ⟨468, false, (659989/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 15, 18, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,1, false⟩, [25, 35, 42, 46, 4, 0], ⟨136, true, (29391/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [26, 36, 43, 47, 4, 12, 10], ⟨369, true, (103061/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, true⟩, [27, 37, 44, 48, 8, 39, 7], ⟨467, true, (107023/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [25, 16, 45, 47, 51, 13, 3], ⟨236, true, (74369/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [25, 12, 44, 47, 49, 7], ⟨36, true, (63141/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 3,1, true⟩, [26, 13, 45, 48, 28, 37, 14], ⟨136, false, (197869/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [24, 32, 35, 3, 16, 2, 44], ⟨237, true, (2653/20000)⟩⟩, ⟨.polynomial 25, [7, 22], ⟨239, true, (4433/20000)⟩⟩]
def state26 : List Endpoint := [⟨239, true, (4433/20000)⟩, ⟨237, true, (2653/20000)⟩, ⟨136, false, (197869/500000)⟩, ⟨36, true, (63141/500000)⟩, ⟨236, true, (74369/500000)⟩, ⟨467, true, (107023/1000000)⟩, ⟨369, true, (103061/500000)⟩, ⟨136, true, (29391/200000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 26, [3, 50, 7], ⟨13, true, (366237/1000000)⟩⟩, ⟨.polynomial 27, [4, 49, 7], ⟨39, true, (106351/250000)⟩⟩, ⟨.polynomial 30, [3, 47, 44], ⟨234, true, (6373/20000)⟩⟩, ⟨.polynomial 31, [56, 51, 1, 54, 32], ⟨36, true, (63151/500000)⟩⟩, ⟨.polynomial 32, [59, 44, 14, 12, 35], ⟨125, true, (69099/200000)⟩⟩, ⟨.polynomial 7, [4, 48, 55, 13, 38], ⟨136, true, (73481/500000)⟩⟩, ⟨.polynomial 42, [14, 41, 49, 23, 8], ⟨129, true, (102593/1000000)⟩⟩, ⟨.polynomial 10, [47, 42, 1, 43, 32], ⟨139, true, (117919/1000000)⟩⟩]
def state27 : List Endpoint := [⟨139, true, (117919/1000000)⟩, ⟨129, true, (102593/1000000)⟩, ⟨136, true, (73481/500000)⟩, ⟨125, true, (69099/200000)⟩, ⟨36, true, (63151/500000)⟩, ⟨234, true, (6373/20000)⟩, ⟨39, true, (106351/250000)⟩, ⟨13, true, (366237/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 40, [3, 56, 51, 17, 23, 57, 40], ⟨156, true, (73323/500000)⟩⟩, ⟨.polynomial 12, [60, 2, 57, 4, 18, 52, 42], ⟨569, true, (173223/1000000)⟩⟩, ⟨.polynomial 35, [63, 53, 50, 64, 20, 14, 41], ⟨256, true, (25369/125000)⟩⟩, ⟨.polynomial 41, [51, 56, 6, 53, 19, 50, 39], ⟨147, true, (136051/1000000)⟩⟩, ⟨.polynomial 38, [8, 62, 6], ⟨13, true, (45783/125000)⟩⟩, ⟨.polynomial 14, [9, 61, 19], ⟨39, true, (26589/62500)⟩⟩, ⟨.polynomial 16, [65, 64, 5], ⟨15, true, (166323/500000)⟩⟩, ⟨.polynomial 17, [66, 63, 5], ⟨59, true, (359223/1000000)⟩⟩]
def state28 : List Endpoint := [⟨59, true, (359223/1000000)⟩, ⟨15, true, (166323/500000)⟩, ⟨39, true, (26589/62500)⟩, ⟨13, true, (45783/125000)⟩, ⟨147, true, (136051/1000000)⟩, ⟨256, true, (25369/125000)⟩, ⟨569, true, (173223/1000000)⟩, ⟨156, true, (73323/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 19, [13], ⟨123, true, (6373/20000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,1, false⟩, [50, 60, 67, 71, 4, 0], ⟨136, true, (18371/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [51, 61, 68, 72, 4, 18, 10], ⟨369, true, (206161/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [49, 40, 69, 71, 75, 16, 2], ⟨236, true, (148739/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [49, 10, 68, 71, 73, 6], ⟨36, true, (25261/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 3,1, true⟩, [50, 11, 69, 72, 52, 61, 13], ⟨136, false, (395737/1000000)⟩⟩, ⟨.polynomial 25, [5, 45], ⟨239, true, (221651/1000000)⟩⟩, ⟨.polynomial 26, [2, 73, 5], ⟨13, true, (366273/1000000)⟩⟩]
def state29 : List Endpoint := [⟨13, true, (366273/1000000)⟩, ⟨239, true, (221651/1000000)⟩, ⟨136, false, (395737/1000000)⟩, ⟨36, true, (25261/200000)⟩, ⟨236, true, (148739/1000000)⟩, ⟨369, true, (206161/1000000)⟩, ⟨136, true, (18371/125000)⟩, ⟨123, true, (6373/20000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨13, true, (366273/1000000)⟩, ⟨239, true, (221651/1000000)⟩, ⟨136, false, (395737/1000000)⟩, ⟨36, true, (25261/200000)⟩, ⟨236, true, (148739/1000000)⟩, ⟨369, true, (206161/1000000)⟩, ⟨123, true, (6373/20000)⟩, ⟨59, true, (359223/1000000)⟩, ⟨15, true, (166323/500000)⟩, ⟨147, true, (136051/1000000)⟩, ⟨256, true, (25369/125000)⟩, ⟨139, true, (117919/1000000)⟩, ⟨234, true, (6373/20000)⟩, ⟨237, true, (2653/20000)⟩, ⟨14, true, (91243/250000)⟩, ⟨234, false, (62999/100000)⟩, ⟨123, false, (62999/100000)⟩, ⟨156, false, (92177/200000)⟩, ⟨459, false, (249/1000)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 13, 16, 21, 25, 44, 46, 48, 49, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 27, [3, 38, 5], ⟨39, true, (212733/500000)⟩⟩, ⟨.polynomial 31, [44, 39, 0, 42, 21], ⟨36, true, (126311/1000000)⟩⟩, ⟨.polynomial 32, [47, 32, 10, 8, 23], ⟨125, true, (86379/250000)⟩⟩, ⟨.polynomial 7, [3, 36, 43, 9, 26], ⟨136, true, (14697/100000)⟩⟩, ⟨.polynomial 42, [10, 29, 37, 15, 6], ⟨129, true, (20519/200000)⟩⟩, ⟨.polynomial 10, [35, 30, 1, 31, 22], ⟨139, true, (117921/1000000)⟩⟩, ⟨.polynomial 40, [3, 44, 39, 13, 16, 45, 28], ⟨156, true, (7333/50000)⟩⟩, ⟨.polynomial 12, [48, 2, 45, 4, 14, 40, 30], ⟨569, true, (173237/1000000)⟩⟩]
def state30 : List Endpoint := [⟨569, true, (173237/1000000)⟩, ⟨156, true, (7333/50000)⟩, ⟨139, true, (117921/1000000)⟩, ⟨129, true, (20519/200000)⟩, ⟨136, true, (14697/100000)⟩, ⟨125, true, (86379/250000)⟩, ⟨36, true, (126311/1000000)⟩, ⟨39, true, (212733/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 36, [54, 17, 8, 43, 53, 40, 24], ⟨47, true, (5767/50000)⟩⟩, ⟨.polynomial 41, [39, 44, 6, 41, 15, 38, 28], ⟨147, true, (68027/500000)⟩⟩, ⟨.polynomial 38, [8, 50, 6], ⟨13, true, (366281/1000000)⟩⟩, ⟨.polynomial 14, [9, 49, 16], ⟨39, true, (6648/15625)⟩⟩, ⟨.polynomial 16, [53, 52, 5], ⟨15, true, (16633/50000)⟩⟩, ⟨.polynomial 17, [54, 51, 5], ⟨59, true, (359237/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,1, false⟩, [37, 47, 54, 58, 3, 20], ⟨136, true, (36743/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [38, 48, 55, 59, 3, 16, 9], ⟨369, true, (206173/1000000)⟩⟩]
def state31 : List Endpoint := [⟨369, true, (206173/1000000)⟩, ⟨136, true, (36743/250000)⟩, ⟨59, true, (359237/1000000)⟩, ⟨15, true, (16633/50000)⟩, ⟨39, true, (6648/15625)⟩, ⟨13, true, (366281/1000000)⟩, ⟨147, true, (68027/500000)⟩, ⟨47, true, (5767/50000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,7, true⟩, [39, 49, 56, 60, 7, 51, 6], ⟨467, true, (13379/125000)⟩⟩, ⟨.polynomial 26, [15, 57, 2], ⟨13, true, (366283/1000000)⟩⟩, ⟨.polynomial 27, [16, 56, 2], ⟨39, true, (106371/250000)⟩⟩, ⟨.polynomial 31, [62, 57, 0, 60, 39], ⟨36, true, (126313/1000000)⟩⟩, ⟨.polynomial 32, [65, 50, 7, 26, 41], ⟨125, true, (345523/1000000)⟩⟩, ⟨.polynomial 42, [27, 46, 54, 15, 23], ⟨129, true, (25649/250000)⟩⟩, ⟨.polynomial 12, [63, 0, 60, 1, 8, 55, 45], ⟨569, true, (173241/1000000)⟩⟩, ⟨.polynomial 36, [69, 13, 5, 58, 68, 55, 39], ⟨47, true, (57671/500000)⟩⟩]
def state32 : List Endpoint := [⟨47, true, (57671/500000)⟩, ⟨569, true, (173241/1000000)⟩, ⟨129, true, (25649/250000)⟩, ⟨125, true, (345523/1000000)⟩, ⟨36, true, (126313/1000000)⟩, ⟨39, true, (106371/250000)⟩, ⟨13, true, (366283/1000000)⟩, ⟨467, true, (13379/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨47, true, (57671/500000)⟩, ⟨569, true, (173241/1000000)⟩, ⟨36, true, (126313/1000000)⟩, ⟨467, true, (13379/125000)⟩, ⟨136, true, (36743/250000)⟩, ⟨236, true, (148739/1000000)⟩, ⟨123, true, (6373/20000)⟩, ⟨234, true, (6373/20000)⟩, ⟨237, true, (2653/20000)⟩, ⟨14, true, (91243/250000)⟩, ⟨234, false, (62999/100000)⟩, ⟨459, false, (249/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 4, 7, 9, 28, 30, 36, 37, 38, 39, 42, 48, 50, 51, 52, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 69, 70] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 38, [2, 25, 4], ⟨13, true, (73257/200000)⟩⟩, ⟨.polynomial 43, [1, 23, 15], ⟨48, true, (150671/500000)⟩⟩, ⟨.polynomial 17, [28, 25, 3], ⟨59, true, (359241/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,1, true⟩, [13, 20, 23, 11, 31, 2, 12], ⟨17, true, (309987/1000000)⟩⟩]
def state33 : List Endpoint := [⟨17, true, (309987/1000000)⟩, ⟨59, true, (359241/1000000)⟩, ⟨48, true, (150671/500000)⟩, ⟨13, true, (73257/200000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-279/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-150671/500000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-359241/1000000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-6373/20000),[])]
def factor5 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-6373/20000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-279/1000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-148739/1000000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-36743/250000),[])]
def factor12 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-2653/20000),[])]
def factor13 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-309987/1000000),[])]
def factor15 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-13379/125000),[])]
def factor17 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-57671/500000),[])]
def factor19 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2]),(-1,[4])]
def factor24 : Polynomial := [(1,[13]), ((-211/250),[])]
def factor25 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation33
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation33
def factor33 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation34
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation34
def factor34 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor35 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state33, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨12, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (150671/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((150671/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (359241/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((359241/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨234, true, (6373/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((6373/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (6373/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((6373/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨149, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨236, true, (148739/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((148739/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (36743/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((36743/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (2653/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((2653/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (309987/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((309987/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (13379/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((13379/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (57671/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((57671/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.radial_depth.2
    have hu := hb (⟨459, false, (249/1000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (4,5,9)) ≤ (((249/1000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,9,1)) at hl
    rw [← signed_areaVars_index (5,9,1) true hs (by decide) (by decide +kernel)] at hl
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := p.projected_budgets.2.t2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation34.terms (by simpa [CoordinateRelation34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.terms) hs (by decide +kernel) hr
    unfold factor34
    norm_num [CoordinateRelation34.terms,Relation.terms,SignedPoly.evaluate,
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
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((24341/125000),(253797/1000000)), ((25657/62500),(224793/500000)), ((31177/40000),(26837/31250)), ((774507/1000000),(107969/125000)), ((707443/1000000),(107969/125000)), ((407649/500000),(872063/1000000)), ((9721/62500),(48289/250000)), ((430403/1000000),(120619/250000)), ((749897/1000000),(52481/62500)), ((84881/250000),(235551/500000)), ((939493/1000000),1), ((205189/1000000),(19523/50000)), ((136837/1000000),(57907/200000)), ((238057/250000),1)]

def box0 : Box := [((31/251),(48971/125000)), ((370523/1000000),(31657/55000)), ((107427/200000),(220/251)), ((424847/1000000),(220/251)), ((533367/1000000),(220/251)), ((76029/125000),(220/251)), ((31/251),(110777/200000)), ((43301/200000),(161721/250000)), ((370523/1000000),(220/251)), ((147967/1000000),(184509/250000)), ((702049/1000000),1), ((45951/250000),(558181/1000000)), ((31/251),(466633/1000000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(48971/125000)⟩, ⟨0,1,true,(370523/1000000)⟩, ⟨0,5,true,(76029/125000)⟩, ⟨1,3,true,(424847/1000000)⟩, ⟨2,4,true,(533367/1000000)⟩, ⟨2,12,false,(466633/1000000)⟩, ⟨3,2,true,(107427/200000)⟩, ⟨3,11,true,(45951/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsR.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(48971/125000)), ((370523/1000000),(32059/62500)), ((734073/1000000),(865741/1000000)), ((629779/1000000),(220/251)), ((533367/1000000),(220/251)), ((629779/1000000),(220/251)), ((31/251),(110777/200000)), ((43301/200000),(161721/250000)), ((370523/1000000),(220/251)), ((147967/1000000),(184509/250000)), ((895943/1000000),1), ((45951/250000),(433269/1000000)), ((31/251),(466633/1000000)), ((702049/1000000),1)]
def cutGroup1 : List Cut := [⟨4,1,false,(32059/62500)⟩, ⟨4,2,true,(734073/1000000)⟩, ⟨4,3,true,(629779/1000000)⟩, ⟨5,5,true,(629779/1000000)⟩, ⟨6,10,true,(20521/25000)⟩, ⟨6,11,false,(433269/1000000)⟩, ⟨7,2,false,(865741/1000000)⟩, ⟨7,10,true,(895943/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(48971/125000)), ((370523/1000000),(32059/62500)), ((734073/1000000),(865741/1000000)), ((629779/1000000),(220/251)), ((533367/1000000),(220/251)), ((629779/1000000),(220/251)), ((31/251),(80279/200000)), ((6007/20000),(58169/100000)), ((16467/40000),(865741/1000000)), ((267861/1000000),(184509/250000)), ((895943/1000000),1), ((45951/250000),(433269/1000000)), ((31/251),(466633/1000000)), ((788051/1000000),1)]
def cutGroup2 : List Cut := [⟨8,13,true,(722779/1000000)⟩, ⟨9,13,true,(788051/1000000)⟩, ⟨10,7,true,(6007/20000)⟩, ⟨11,6,false,(80279/200000)⟩, ⟨11,7,false,(58169/100000)⟩, ⟨12,9,true,(267861/1000000)⟩, ⟨13,8,false,(865741/1000000)⟩, ⟨14,8,true,(16467/40000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(389571/1000000)), ((370523/1000000),(32059/62500)), ((734073/1000000),(865741/1000000)), ((629779/1000000),(220/251)), ((533367/1000000),(220/251)), ((629779/1000000),(220/251)), ((31121/250000),(4401/12500)), ((88279/250000),(58169/100000)), ((697653/1000000),(865741/1000000)), ((3847/12500),(695779/1000000)), ((895943/1000000),1), ((45951/250000),(433269/1000000)), ((31/251),(466633/1000000)), ((788051/1000000),1)]
def cutGroup3 : List Cut := [⟨15,9,true,(3847/12500)⟩, ⟨16,9,false,(709223/1000000)⟩, ⟨17,0,false,(389571/1000000)⟩, ⟨17,6,false,(4401/12500)⟩, ⟨17,7,true,(88279/250000)⟩, ⟨18,9,false,(695779/1000000)⟩, ⟨19,6,true,(31121/250000)⟩, ⟨20,8,true,(697653/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(355309/1000000)), ((386163/1000000),(32059/62500)), ((734073/1000000),(865741/1000000)), ((629779/1000000),(220/251)), ((533367/1000000),(865741/1000000)), ((8821/12500),(220/251)), ((31121/250000),(200189/1000000)), ((88279/250000),(120619/250000)), ((697653/1000000),(865741/1000000)), ((3847/12500),(33863/62500)), ((895943/1000000),1), ((45951/250000),(433269/1000000)), ((31/251),(466633/1000000)), ((211/250),1)]
def cutGroup4 : List Cut := [⟨20,9,false,(33863/62500)⟩, ⟨21,1,true,(386163/1000000)⟩, ⟨21,5,true,(8821/12500)⟩, ⟨21,6,false,(200189/1000000)⟩, ⟨21,7,false,(120619/250000)⟩, ⟨22,0,false,(355309/1000000)⟩, ⟨23,4,false,(865741/1000000)⟩, ⟨24,13,true,(211/250)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((606/3125),(355309/1000000)), ((386163/1000000),(32059/62500)), ((734073/1000000),(107969/125000)), ((629779/1000000),(107969/125000)), ((533367/1000000),(107969/125000)), ((8821/12500),(874367/1000000)), ((31121/250000),(200189/1000000)), ((88279/250000),(120619/250000)), ((697653/1000000),(865741/1000000)), ((3847/12500),(33863/62500)), ((895943/1000000),1), ((606/3125),(433269/1000000)), ((68337/500000),(466633/1000000)), ((211/250),1)]
def cutGroup5 : List Cut := [⟨25,0,true,(606/3125)⟩, ⟨26,11,true,(606/3125)⟩, ⟨27,2,false,(107969/125000)⟩, ⟨28,4,false,(107969/125000)⟩, ⟨29,3,false,(874367/1000000)⟩, ⟨30,5,false,(874367/1000000)⟩, ⟨31,12,true,(68337/500000)⟩, ⟨32,3,false,(107969/125000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((24341/125000),(253797/1000000)), ((25657/62500),(224793/500000)), ((734073/1000000),(107969/125000)), ((774507/1000000),(107969/125000)), ((629779/1000000),(107969/125000)), ((774507/1000000),(874367/1000000)), ((31121/250000),(200189/1000000)), ((88279/250000),(120619/250000)), ((697653/1000000),(865741/1000000)), ((3847/12500),(33863/62500)), ((936577/1000000),1), ((606/3125),(433269/1000000)), ((68337/500000),(466633/1000000)), ((211/250),1)]
def cutGroup6 : List Cut := [⟨32,4,true,(629779/1000000)⟩, ⟨33,1,false,(224793/500000)⟩, ⟨33,3,true,(774507/1000000)⟩, ⟨33,10,true,(936577/1000000)⟩, ⟨34,5,true,(774507/1000000)⟩, ⟨35,0,true,(24341/125000)⟩, ⟨0,0,false,(253797/1000000)⟩, ⟨0,1,true,(25657/62500)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((24341/125000),(253797/1000000)), ((25657/62500),(224793/500000)), ((31177/40000),(26837/31250)), ((774507/1000000),(107969/125000)), ((629779/1000000),(107969/125000)), ((407649/500000),(874367/1000000)), ((31121/250000),(200189/1000000)), ((88279/250000),(120619/250000)), ((697653/1000000),(865741/1000000)), ((3847/12500),(33863/62500)), ((939493/1000000),1), ((205189/1000000),(19523/50000)), ((136837/1000000),(417641/1000000)), ((211/250),1)]
def cutGroup7 : List Cut := [⟨0,5,true,(407649/500000)⟩, ⟨2,12,false,(417641/1000000)⟩, ⟨36,12,true,(136837/1000000)⟩, ⟨3,11,true,(205189/1000000)⟩, ⟨4,2,true,(31177/40000)⟩, ⟨6,11,false,(19523/50000)⟩, ⟨7,2,false,(26837/31250)⟩, ⟨7,10,true,(939493/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((24341/125000),(253797/1000000)), ((25657/62500),(224793/500000)), ((31177/40000),(26837/31250)), ((774507/1000000),(107969/125000)), ((12807/20000),(107969/125000)), ((407649/500000),(872063/1000000)), ((68651/500000),(200189/1000000)), ((88279/250000),(120619/250000)), ((697653/1000000),(52481/62500)), ((3847/12500),(33863/62500)), ((939493/1000000),1), ((205189/1000000),(19523/50000)), ((136837/1000000),(360239/1000000)), ((238057/250000),1)]
def cutGroup8 : List Cut := [⟨8,13,true,(445631/500000)⟩, ⟨9,4,true,(12807/20000)⟩, ⟨9,5,false,(872063/1000000)⟩, ⟨9,12,false,(360239/1000000)⟩, ⟨9,13,true,(238057/250000)⟩, ⟨37,6,true,(68651/500000)⟩, ⟨13,8,false,(26837/31250)⟩, ⟨38,8,false,(52481/62500)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨15,9,true,(84881/250000)⟩, ⟨17,4,true,(707443/1000000)⟩, ⟨17,6,false,(48289/250000)⟩, ⟨17,7,true,(430403/1000000)⟩, ⟨19,6,true,(9721/62500)⟩, ⟨19,12,false,(57907/200000)⟩, ⟨20,8,true,(749897/1000000)⟩, ⟨20,9,false,(235551/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state33, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state33, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor21.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor21 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBHP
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
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  exact coordinate_false p hbox hs hstate33


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hBEQ hBHP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmpmp
