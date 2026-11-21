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

/-! The scalar contradiction of the HA/RE route Rpmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmmmm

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (5,7,2) false, Bracket.fact (5,7,0) false, Bracket.fact (6,4,2) false, Bracket.fact (6,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,2,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,0,3) true, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) false, Bracket.fact (2,6,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) false, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) false :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) false hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, base_holds p hc⟩⟩⟩⟩⟩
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
  let tb11 := (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,9) false) :: (Bracket.fact (2,6,5) false) :: (Bracket.fact (2,6,8) false) :: tb3
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 3, .central false, .hull 2, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 2, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 2, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩]) ht3 (by rfl)
  let tb19 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,7,2) false) :: (Bracket.fact (5,7,0) false) :: (Bracket.fact (6,4,2) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,1) true) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .hull 5, .central true, .hull 4, false, false⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨249, true, (690175889/3150050000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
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
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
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
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (5180129643639/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-5180129643639/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,3,4,1,9⟩
def clause : Clause := [[(-1,[234, 129]), (-1,[123, 249]), (1,[239, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,4,1,8,9⟩
def clause : Clause := [[(1,[124, 289]), (-1,[248, 129]), (-1,[249, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(1,[234, 147]), (-1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(-1,[124, 69]), (-1,[149, 26]), (1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 7 2 4 1 9
def clause : Clause := [[(1,[124, 79]), (-1,[149, 27]), (-1,[129, 47]), (-1,[249, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 8 2 4 1 9
def clause : Clause := [[(1,[124, 89]), (-1,[149, 28]), (-1,[129, 48]), (-1,[249, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 9 2 3 1 6
def clause : Clause := [[(-1,[123, 69]), (-1,[136, 29]), (-1,[126, 39]), (1,[236, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 9 2 1 6 7
def clause : Clause := [[(-1,[126, 79]), (-1,[167, 29]), (1,[267, 19]), (-1,[127, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 9 2 1 6 8
def clause : Clause := [[(-1,[126, 89]), (-1,[168, 29]), (1,[268, 19]), (-1,[128, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.supportPent (0,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.supportPent (2,7,4,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C21

namespace C22
def terms : SignedPoly := earSupportTerms (2,3,4,9,1) true (67081/40000)
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(1,[46, 129]), (-1,[469, 12]), (-1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(1,[235, 147]), (-1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (1,[124, 36]), (-1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 0 6 2 3 1 9
def clause : Clause := [[(-1,[123, 69]), (-1,[139, 26]), (1,[129, 36]), (-1,[239, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 7 8 2 3 4 6
def clause : Clause := [[(-1,[234, 678]), (1,[346, 278]), (-1,[246, 378]), (-1,[236, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,4,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C21.terms (by
      have hO := p.occupied_ear 6 0 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C21.terms,SignedPoly.evaluate,Bracket.eval]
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
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [54, 45, 53, 49, 11], ⟨39, true, (59597/250000)⟩⟩, ⟨.polynomial 1, [43, 31, 42, 37, 7], ⟨239, true, (19819/125000)⟩⟩, ⟨.polynomial 2, [39, 32, 38, 33, 8], ⟨289, true, (19819/125000)⟩⟩, ⟨.polynomial 3, [42, 31, 41, 32, 12], ⟨147, true, (127737/1000000)⟩⟩, ⟨.polynomial 4, [43, 28, 37, 33, 11], ⟨146, true, (127737/1000000)⟩⟩, ⟨.polynomial 5, [40, 29, 38, 30, 12], ⟨156, true, (101499/1000000)⟩⟩, ⟨.polynomial 6, [45, 23, 36, 28, 10], ⟨149, true, (9303/100000)⟩⟩, ⟨.polynomial 7, [46, 51, 0, 65, 43, 55, 9], ⟨46, true, (63113/500000)⟩⟩]
def state0 : List Endpoint := [⟨46, true, (63113/500000)⟩, ⟨149, true, (9303/100000)⟩, ⟨156, true, (101499/1000000)⟩, ⟨146, true, (127737/1000000)⟩, ⟨147, true, (127737/1000000)⟩, ⟨289, true, (19819/125000)⟩, ⟨239, true, (19819/125000)⟩, ⟨39, true, (59597/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [1, 65, 38, 60, 44, 55, 14], ⟨79, true, (3413/31250)⟩⟩, ⟨.polynomial 9, [2, 65, 39, 60, 45, 55, 15], ⟨89, true, (84211/500000)⟩⟩, ⟨.polynomial 10, [51, 54, 34, 65, 43, 9, 20], ⟨236, true, (4093/31250)⟩⟩, ⟨.polynomial 11, [44, 2, 27, 66, 43, 55, 21], ⟨267, true, (51629/500000)⟩⟩, ⟨.polynomial 12, [45, 2, 27, 67, 43, 56, 22], ⟨268, true, (115963/1000000)⟩⟩, ⟨.polynomial 13, [73, 37, 63, 54, 71, 38, 25], ⟨256, true, (123591/1000000)⟩⟩, ⟨.polynomial 14, [6, 62, 9], ⟨14, true, (346963/1000000)⟩⟩, ⟨.polynomial 15, [4, 48, 39], ⟨123, true, (19811/62500)⟩⟩]
def state1 : List Endpoint := [⟨123, true, (19811/62500)⟩, ⟨14, true, (346963/1000000)⟩, ⟨256, true, (123591/1000000)⟩, ⟨268, true, (115963/1000000)⟩, ⟨267, true, (51629/500000)⟩, ⟨236, true, (4093/31250)⟩, ⟨89, true, (84211/500000)⟩, ⟨79, true, (3413/31250)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [2, 49, 10], ⟨125, true, (31809/100000)⟩⟩, ⟨.polynomial 17, [50, 5, 33], ⟨127, true, (144629/500000)⟩⟩, ⟨.polynomial 18, [51, 5, 33], ⟨128, true, (301963/1000000)⟩⟩, ⟨.polynomial 19, [4, 29], ⟨49, true, (199967/1000000)⟩⟩, ⟨.polynomial 20, [2, 22], ⟨279, true, (126509/1000000)⟩⟩, ⟨.polynomial 21, [], ⟨458, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,3, false⟩, [32, 36, 66, 70, 84, 6, 20], ⟨236, true, (77563/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,4, false⟩, [33, 37, 67, 71, 84, 62, 59], ⟨246, true, (59847/250000)⟩⟩]
def state2 : List Endpoint := [⟨246, true, (59847/250000)⟩, ⟨236, true, (77563/500000)⟩, ⟨458, false, (249/1000)⟩, ⟨279, true, (126509/1000000)⟩, ⟨49, true, (199967/1000000)⟩, ⟨128, true, (301963/1000000)⟩, ⟨127, true, (144629/500000)⟩, ⟨125, true, (31809/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [34, 38, 68, 72, 84, 7, 58], ⟨256, true, (7791/50000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [35, 39, 69, 73, 82, 7, 4], ⟨267, true, (142303/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,8, false⟩, [36, 40, 70, 74, 82, 7, 23], ⟨268, true, (30381/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 4,7, true⟩, [37, 41, 71, 75, 79, 23, 45], ⟨467, true, (100453/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, true⟩, [35, 52, 61, 5, 37, 29], ⟨346, false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [36, 53, 62, 6, 65, 55, 22], ⟨469, true, (127899/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [37, 54, 63, 7, 13, 55], ⟨156, true, (106459/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,8, false⟩, [34, 46, 4, 64, 36, 31], ⟨468, false, (65901/100000)⟩⟩]
def state3 : List Endpoint := [⟨468, false, (65901/100000)⟩, ⟨156, true, (106459/1000000)⟩, ⟨469, true, (127899/1000000)⟩, ⟨346, false, (722479/1000000)⟩, ⟨467, true, (100453/1000000)⟩, ⟨268, true, (30381/200000)⟩, ⟨267, true, (142303/1000000)⟩, ⟨256, true, (7791/50000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨468, false, (65901/100000)⟩, ⟨156, true, (106459/1000000)⟩, ⟨469, true, (127899/1000000)⟩, ⟨346, false, (722479/1000000)⟩, ⟨467, true, (100453/1000000)⟩, ⟨267, true, (142303/1000000)⟩, ⟨256, true, (7791/50000)⟩, ⟨246, true, (59847/250000)⟩, ⟨236, true, (77563/500000)⟩, ⟨458, false, (249/1000)⟩, ⟨49, true, (199967/1000000)⟩, ⟨123, true, (19811/62500)⟩, ⟨14, true, (346963/1000000)⟩, ⟨146, true, (127737/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨249, true, (690175889/3150050000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 16, 17, 27, 34, 38, 39, 40, 41, 42, 43, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 65, 66, 68, 70, 71, 72, 74, 75, 76, 77, 80, 82, 83, 84, 88, 90, 91, 92, 93, 94] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [0, 21, 26, 4, 55, 52, 51], ⟨27, true, (102549/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [1, 22, 27, 5, 44, 9, 43], ⟨237, true, (25603/200000)⟩⟩, ⟨.polynomial 22, [13, 16], ⟨239, true, (26023/125000)⟩⟩, ⟨.polynomial 23, [1, 43, 38], ⟨234, true, (62803/200000)⟩⟩, ⟨.polynomial 24, [12, 41, 35], ⟨123, true, (170563/500000)⟩⟩, ⟨.polynomial 25, [11, 42, 6], ⟨125, true, (355279/1000000)⟩⟩, ⟨.polynomial 26, [43, 11, 29], ⟨127, true, (328303/1000000)⟩⟩, ⟨.polynomial 27, [19, 31, 53, 36, 27], ⟨149, true, (101101/1000000)⟩⟩]
def state4 : List Endpoint := [⟨149, true, (101101/1000000)⟩, ⟨127, true, (328303/1000000)⟩, ⟨125, true, (355279/1000000)⟩, ⟨123, true, (170563/500000)⟩, ⟨234, true, (62803/200000)⟩, ⟨239, true, (26023/125000)⟩, ⟨237, true, (25603/200000)⟩, ⟨27, true, (102549/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 5, [2, 39, 45, 40, 24], ⟨156, true, (111699/1000000)⟩⟩, ⟨.polynomial 28, [11, 62, 54, 50, 19, 46, 23], ⟨46, true, (2012/15625)⟩⟩, ⟨.polynomial 29, [42, 50, 4, 45, 5, 38, 27], ⟨147, true, (35009/250000)⟩⟩, ⟨.polynomial 14, [1, 58, 24], ⟨14, true, (69901/200000)⟩⟩, ⟨.polynomial 16, [18, 49, 3], ⟨125, true, (360519/1000000)⟩⟩, ⟨.polynomial 19, [1, 32], ⟨49, true, (201433/1000000)⟩⟩, ⟨.polynomial 20, [7, 28], ⟨279, true, (71793/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,3, false⟩, [34, 37, 60, 62, 71, 10, 12], ⟨236, true, (85479/500000)⟩⟩]
def state5 : List Endpoint := [⟨236, true, (85479/500000)⟩, ⟨279, true, (71793/500000)⟩, ⟨49, true, (201433/1000000)⟩, ⟨125, true, (360519/1000000)⟩, ⟨14, true, (69901/200000)⟩, ⟨147, true, (35009/250000)⟩, ⟨46, true, (2012/15625)⟩, ⟨156, true, (111699/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [35, 38, 61, 63, 70, 3, 54], ⟨256, true, (41231/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [36, 39, 62, 64, 16, 10, 2], ⟨267, true, (39949/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 4,7, true⟩, [37, 40, 63, 65, 68, 7, 43], ⟨467, true, (25773/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [35, 50, 56, 3, 58, 52, 11], ⟨469, true, (2089/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [36, 51, 57, 4, 7, 52], ⟨156, true, (56219/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [21, 42, 47, 2, 17, 5, 63], ⟨237, true, (135191/1000000)⟩⟩, ⟨.polynomial 22, [17, 36], ⟨239, true, (112023/500000)⟩⟩, ⟨.polynomial 23, [1, 63, 58], ⟨234, true, (321191/1000000)⟩⟩]
def state6 : List Endpoint := [⟨234, true, (321191/1000000)⟩, ⟨239, true, (112023/500000)⟩, ⟨237, true, (135191/1000000)⟩, ⟨156, true, (56219/500000)⟩, ⟨469, true, (2089/15625)⟩, ⟨467, true, (25773/250000)⟩, ⟨267, true, (39949/250000)⟩, ⟨256, true, (41231/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 24, [8, 61, 55], ⟨123, true, (178479/500000)⟩⟩, ⟨.polynomial 25, [8, 62, 4], ⟨125, true, (185181/500000)⟩⟩, ⟨.polynomial 26, [63, 8, 49], ⟨127, true, (86449/250000)⟩⟩, ⟨.polynomial 27, [15, 51, 73, 56, 47], ⟨149, true, (101459/1000000)⟩⟩, ⟨.polynomial 5, [2, 59, 65, 60, 44], ⟨156, true, (4553/40000)⟩⟩, ⟨.polynomial 28, [9, 82, 74, 70, 15, 66, 43], ⟨46, true, (64971/500000)⟩⟩, ⟨.polynomial 29, [62, 70, 4, 65, 5, 58, 47], ⟨147, true, (71927/500000)⟩⟩, ⟨.polynomial 14, [1, 78, 44], ⟨14, true, (350679/1000000)⟩⟩]
def state7 : List Endpoint := [⟨14, true, (350679/1000000)⟩, ⟨147, true, (71927/500000)⟩, ⟨46, true, (64971/500000)⟩, ⟨156, true, (4553/40000)⟩, ⟨149, true, (101459/1000000)⟩, ⟨127, true, (86449/250000)⟩, ⟨125, true, (185181/500000)⟩, ⟨123, true, (178479/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨14, true, (350679/1000000)⟩, ⟨147, true, (71927/500000)⟩, ⟨156, true, (4553/40000)⟩, ⟨149, true, (101459/1000000)⟩, ⟨127, true, (86449/250000)⟩, ⟨123, true, (178479/500000)⟩, ⟨234, true, (321191/1000000)⟩, ⟨239, true, (112023/500000)⟩, ⟨256, true, (41231/250000)⟩, ⟨27, true, (102549/1000000)⟩, ⟨468, false, (65901/100000)⟩, ⟨346, false, (722479/1000000)⟩, ⟨246, true, (59847/250000)⟩, ⟨458, false, (249/1000)⟩, ⟨146, true, (127737/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨249, true, (690175889/3150050000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 3, 4, 5, 7, 8, 9, 15, 31, 32, 35, 39, 41, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 88] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 16, [8, 38, 2], ⟨125, true, (371749/1000000)⟩⟩, ⟨.polynomial 19, [1, 21], ⟨49, true, (202109/1000000)⟩⟩, ⟨.polynomial 20, [6, 17], ⟨279, true, (37809/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,3, false⟩, [23, 26, 48, 50, 57, 8, 10], ⟨236, true, (177759/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [24, 27, 49, 51, 57, 3, 43], ⟨256, true, (83667/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [25, 28, 50, 52, 14, 9, 2], ⟨267, true, (165191/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 4,7, true⟩, [26, 29, 51, 53, 56, 7, 32], ⟨467, true, (12989/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [24, 39, 45, 3, 47, 41, 10], ⟨469, true, (133953/1000000)⟩⟩]
def state8 : List Endpoint := [⟨469, true, (133953/1000000)⟩, ⟨467, true, (12989/125000)⟩, ⟨267, true, (165191/1000000)⟩, ⟨256, true, (83667/500000)⟩, ⟨236, true, (177759/1000000)⟩, ⟨279, true, (37809/250000)⟩, ⟨49, true, (202109/1000000)⟩, ⟨125, true, (371749/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [25, 40, 46, 4, 7, 41], ⟨156, true, (5701/50000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [19, 31, 36, 2, 15, 5, 52], ⟨237, true, (137163/1000000)⟩⟩, ⟨.polynomial 22, [15, 25], ⟨239, true, (58611/250000)⟩⟩, ⟨.polynomial 23, [1, 52, 47], ⟨234, true, (323163/1000000)⟩⟩, ⟨.polynomial 24, [8, 50, 44], ⟨123, true, (363759/1000000)⟩⟩, ⟨.polynomial 25, [8, 51, 4], ⟨125, true, (187177/500000)⟩⟩, ⟨.polynomial 26, [52, 8, 38], ⟨127, true, (351191/1000000)⟩⟩, ⟨.polynomial 27, [15, 40, 61, 45, 36], ⟨149, true, (12703/125000)⟩⟩]
def state9 : List Endpoint := [⟨149, true, (12703/125000)⟩, ⟨127, true, (351191/1000000)⟩, ⟨125, true, (187177/500000)⟩, ⟨123, true, (363759/1000000)⟩, ⟨234, true, (323163/1000000)⟩, ⟨239, true, (58611/250000)⟩, ⟨237, true, (137163/1000000)⟩, ⟨156, true, (5701/50000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 5, [2, 48, 54, 49, 33], ⟨156, true, (114387/1000000)⟩⟩, ⟨.polynomial 28, [9, 69, 62, 59, 15, 55, 32], ⟨46, true, (32523/250000)⟩⟩, ⟨.polynomial 29, [51, 59, 4, 54, 5, 47, 36], ⟨147, true, (145187/1000000)⟩⟩, ⟨.polynomial 14, [1, 66, 33], ⟨14, true, (350829/1000000)⟩⟩, ⟨.polynomial 16, [15, 58, 3], ⟨125, true, (374721/1000000)⟩⟩, ⟨.polynomial 19, [1, 41], ⟨49, true, (50549/250000)⟩⟩, ⟨.polynomial 20, [7, 37], ⟨279, true, (38399/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,3, false⟩, [43, 46, 68, 70, 77, 10, 12], ⟨236, true, (3629/20000)⟩⟩]
def state10 : List Endpoint := [⟨236, true, (3629/20000)⟩, ⟨279, true, (38399/250000)⟩, ⟨49, true, (50549/250000)⟩, ⟨125, true, (374721/1000000)⟩, ⟨14, true, (350829/1000000)⟩, ⟨147, true, (145187/1000000)⟩, ⟨46, true, (32523/250000)⟩, ⟨156, true, (114387/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [44, 47, 69, 71, 77, 3, 63], ⟨256, true, (41993/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [45, 48, 70, 72, 34, 10, 2], ⟨267, true, (20857/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 4,7, true⟩, [46, 49, 71, 73, 76, 7, 52], ⟨467, true, (52099/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [44, 59, 65, 3, 67, 61, 11], ⟨469, true, (134071/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [45, 60, 66, 4, 7, 61], ⟨156, true, (114439/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [39, 51, 56, 2, 17, 5, 72], ⟨237, true, (68981/500000)⟩⟩, ⟨.polynomial 22, [17, 45], ⟨239, true, (238911/1000000)⟩⟩, ⟨.polynomial 23, [1, 72, 67], ⟨234, true, (161981/500000)⟩⟩]
def state11 : List Endpoint := [⟨234, true, (161981/500000)⟩, ⟨239, true, (238911/1000000)⟩, ⟨237, true, (68981/500000)⟩, ⟨156, true, (114439/1000000)⟩, ⟨469, true, (134071/1000000)⟩, ⟨467, true, (52099/500000)⟩, ⟨267, true, (20857/125000)⟩, ⟨256, true, (41993/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 24, [8, 70, 64], ⟨123, true, (7349/20000)⟩⟩, ⟨.polynomial 25, [8, 71, 4], ⟨125, true, (375411/1000000)⟩⟩, ⟨.polynomial 26, [72, 8, 58], ⟨127, true, (44107/125000)⟩⟩, ⟨.polynomial 27, [15, 60, 81, 65, 56], ⟨149, true, (20329/200000)⟩⟩, ⟨.polynomial 5, [2, 68, 74, 69, 53], ⟨156, true, (14317/125000)⟩⟩, ⟨.polynomial 30, [5, 84, 74, 88, 4, 19, 53], ⟨36, true, (135323/1000000)⟩⟩, ⟨.polynomial 28, [10, 90, 83, 80, 16, 76, 53], ⟨46, true, (1041/8000)⟩⟩, ⟨.polynomial 29, [72, 80, 5, 75, 6, 68, 57], ⟨147, true, (145773/1000000)⟩⟩]
def state12 : List Endpoint := [⟨147, true, (145773/1000000)⟩, ⟨46, true, (1041/8000)⟩, ⟨36, true, (135323/1000000)⟩, ⟨156, true, (14317/125000)⟩, ⟨149, true, (20329/200000)⟩, ⟨127, true, (44107/125000)⟩, ⟨125, true, (375411/1000000)⟩, ⟨123, true, (7349/20000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨147, true, (145773/1000000)⟩, ⟨46, true, (1041/8000)⟩, ⟨36, true, (135323/1000000)⟩, ⟨156, true, (14317/125000)⟩, ⟨149, true, (20329/200000)⟩, ⟨127, true, (44107/125000)⟩, ⟨123, true, (7349/20000)⟩, ⟨234, true, (161981/500000)⟩, ⟨239, true, (238911/1000000)⟩, ⟨256, true, (41993/250000)⟩, ⟨27, true, (102549/1000000)⟩, ⟨468, false, (65901/100000)⟩, ⟨346, false, (722479/1000000)⟩, ⟨246, true, (59847/250000)⟩, ⟨458, false, (249/1000)⟩, ⟨146, true, (127737/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨249, true, (690175889/3150050000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 31, [2, 46, 32], ⟨13, true, (321323/1000000)⟩⟩, ⟨.polynomial 14, [2, 47, 16], ⟨14, true, (175431/500000)⟩⟩, ⟨.polynomial 16, [11, 39, 5], ⟨125, true, (93877/250000)⟩⟩, ⟨.polynomial 19, [1, 23], ⟨49, true, (40443/200000)⟩⟩, ⟨.polynomial 20, [9, 20], ⟨279, true, (38581/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,3, false⟩, [25, 28, 49, 51, 58, 11, 13], ⟨236, true, (229/1250)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [26, 29, 50, 52, 58, 3, 44], ⟨256, true, (168141/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [27, 30, 51, 53, 17, 12, 2], ⟨267, true, (167369/1000000)⟩⟩]
def state13 : List Endpoint := [⟨267, true, (167369/1000000)⟩, ⟨256, true, (168141/1000000)⟩, ⟨236, true, (229/1250)⟩, ⟨279, true, (38581/250000)⟩, ⟨49, true, (40443/200000)⟩, ⟨125, true, (93877/250000)⟩, ⟨14, true, (175431/500000)⟩, ⟨13, true, (321323/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,9,1), 6, 4,7, true⟩, [28, 31, 52, 54, 57, 8, 34], ⟨467, true, (104323/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [26, 41, 46, 3, 48, 43, 13], ⟨469, true, (67043/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [27, 42, 47, 4, 7, 43], ⟨156, true, (2291/20000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [22, 33, 38, 2, 18, 5, 53], ⟨237, true, (69161/500000)⟩⟩, ⟨.polynomial 22, [18, 28], ⟨239, true, (48267/200000)⟩⟩, ⟨.polynomial 23, [1, 53, 49], ⟨234, true, (162161/500000)⟩⟩, ⟨.polynomial 24, [8, 51, 46], ⟨123, true, (923/2500)⟩⟩, ⟨.polynomial 25, [8, 52, 4], ⟨125, true, (375691/1000000)⟩⟩]
def state14 : List Endpoint := [⟨125, true, (375691/1000000)⟩, ⟨123, true, (923/2500)⟩, ⟨234, true, (162161/500000)⟩, ⟨239, true, (48267/200000)⟩, ⟨237, true, (69161/500000)⟩, ⟨156, true, (2291/20000)⟩, ⟨469, true, (67043/500000)⟩, ⟨467, true, (104323/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 26, [53, 8, 40], ⟨127, true, (353369/1000000)⟩⟩, ⟨.polynomial 32, [16, 42, 62, 50, 38], ⟨139, true, (230189/1000000)⟩⟩, ⟨.polynomial 27, [16, 43, 63, 48, 39], ⟨149, true, (2033/20000)⟩⟩, ⟨.polynomial 5, [3, 51, 56, 52, 36], ⟨156, true, (7161/62500)⟩⟩, ⟨.polynomial 33, [5, 64, 2, 70, 7, 66, 36], ⟨36, true, (849/6250)⟩⟩, ⟨.polynomial 28, [11, 72, 65, 62, 17, 58, 37], ⟨46, true, (130131/1000000)⟩⟩, ⟨.polynomial 29, [55, 62, 6, 58, 7, 51, 40], ⟨147, true, (18253/125000)⟩⟩, ⟨.polynomial 31, [2, 69, 55], ⟨13, true, (4023/12500)⟩⟩]
def state15 : List Endpoint := [⟨13, true, (4023/12500)⟩, ⟨147, true, (18253/125000)⟩, ⟨46, true, (130131/1000000)⟩, ⟨36, true, (849/6250)⟩, ⟨156, true, (7161/62500)⟩, ⟨149, true, (2033/20000)⟩, ⟨139, true, (230189/1000000)⟩, ⟨127, true, (353369/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 14, [2, 70, 39], ⟨14, true, (87717/250000)⟩⟩, ⟨.polynomial 16, [18, 62, 5], ⟨125, true, (375717/1000000)⟩⟩, ⟨.polynomial 19, [1, 46], ⟨49, true, (101109/500000)⟩⟩, ⟨.polynomial 20, [10, 43], ⟨279, true, (154549/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,3, false⟩, [48, 51, 72, 74, 81, 13, 15], ⟨236, true, (5753/31250)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [49, 52, 73, 75, 81, 3, 67], ⟨256, true, (33637/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [50, 53, 74, 76, 40, 13, 2], ⟨267, true, (167527/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 4,7, true⟩, [51, 54, 75, 77, 80, 8, 57], ⟨467, true, (104377/1000000)⟩⟩]
def state16 : List Endpoint := [⟨467, true, (104377/1000000)⟩, ⟨267, true, (167527/1000000)⟩, ⟨256, true, (33637/200000)⟩, ⟨236, true, (5753/31250)⟩, ⟨279, true, (154549/1000000)⟩, ⟨49, true, (101109/500000)⟩, ⟨125, true, (375717/1000000)⟩, ⟨14, true, (87717/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨467, true, (104377/1000000)⟩, ⟨267, true, (167527/1000000)⟩, ⟨256, true, (33637/200000)⟩, ⟨236, true, (5753/31250)⟩, ⟨49, true, (101109/500000)⟩, ⟨125, true, (375717/1000000)⟩, ⟨13, true, (4023/12500)⟩, ⟨149, true, (2033/20000)⟩, ⟨123, true, (923/2500)⟩, ⟨234, true, (162161/500000)⟩, ⟨27, true, (102549/1000000)⟩, ⟨468, false, (65901/100000)⟩, ⟨346, false, (722479/1000000)⟩, ⟨246, true, (59847/250000)⟩, ⟨458, false, (249/1000)⟩, ⟨129, false, (31657/55000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨249, true, (690175889/3150050000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 5, 6, 8, 13, 17, 18, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [16, 30, 35, 3, 37, 32, 7], ⟨469, true, (13409/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [17, 31, 36, 4, 6, 32], ⟨156, true, (114579/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [13, 23, 28, 2, 11, 5, 42], ⟨237, true, (138499/1000000)⟩⟩, ⟨.polynomial 22, [11, 18], ⟨239, true, (60621/250000)⟩⟩, ⟨.polynomial 23, [1, 42, 38], ⟨234, true, (324499/1000000)⟩⟩, ⟨.polynomial 24, [8, 40, 35], ⟨123, true, (23131/62500)⟩⟩, ⟨.polynomial 25, [8, 41, 4], ⟨125, true, (93941/250000)⟩⟩, ⟨.polynomial 26, [42, 8, 30], ⟨127, true, (353527/1000000)⟩⟩]
def state17 : List Endpoint := [⟨127, true, (353527/1000000)⟩, ⟨125, true, (93941/250000)⟩, ⟨123, true, (23131/62500)⟩, ⟨234, true, (324499/1000000)⟩, ⟨239, true, (60621/250000)⟩, ⟨237, true, (138499/1000000)⟩, ⟨156, true, (114579/1000000)⟩, ⟨469, true, (13409/100000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 32, [14, 32, 51, 39, 28], ⟨139, true, (115131/500000)⟩⟩, ⟨.polynomial 5, [2, 39, 44, 40, 25], ⟨156, true, (57293/500000)⟩⟩, ⟨.polynomial 33, [4, 52, 1, 58, 6, 54, 25], ⟨36, true, (68091/500000)⟩⟩, ⟨.polynomial 28, [10, 60, 53, 50, 15, 46, 26], ⟨46, true, (32533/250000)⟩⟩, ⟨.polynomial 29, [43, 50, 5, 46, 6, 40, 29], ⟨147, true, (4567/31250)⟩⟩, ⟨.polynomial 31, [2, 57, 43], ⟨13, true, (161091/500000)⟩⟩, ⟨.polynomial 16, [16, 49, 4], ⟨125, true, (375771/1000000)⟩⟩, ⟨.polynomial 20, [7, 30], ⟨279, true, (77309/500000)⟩⟩]
def state18 : List Endpoint := [⟨279, true, (77309/500000)⟩, ⟨125, true, (375771/1000000)⟩, ⟨13, true, (161091/500000)⟩, ⟨147, true, (4567/31250)⟩, ⟨46, true, (32533/250000)⟩, ⟨36, true, (68091/500000)⟩, ⟨156, true, (57293/500000)⟩, ⟨139, true, (115131/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,9,1), 6, 2,3, false⟩, [35, 38, 58, 60, 67, 10, 12], ⟨236, true, (36907/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [36, 39, 59, 61, 67, 2, 53], ⟨256, true, (168197/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [37, 40, 60, 62, 28, 10, 2], ⟨267, true, (20947/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 4,7, true⟩, [38, 41, 61, 63, 66, 6, 44], ⟨467, true, (104403/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [36, 50, 55, 3, 5, 51], ⟨156, true, (114587/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [32, 42, 47, 1, 16, 4, 61], ⟨237, true, (69293/500000)⟩⟩, ⟨.polynomial 22, [16, 37], ⟨239, true, (243073/1000000)⟩⟩, ⟨.polynomial 23, [1, 61, 57], ⟨234, true, (162293/500000)⟩⟩]
def state19 : List Endpoint := [⟨234, true, (162293/500000)⟩, ⟨239, true, (243073/1000000)⟩, ⟨237, true, (69293/500000)⟩, ⟨156, true, (114587/1000000)⟩, ⟨467, true, (104403/1000000)⟩, ⟨267, true, (20947/125000)⟩, ⟨256, true, (168197/1000000)⟩, ⟨236, true, (36907/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 24, [7, 59, 54], ⟨123, true, (74107/200000)⟩⟩, ⟨.polynomial 25, [7, 60, 4], ⟨125, true, (46973/125000)⟩⟩, ⟨.polynomial 26, [61, 7, 49], ⟨127, true, (44197/125000)⟩⟩, ⟨.polynomial 32, [13, 51, 70, 58, 47], ⟨139, true, (23031/100000)⟩⟩, ⟨.polynomial 5, [2, 58, 63, 59, 44], ⟨156, true, (114589/1000000)⟩⟩, ⟨.polynomial 33, [4, 71, 1, 77, 6, 73, 44], ⟨36, true, (34089/250000)⟩⟩, ⟨.polynomial 29, [61, 68, 4, 64, 5, 58, 47], ⟨147, true, (731/5000)⟩⟩, ⟨.polynomial 31, [1, 75, 61], ⟨13, true, (80589/250000)⟩⟩]
def state20 : List Endpoint := [⟨13, true, (80589/250000)⟩, ⟨147, true, (731/5000)⟩, ⟨36, true, (34089/250000)⟩, ⟨156, true, (114589/1000000)⟩, ⟨139, true, (23031/100000)⟩, ⟨127, true, (44197/125000)⟩, ⟨125, true, (46973/125000)⟩, ⟨123, true, (74107/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨13, true, (80589/250000)⟩, ⟨147, true, (731/5000)⟩, ⟨156, true, (114589/1000000)⟩, ⟨127, true, (44197/125000)⟩, ⟨123, true, (74107/200000)⟩, ⟨234, true, (162293/500000)⟩, ⟨239, true, (243073/1000000)⟩, ⟨256, true, (168197/1000000)⟩, ⟨46, true, (32533/250000)⟩, ⟨27, true, (102549/1000000)⟩, ⟨468, false, (65901/100000)⟩, ⟨346, false, (722479/1000000)⟩, ⟨246, true, (59847/250000)⟩, ⟨458, false, (249/1000)⟩, ⟨129, false, (31657/55000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 3, 5, 7, 8, 9, 14, 20, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 16, [7, 33, 2], ⟨125, true, (187893/500000)⟩⟩, ⟨.polynomial 20, [4, 15], ⟨279, true, (154639/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,3, false⟩, [20, 23, 40, 42, 49, 6, 8], ⟨236, true, (36951/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [21, 24, 41, 43, 49, 2, 37], ⟨256, true, (841/5000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [22, 25, 42, 44, 13, 7, 2], ⟨267, true, (167591/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 4,7, true⟩, [23, 26, 43, 45, 48, 6, 29], ⟨467, true, (20883/200000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [16, 26, 31, 0, 11, 3, 42], ⟨237, true, (13863/100000)⟩⟩, ⟨.polynomial 22, [11, 21], ⟨239, true, (243361/1000000)⟩⟩]
def state21 : List Endpoint := [⟨239, true, (243361/1000000)⟩, ⟨237, true, (13863/100000)⟩, ⟨467, true, (20883/200000)⟩, ⟨267, true, (167591/1000000)⟩, ⟨256, true, (841/5000)⟩, ⟨236, true, (36951/200000)⟩, ⟨279, true, (154639/1000000)⟩, ⟨125, true, (187893/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 23, [1, 43, 40], ⟨234, true, (32463/100000)⟩⟩, ⟨.polynomial 24, [6, 42, 38], ⟨123, true, (74151/200000)⟩⟩, ⟨.polynomial 25, [6, 43, 12], ⟨125, true, (375789/1000000)⟩⟩, ⟨.polynomial 26, [44, 6, 33], ⟨127, true, (353591/1000000)⟩⟩, ⟨.polynomial 32, [12, 35, 51, 42, 31], ⟨139, true, (115167/500000)⟩⟩, ⟨.polynomial 5, [2, 42, 46, 43, 28], ⟨156, true, (11459/100000)⟩⟩, ⟨.polynomial 33, [4, 52, 1, 58, 6, 54, 28], ⟨36, true, (68221/500000)⟩⟩, ⟨.polynomial 29, [45, 50, 4, 47, 5, 42, 31], ⟨147, true, (36557/250000)⟩⟩]
def state22 : List Endpoint := [⟨147, true, (36557/250000)⟩, ⟨36, true, (68221/500000)⟩, ⟨156, true, (11459/100000)⟩, ⟨139, true, (115167/500000)⟩, ⟨127, true, (353591/1000000)⟩, ⟨125, true, (375789/1000000)⟩, ⟨123, true, (74151/200000)⟩, ⟨234, true, (32463/100000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 31, [1, 56, 45], ⟨13, true, (161221/500000)⟩⟩, ⟨.polynomial 16, [13, 50, 3], ⟨125, true, (37579/100000)⟩⟩, ⟨.polynomial 20, [6, 32], ⟨279, true, (77323/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,3, false⟩, [37, 40, 57, 59, 66, 9, 11], ⟨236, true, (5777/31250)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,5, false⟩, [38, 41, 58, 60, 66, 2, 54], ⟨256, true, (168201/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [39, 42, 59, 61, 30, 9, 2], ⟨267, true, (41899/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 4,7, true⟩, [40, 43, 60, 62, 65, 6, 46], ⟨467, true, (104421/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [40, 55, 58, 16, 67, 8, 31], ⟨67, true, (106921/1000000)⟩⟩]
def state23 : List Endpoint := [⟨67, true, (106921/1000000)⟩, ⟨467, true, (104421/1000000)⟩, ⟨267, true, (41899/250000)⟩, ⟨256, true, (168201/1000000)⟩, ⟨236, true, (5777/31250)⟩, ⟨279, true, (77323/500000)⟩, ⟨125, true, (37579/100000)⟩, ⟨13, true, (161221/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [34, 44, 49, 1, 15, 4, 60], ⟨237, true, (138651/1000000)⟩⟩, ⟨.polynomial 22, [15, 39], ⟨239, true, (48701/200000)⟩⟩, ⟨.polynomial 34, [66, 2, 48], ⟨17, true, (292921/1000000)⟩⟩, ⟨.polynomial 23, [2, 62, 59], ⟨234, true, (324651/1000000)⟩⟩, ⟨.polynomial 24, [8, 61, 57], ⟨123, true, (23179/62500)⟩⟩, ⟨.polynomial 25, [8, 62, 15], ⟨125, true, (375791/1000000)⟩⟩, ⟨.polynomial 26, [63, 8, 52], ⟨127, true, (88399/250000)⟩⟩, ⟨.polynomial 35, [8, 56, 51], ⟨468, true, (290421/1000000)⟩⟩]
def state24 : List Endpoint := [⟨468, true, (290421/1000000)⟩, ⟨127, true, (88399/250000)⟩, ⟨125, true, (375791/1000000)⟩, ⟨123, true, (23179/62500)⟩, ⟨234, true, (324651/1000000)⟩, ⟨17, true, (292921/1000000)⟩, ⟨239, true, (48701/200000)⟩, ⟨237, true, (138651/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨468, true, (290421/1000000)⟩, ⟨127, true, (88399/250000)⟩, ⟨125, true, (375791/1000000)⟩, ⟨123, true, (23179/62500)⟩, ⟨234, true, (324651/1000000)⟩, ⟨17, true, (292921/1000000)⟩, ⟨239, true, (48701/200000)⟩, ⟨237, true, (138651/1000000)⟩, ⟨236, true, (5777/31250)⟩, ⟨13, true, (161221/500000)⟩, ⟨46, true, (32533/250000)⟩, ⟨468, false, (65901/100000)⟩, ⟨346, false, (722479/1000000)⟩, ⟨246, true, (59847/250000)⟩, ⟨458, false, (249/1000)⟩, ⟨129, false, (31657/55000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 12, 15, 40, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 32, [9, 22, 38, 29, 19], ⟨139, true, (115173/500000)⟩⟩, ⟨.polynomial 33, [4, 38, 0, 44, 7, 40, 16], ⟨36, true, (27297/200000)⟩⟩, ⟨.polynomial 29, [31, 36, 4, 33, 5, 28, 18], ⟨147, true, (73121/500000)⟩⟩, ⟨.polynomial 36, [7, 23, 16, 30, 11, 27, 15], ⟨278, true, (96401/1000000)⟩⟩, ⟨.polynomial 31, [2, 43, 32], ⟨13, true, (64497/200000)⟩⟩, ⟨.polynomial 37, [39, 1, 29], ⟨248, true, (282401/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,3, false⟩, [24, 27, 43, 45, 51, 9, 12], ⟨236, true, (184919/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 4,7, true⟩, [25, 28, 44, 46, 49, 4, 30], ⟨467, true, (13053/125000)⟩⟩]
def state25 : List Endpoint := [⟨467, true, (13053/125000)⟩, ⟨236, true, (184919/1000000)⟩, ⟨248, true, (282401/1000000)⟩, ⟨13, true, (64497/200000)⟩, ⟨278, true, (96401/1000000)⟩, ⟨147, true, (73121/500000)⟩, ⟨36, true, (27297/200000)⟩, ⟨139, true, (115173/500000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [25, 39, 42, 15, 51, 6, 18], ⟨67, true, (6683/62500)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [20, 29, 33, 1, 13, 2, 44], ⟨237, true, (69331/500000)⟩⟩]
def state26 : List Endpoint := [⟨237, true, (69331/500000)⟩, ⟨67, true, (6683/62500)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-64497/200000),[])]
def factor1 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-279/1000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-324651/1000000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-23179/62500),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-282401/1000000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-184919/1000000),[])]
def factor9 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-290421/1000000),[])]
def factor10 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-69331/500000),[])]
def factor13 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-292921/1000000),[])]
def factor14 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-73121/500000),[])]
def factor15 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8]), ((-6683/62500),[])]
def factor17 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-13053/125000),[])]
def factor18 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-88399/250000),[])]
def factor23 : Polynomial := [(1,[5]),(-1,[3])]
def factor24 : Polynomial := [(1,[2]),(-1,[4])]
def factor25 : Polynomial := [(1,[10]), ((-211/250),[])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
namespace CoordinateRelation32
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation32
def factor32 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation33
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation33
def factor33 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor34 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor36 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-279/1000),[])]
def factor37 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor39 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor40 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
namespace CoordinateRelation43
def terms : SignedPoly := [((249/1000),[]), (-1,[(2,3,8)])]
end CoordinateRelation43
def factor43 : Polynomial := [(-1,[2, 11]), (1,[1, 11]), ((249/1000),[])]
def factor44 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor45 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state26, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (64497/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((64497/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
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
  · have he := hb (⟨234, true, (324651/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((324651/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (23179/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((23179/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (282401/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((282401/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (184919/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((184919/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (290421/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((290421/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (69331/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((69331/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (292921/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((292921/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (73121/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((73121/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (6683/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)
    change (((6683/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (13053/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((13053/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) false hs (by decide) (by decide +kernel)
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
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (88399/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((88399/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.radial_depth.1
    have hu := hb (⟨458, false, (249/1000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (8,4,5)) ≤ (((249/1000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (8,4,5) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,4)) at hl
    rw [← signed_areaVars_index (3,8,4) true hs (by decide) (by decide +kernel)] at hl
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := p.projected_budgets.2.t4
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation33.terms (by simpa [CoordinateRelation33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.terms) hs (by decide +kernel) hr
    unfold factor33
    norm_num [CoordinateRelation33.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation43.terms (by
      have hO := p.occupied_ear 6 0 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 1) (by decide) hO
      change sarea (W 2) (W 3) (W 8) < 249/1000 at hcap
      norm_num [CoordinateRelation43.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation43.terms) hs (by decide +kernel) hr
    unfold factor43
    norm_num [CoordinateRelation43.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨26, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,6)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((2061/15625),(189817/1000000)), ((88767/500000),(222741/1000000)), ((811563/1000000),(422489/500000)), ((312781/500000),(731941/1000000)), ((167049/200000),(171443/200000)), ((711901/1000000),(730259/1000000)), ((80573/500000),(181379/1000000)), ((124923/250000),(129933/250000)), ((26633/50000),(85961/100000)), ((31579/125000),(553339/1000000)), ((972613/1000000),1), ((132029/1000000),(29801/125000)), ((12811/25000),(53441/100000)), ((124077/125000),1)]

def box0 : Box := [((31/251),(48971/125000)), ((31/251),(113343/250000)), ((136657/250000),(220/251)), ((8623/20000),(220/251)), ((23343/55000),(220/251)), ((76029/125000),(220/251)), ((31/251),(110777/200000)), ((43301/200000),(161721/250000)), ((370523/1000000),(220/251)), ((147967/1000000),(184509/250000)), ((702049/1000000),1), ((31/251),(558181/1000000)), ((370523/1000000),(31657/55000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(63571/125000)⟩, ⟨1,0,false,(48971/125000)⟩, ⟨1,5,true,(76029/125000)⟩, ⟨1,12,true,(370523/1000000)⟩, ⟨2,1,false,(506097/1000000)⟩, ⟨2,3,true,(8623/20000)⟩, ⟨3,1,false,(113343/250000)⟩, ⟨3,2,true,(136657/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsR.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(48971/125000)), ((31/251),(113343/250000)), ((136657/250000),(220/251)), ((445699/1000000),(220/251)), ((151977/250000),(220/251)), ((76029/125000),(204049/250000)), ((31/251),(110777/200000)), ((12279/50000),(161721/250000)), ((370523/1000000),(220/251)), ((147967/1000000),(184509/250000)), ((89577/125000),1), ((31/251),(554301/1000000)), ((370523/1000000),(31657/55000)), ((879949/1000000),1)]
def cutGroup1 : List Cut := [⟨4,3,true,(445699/1000000)⟩, ⟨4,11,false,(554301/1000000)⟩, ⟨5,4,true,(463523/1000000)⟩, ⟨6,10,true,(89577/125000)⟩, ⟨7,4,true,(151977/250000)⟩, ⟨7,5,false,(204049/250000)⟩, ⟨7,13,true,(879949/1000000)⟩, ⟨8,7,true,(12279/50000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(48971/125000)), ((31/251),(113343/250000)), ((136657/250000),(220/251)), ((445699/1000000),(220/251)), ((151977/250000),(220/251)), ((76029/125000),(204049/250000)), ((134259/1000000),(498829/1000000)), ((12279/50000),(585069/1000000)), ((211437/500000),(220/251)), ((24179/125000),(144561/200000)), ((89577/125000),1), ((31/251),(545151/1000000)), ((370523/1000000),(31657/55000)), ((879949/1000000),1)]
def cutGroup2 : List Cut := [⟨9,11,false,(545151/1000000)⟩, ⟨10,6,true,(134259/1000000)⟩, ⟨11,6,false,(498829/1000000)⟩, ⟨11,7,false,(585069/1000000)⟩, ⟨12,9,true,(184149/1000000)⟩, ⟨13,8,true,(211437/500000)⟩, ⟨14,9,false,(144561/200000)⟩, ⟨15,9,true,(24179/125000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(284631/1000000)), ((31/251),(113343/250000)), ((136657/250000),(220/251)), ((445699/1000000),(220/251)), ((151977/250000),(220/251)), ((76029/125000),(204049/250000)), ((134259/1000000),(228263/1000000)), ((461527/1000000),(585069/1000000)), ((211437/500000),(220/251)), ((24179/125000),(357151/500000)), ((89577/125000),1), ((31/251),(545151/1000000)), ((370523/1000000),(31657/55000)), ((879949/1000000),1)]
def cutGroup3 : List Cut := [⟨16,7,true,(64053/250000)⟩, ⟨17,9,false,(357151/500000)⟩, ⟨18,0,false,(192359/500000)⟩, ⟨18,6,false,(355459/1000000)⟩, ⟨18,7,true,(363869/1000000)⟩, ⟨19,0,false,(284631/1000000)⟩, ⟨19,6,false,(228263/1000000)⟩, ⟨19,7,true,(461527/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(284631/1000000)), ((31/251),(113343/250000)), ((151977/250000),(220/251)), ((445699/1000000),(204049/250000)), ((151977/250000),(220/251)), ((76029/125000),(204049/250000)), ((148917/1000000),(228263/1000000)), ((461527/1000000),(585069/1000000)), ((114711/250000),(220/251)), ((24179/125000),(161721/250000)), ((211/250),1), ((31/251),(545151/1000000)), ((210761/500000),(31657/55000)), ((879949/1000000),1)]
def cutGroup4 : List Cut := [⟨19,12,true,(210761/500000)⟩, ⟨20,8,true,(211521/500000)⟩, ⟨20,9,false,(161721/250000)⟩, ⟨21,6,true,(148917/1000000)⟩, ⟨22,8,true,(114711/250000)⟩, ⟨23,3,false,(204049/250000)⟩, ⟨24,2,true,(151977/250000)⟩, ⟨25,10,true,(211/250)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(284631/1000000)), ((139401/1000000),(113343/250000)), ((151977/250000),(865741/1000000)), ((445699/1000000),(197661/250000)), ((658907/1000000),(865741/1000000)), ((84217/125000),(197661/250000)), ((148917/1000000),(228263/1000000)), ((461527/1000000),(115687/200000)), ((114711/250000),(220/251)), ((24179/125000),(161721/250000)), ((211/250),1), ((31/251),(545151/1000000)), ((210761/500000),(31657/55000)), ((879949/1000000),1)]
def cutGroup5 : List Cut := [⟨26,2,false,(865741/1000000)⟩, ⟨27,4,false,(865741/1000000)⟩, ⟨28,3,false,(197661/250000)⟩, ⟨29,4,true,(658907/1000000)⟩, ⟨29,5,false,(197661/250000)⟩, ⟨30,1,true,(139401/1000000)⟩, ⟨31,5,true,(84217/125000)⟩, ⟨31,7,false,(115687/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((128039/1000000),(284631/1000000)), ((28071/200000),(99169/250000)), ((658907/1000000),(865741/1000000)), ((540997/1000000),(197661/250000)), ((658907/1000000),(865741/1000000)), ((84217/125000),(197661/250000)), ((148917/1000000),(228263/1000000)), ((461527/1000000),(115687/200000)), ((114711/250000),(220/251)), ((24179/125000),(161721/250000)), ((211/250),1), ((128207/1000000),(127911/250000)), ((210761/500000),(31657/55000)), ((879949/1000000),1)]
def cutGroup6 : List Cut := [⟨32,1,false,(6424/15625)⟩, ⟨32,3,true,(540997/1000000)⟩, ⟨33,2,true,(658907/1000000)⟩, ⟨34,0,true,(128039/1000000)⟩, ⟨35,1,true,(28071/200000)⟩, ⟨36,11,false,(127911/250000)⟩, ⟨37,11,true,(128207/1000000)⟩, ⟨3,1,false,(99169/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((128039/1000000),(284631/1000000)), ((28071/200000),(99169/250000)), ((658907/1000000),(85961/100000)), ((540997/1000000),(197661/250000)), ((706567/1000000),(865741/1000000)), ((172273/250000),(197661/250000)), ((148917/1000000),(228263/1000000)), ((461527/1000000),(272743/500000)), ((114711/250000),(85961/100000)), ((24179/125000),(161721/250000)), ((211/250),1), ((128207/1000000),(7022/15625)), ((210761/500000),(31657/55000)), ((940013/1000000),1)]
def cutGroup7 : List Cut := [⟨4,11,false,(57767/125000)⟩, ⟨6,2,false,(85961/100000)⟩, ⟨7,4,true,(706567/1000000)⟩, ⟨7,13,true,(940013/1000000)⟩, ⟨9,11,false,(7022/15625)⟩, ⟨11,5,true,(172273/250000)⟩, ⟨11,7,false,(272743/500000)⟩, ⟨38,8,false,(85961/100000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((128039/1000000),(189817/1000000)), ((28071/200000),(99169/250000)), ((658907/1000000),(85961/100000)), ((540997/1000000),(197661/250000)), ((706567/1000000),(865741/1000000)), ((172273/250000),(197661/250000)), ((148917/1000000),(181379/1000000)), ((124923/250000),(272743/500000)), ((114711/250000),(85961/100000)), ((31579/125000),(125321/200000)), ((211/250),1), ((128207/1000000),(7022/15625)), ((210761/500000),(31657/55000)), ((940013/1000000),1)]
def cutGroup8 : List Cut := [⟨14,9,false,(322201/500000)⟩, ⟨15,9,true,(55279/250000)⟩, ⟨39,9,true,(31579/125000)⟩, ⟨17,9,false,(627509/1000000)⟩, ⟨40,9,false,(125321/200000)⟩, ⟨19,0,false,(189817/1000000)⟩, ⟨19,6,false,(181379/1000000)⟩, ⟨19,7,true,(124923/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((1293/10000),(189817/1000000)), ((28071/200000),(222741/1000000)), ((706567/1000000),(85961/100000)), ((540997/1000000),(197661/250000)), ((706567/1000000),(85961/100000)), ((172273/250000),(197661/250000)), ((80573/500000),(181379/1000000)), ((124923/250000),(272743/500000)), ((26633/50000),(85961/100000)), ((31579/125000),(553339/1000000)), ((211/250),1), ((128207/1000000),(7022/15625)), ((12811/25000),(31657/55000)), ((940013/1000000),1)]
def cutGroup9 : List Cut := [⟨19,12,true,(12811/25000)⟩, ⟨20,8,true,(26633/50000)⟩, ⟨20,9,false,(553339/1000000)⟩, ⟨21,1,false,(222741/1000000)⟩, ⟨21,6,true,(80573/500000)⟩, ⟨24,2,true,(706567/1000000)⟩, ⟨24,4,false,(85961/100000)⟩, ⟨41,0,true,(1293/10000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((1293/10000),(189817/1000000)), ((28071/200000),(222741/1000000)), ((706567/1000000),(429689/500000)), ((540997/1000000),(731941/1000000)), ((811563/1000000),(429689/500000)), ((172273/250000),(731941/1000000)), ((80573/500000),(181379/1000000)), ((124923/250000),(272743/500000)), ((26633/50000),(85961/100000)), ((31579/125000),(553339/1000000)), ((211/250),1), ((1293/10000),(7022/15625)), ((12811/25000),(112051/200000)), ((940013/1000000),1)]
def cutGroup10 : List Cut := [⟨42,11,true,(1293/10000)⟩, ⟨26,2,false,(429689/500000)⟩, ⟨27,4,false,(429689/500000)⟩, ⟨28,3,false,(731941/1000000)⟩, ⟨28,4,true,(715053/1000000)⟩, ⟨29,4,true,(811563/1000000)⟩, ⟨29,5,false,(731941/1000000)⟩, ⟨29,12,false,(112051/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((2061/15625),(189817/1000000)), ((15499/100000),(222741/1000000)), ((811563/1000000),(429689/500000)), ((276217/500000),(731941/1000000)), ((811563/1000000),(429689/500000)), ((711901/1000000),(731941/1000000)), ((80573/500000),(181379/1000000)), ((124923/250000),(129933/250000)), ((26633/50000),(85961/100000)), ((31579/125000),(553339/1000000)), ((211/250),1), ((1293/10000),(422879/1000000)), ((12811/25000),(112051/200000)), ((940013/1000000),1)]
def cutGroup11 : List Cut := [⟨30,1,true,(1929/12500)⟩, ⟨31,5,true,(711901/1000000)⟩, ⟨31,7,false,(129933/250000)⟩, ⟨32,3,true,(276217/500000)⟩, ⟨33,2,true,(811563/1000000)⟩, ⟨43,11,false,(422879/1000000)⟩, ⟨34,0,true,(2061/15625)⟩, ⟨35,1,true,(15499/100000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((2061/15625),(189817/1000000)), ((15499/100000),(222741/1000000)), ((811563/1000000),(422489/500000)), ((312781/500000),(731941/1000000)), ((167049/200000),(171443/200000)), ((711901/1000000),(731941/1000000)), ((80573/500000),(181379/1000000)), ((124923/250000),(129933/250000)), ((26633/50000),(85961/100000)), ((31579/125000),(553339/1000000)), ((972613/1000000),1), ((132029/1000000),(29801/125000)), ((12811/25000),(112051/200000)), ((940013/1000000),1)]
def cutGroup12 : List Cut := [⟨37,11,true,(132029/1000000)⟩, ⟨4,11,false,(397743/1000000)⟩, ⟨6,2,false,(422489/500000)⟩, ⟨6,3,true,(312781/500000)⟩, ⟨6,10,true,(972613/1000000)⟩, ⟨6,11,false,(29801/125000)⟩, ⟨44,4,false,(171443/200000)⟩, ⟨7,4,true,(167049/200000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨7,5,false,(730259/1000000)⟩, ⟨7,12,false,(53441/100000)⟩, ⟨7,13,true,(124077/125000)⟩, ⟨45,1,true,(88767/500000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state26, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state26, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor11.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor11 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBHP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  exact coordinate_false p hbox hs hstate26


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hBEQ hBHP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmmmm
