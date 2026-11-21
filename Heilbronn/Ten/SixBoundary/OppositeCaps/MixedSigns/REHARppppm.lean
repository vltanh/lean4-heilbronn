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

/-! The scalar contradiction of the HA/RE route Rppppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rppppm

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

def facts : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (9,2,7) true, Bracket.fact (5,0,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,4,2) false, Bracket.fact (6,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,8,5) true, Bracket.fact (7,2,1) false, Bracket.fact (3,7,5) false, Bracket.fact (7,0,3) true, Bracket.fact (2,7,4) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (2,5,7) true, Bracket.fact (2,1,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,9) true :: Bracket.fact (2,5,7) true :: Bracket.fact (2,1,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, base_holds p hc⟩⟩⟩⟩⟩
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
  let tb11 := (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: (Bracket.fact (2,6,8) false) :: tb3
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩]) ht3 (by rfl)
  let tb17 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,4,2) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,1) true) :: tb11
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 3, .hull 4, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (5,0,7) true) := by
    apply Bracket.fact_intro (5,0,7) true
    exact p.entry_cap_outside (k := 5) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb18 := (Bracket.fact (5,0,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb19 := (Bracket.fact (9,2,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (0,7,9) true) :=
    Plucker.infer_sound (p := ⟨0,2,5,7,9⟩) ht19
      (by decide : Plucker.infer ⟨0,2,5,7,9⟩ tb19 = some (Bracket.fact (0,7,9) true))
  let tb20 := (Bracket.fact (0,7,9) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨145, false, (141208199/251000000)⟩, ⟨346, false, (11653351101/15750250000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨46, false, (84237837781/173252750000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨128, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (279/1000)⟩, ⟨14, true, (347/500)⟩, ⟨45, true, (279/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((141208199/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,6) true (11653351101/15750250000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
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
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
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
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,1,7⟩
def clause : Clause := [[(-1,[245, 127]), (-1,[124, 257]), (1,[247, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,3,6,8⟩
def clause : Clause := [[(-1,[34, 468]), (-1,[46, 348]), (1,[48, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,1,6,7⟩
def clause : Clause := [[(-1,[14, 467]), (1,[46, 147]), (-1,[47, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,3,4,6⟩
def clause : Clause := [[(1,[13, 146]), (-1,[14, 136]), (-1,[16, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (-1,[136, 149]), (1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨6,0,4,1,7⟩
def clause : Clause := [[(-1,[46, 167]), (-1,[16, 467]), (1,[67, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(-1,[247, 167]), (-1,[127, 467]), (1,[267, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 4 2 1 6 8
def clause : Clause := [[(-1,[126, 48]), (-1,[168, 24]), (1,[268, 14]), (-1,[128, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (1,[469, 13]), (-1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 6 7 0 4 1 9
def clause : Clause := [[(1,[14, 679]), (-1,[149, 67]), (-1,[19, 467]), (-1,[49, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 6 7 2 4 5 1
def clause : Clause := [[(-1,[245, 167]), (-1,[145, 267]), (-1,[125, 467]), (1,[124, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(1,[46]), (-1,[67]), (-1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.supportPent (4,8,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,4,9)]), (-1,[(4,6,7)]), (-1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,5,1)]), (-1,[(5,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨1,2,5,6,7⟩
def clause : Clause := [[(-1,[125, 167]), (-1,[126, 157]), (1,[127, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(-1,[246, 167]), (-1,[126, 467]), (1,[267, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.supportPent (4,8,2,0,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [[(1,[27, 157]), (-1,[57, 127]), (-1,[17, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 2 1 0 3 4 6
def clause : Clause := [[(-1,[34, 126]), (-1,[346, 12]), (-1,[46, 123]), (1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(-1,[46, 128]), (-1,[468, 12]), (1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C29.terms (by
      have hS := p.triangle_spread (i := 0) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 0) (W 4) (W 9) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C29.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C30.terms (by
      have hS := p.triangle_spread (i := 1) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 5) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,2,0,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 48, 42], ⟨146, false, (380989/1000000)⟩⟩, ⟨.polynomial 1, [10, 48, 42], ⟨147, false, (380989/1000000)⟩⟩, ⟨.polynomial 2, [51, 41, 50, 42, 9], ⟨16, true, (107811/1000000)⟩⟩, ⟨.polynomial 3, [41, 37, 40, 38, 5], ⟨234, true, (108087/1000000)⟩⟩, ⟨.polynomial 4, [40, 34, 39, 36, 7], ⟨247, true, (26061/200000)⟩⟩, ⟨.polynomial 5, [56, 22, 53, 31, 6], ⟨48, true, (141743/1000000)⟩⟩, ⟨.polynomial 6, [55, 24, 53, 25, 14], ⟨147, true, (37633/250000)⟩⟩, ⟨.polynomial 7, [56, 31, 4, 34, 17], ⟨146, true, (33849/200000)⟩⟩]
def state0 : List Endpoint := [⟨146, true, (33849/200000)⟩, ⟨147, true, (37633/250000)⟩, ⟨48, true, (141743/1000000)⟩, ⟨247, true, (26061/200000)⟩, ⟨234, true, (108087/1000000)⟩, ⟨16, true, (107811/1000000)⟩, ⟨147, false, (380989/1000000)⟩, ⟨146, false, (380989/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [57, 24, 48, 30, 14], ⟨149, true, (23039/200000)⟩⟩, ⟨.polynomial 9, [42, 33, 40, 34, 14], ⟨156, true, (159429/1000000)⟩⟩, ⟨.polynomial 10, [37, 23, 34, 1, 9], ⟨139, true, (134893/1000000)⟩⟩, ⟨.polynomial 11, [59, 26, 8, 29, 10], ⟨67, true, (94421/1000000)⟩⟩, ⟨.polynomial 12, [7, 27, 42, 30, 10], ⟨267, true, (99911/1000000)⟩⟩, ⟨.polynomial 13, [51, 61, 37, 67, 44, 64, 22], ⟨236, true, (158159/1000000)⟩⟩, ⟨.polynomial 14, [45, 8, 28, 68, 43, 62, 23], ⟨268, true, (70363/500000)⟩⟩, ⟨.polynomial 15, [63, 4, 54, 42, 61, 39, 25], ⟨469, true, (216453/1000000)⟩⟩]
def state1 : List Endpoint := [⟨469, true, (216453/1000000)⟩, ⟨268, true, (70363/500000)⟩, ⟨236, true, (158159/1000000)⟩, ⟨267, true, (99911/1000000)⟩, ⟨67, true, (94421/1000000)⟩, ⟨139, true, (134893/1000000)⟩, ⟨156, true, (159429/1000000)⟩, ⟨149, true, (23039/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [61, 5, 55, 41, 59, 40, 26], ⟨569, true, (119959/1000000)⟩⟩, ⟨.polynomial 17, [8, 5, 57, 35, 63, 32, 26], ⟨679, true, (22329/200000)⟩⟩, ⟨.polynomial 18, [54, 33, 40, 5, 51, 36, 22], ⟨567, true, (52381/500000)⟩⟩, ⟨.polynomial 19, [28, 16, 11], ⟨46, false, (475933/1000000)⟩⟩, ⟨.polynomial 20, [29, 67, 13], ⟨17, false, (509457/1000000)⟩⟩, ⟨.polynomial 21, [68, 9, 39], ⟨46, true, (280421/1000000)⟩⟩, ⟨.polynomial 22, [67, 61, 5], ⟨59, true, (305959/1000000)⟩⟩, ⟨.polynomial 23, [9, 54, 47], ⟨123, true, (344159/1000000)⟩⟩]
def state2 : List Endpoint := [⟨123, true, (344159/1000000)⟩, ⟨59, true, (305959/1000000)⟩, ⟨46, true, (280421/1000000)⟩, ⟨17, false, (509457/1000000)⟩, ⟨46, false, (475933/1000000)⟩, ⟨567, true, (52381/500000)⟩, ⟨679, true, (22329/200000)⟩, ⟨569, true, (119959/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [28, 55, 16], ⟨246, false, (2457/4000)⟩⟩, ⟨.polynomial 25, [20, 12, 43], ⟨246, true, (20201/62500)⟩⟩, ⟨.polynomial 26, [57, 13, 41], ⟨127, true, (285911/1000000)⟩⟩, ⟨.polynomial 27, [58, 12, 41], ⟨128, true, (163363/500000)⟩⟩, ⟨.polynomial 28, [45, 3], ⟨248, true, (111477/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [38, 21, 26, 7, 84, 25, 5], ⟨236, true, (94347/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [39, 22, 27, 8, 82, 1, 2], ⟨268, true, (182687/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [40, 23, 28, 9, 8, 51, 47], ⟨569, true, (28173/200000)⟩⟩]
def state3 : List Endpoint := [⟨569, true, (28173/200000)⟩, ⟨268, true, (182687/1000000)⟩, ⟨236, true, (94347/500000)⟩, ⟨248, true, (111477/1000000)⟩, ⟨128, true, (163363/500000)⟩, ⟨127, true, (285911/1000000)⟩, ⟨246, true, (20201/62500)⟩, ⟨246, false, (2457/4000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,4,6), 7, 4,9, false⟩, [12, 50, 20, 79, 78, 16], ⟨479, true, (177907/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 5,9, false⟩, [13, 51, 21, 80, 10, 53, 1], ⟨579, true, (71983/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,1, true⟩, [41, 18, 73, 12, 83, 74], ⟨16, true, (1687/15625)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,9, false⟩, [14, 50, 23, 0, 81, 26, 2], ⟨469, true, (7317/31250)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [15, 51, 24, 1, 13, 52, 2], ⟨569, true, (35669/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [42, 61, 68, 7, 33, 41], ⟨246, false, (76781/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [42, 30, 69, 12, 74, 41], ⟨256, false, (571157/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [1, 57, 26, 34, 72, 61, 29], ⟨157, true, (108751/500000)⟩⟩]
def state4 : List Endpoint := [⟨157, true, (108751/500000)⟩, ⟨256, false, (571157/1000000)⟩, ⟨246, false, (76781/125000)⟩, ⟨569, true, (35669/250000)⟩, ⟨469, true, (7317/31250)⟩, ⟨16, true, (1687/15625)⟩, ⟨579, true, (71983/500000)⟩, ⟨479, true, (177907/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨157, true, (108751/500000)⟩, ⟨256, false, (571157/1000000)⟩, ⟨569, true, (35669/250000)⟩, ⟨469, true, (7317/31250)⟩, ⟨16, true, (1687/15625)⟩, ⟨268, true, (182687/1000000)⟩, ⟨236, true, (94347/500000)⟩, ⟨248, true, (111477/1000000)⟩, ⟨127, true, (285911/1000000)⟩, ⟨46, true, (280421/1000000)⟩, ⟨567, true, (52381/500000)⟩, ⟨679, true, (22329/200000)⟩, ⟨267, true, (99911/1000000)⟩, ⟨149, true, (23039/200000)⟩, ⟨146, true, (33849/200000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨45, true, (279/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 3, 4, 5, 9, 10, 11, 13, 18, 21, 22, 27, 31, 32, 40, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 66, 67, 68, 71, 72, 75, 76, 77, 79, 80, 84, 85, 87, 89, 90, 91, 92, 93, 94, 95] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [17, 0, 8, 40, 42, 41], ⟨247, true, (32907/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [18, 1, 9, 41, 18], ⟨127, false, (132207/250000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [3, 12, 14, 42, 9, 34, 31], ⟨478, true, (63337/500000)⟩⟩, ⟨.polynomial 29, [33, 14], ⟨49, true, (142299/200000)⟩⟩, ⟨.polynomial 30, [14, 31], ⟨125, true, (176153/250000)⟩⟩, ⟨.polynomial 0, [27, 9, 19], ⟨46, false, (7434/15625)⟩⟩, ⟨.polynomial 0, [28, 15, 10], ⟨146, false, (1823/5000)⟩⟩, ⟨.polynomial 31, [54, 51, 9], ⟨59, true, (82169/250000)⟩⟩]
def state5 : List Endpoint := [⟨59, true, (82169/250000)⟩, ⟨146, false, (1823/5000)⟩, ⟨46, false, (7434/15625)⟩, ⟨125, true, (176153/250000)⟩, ⟨49, true, (142299/200000)⟩, ⟨478, true, (63337/500000)⟩, ⟨127, false, (132207/250000)⟩, ⟨247, true, (32907/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 32, [14, 47, 43], ⟨123, true, (187347/500000)⟩⟩, ⟨.polynomial 33, [8, 21, 39], ⟨246, true, (324539/1000000)⟩⟩, ⟨.polynomial 34, [49, 15, 36], ⟨128, true, (368687/1000000)⟩⟩, ⟨.polynomial 35, [41, 8, 36], ⟨468, true, (156337/500000)⟩⟩, ⟨.polynomial 3, [3, 19, 55, 53, 28], ⟨234, true, (126987/1000000)⟩⟩, ⟨.polynomial 6, [62, 43, 61, 27, 7], ⟨147, true, (84369/500000)⟩⟩, ⟨.polynomial 7, [63, 49, 18, 51, 37], ⟨146, true, (169349/1000000)⟩⟩, ⟨.polynomial 36, [10, 42, 54, 15, 13], ⟨156, true, (162163/1000000)⟩⟩]
def state6 : List Endpoint := [⟨156, true, (162163/1000000)⟩, ⟨146, true, (169349/1000000)⟩, ⟨147, true, (84369/500000)⟩, ⟨234, true, (126987/1000000)⟩, ⟨468, true, (156337/500000)⟩, ⟨128, true, (368687/1000000)⟩, ⟨246, true, (324539/1000000)⟩, ⟨123, true, (187347/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 11, [25, 43, 20, 46, 9], ⟨67, true, (99067/1000000)⟩⟩, ⟨.polynomial 37, [7, 44, 56, 47, 10], ⟨267, true, (106503/1000000)⟩⟩, ⟨.polynomial 13, [9, 27, 53, 72, 57, 69, 40], ⟨236, true, (194323/1000000)⟩⟩, ⟨.polynomial 17, [32, 2, 64, 49, 15, 46, 41], ⟨679, true, (114517/1000000)⟩⟩, ⟨.polynomial 18, [62, 47, 53, 2, 15, 50, 38], ⟨567, true, (106817/1000000)⟩⟩, ⟨.polynomial 19, [43, 25, 6], ⟨46, false, (59459/125000)⟩⟩, ⟨.polynomial 20, [44, 70, 8], ⟨17, false, (491251/1000000)⟩⟩, ⟨.polynomial 21, [71, 6, 53], ⟨46, true, (285067/1000000)⟩⟩]
def state7 : List Endpoint := [⟨46, true, (285067/1000000)⟩, ⟨17, false, (491251/1000000)⟩, ⟨46, false, (59459/125000)⟩, ⟨567, true, (106817/1000000)⟩, ⟨679, true, (114517/1000000)⟩, ⟨236, true, (194323/1000000)⟩, ⟨267, true, (106503/1000000)⟩, ⟨67, true, (99067/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 23, [5, 63, 59], ⟨123, true, (380323/1000000)⟩⟩, ⟨.polynomial 24, [43, 64, 10], ⟨246, false, (307073/500000)⟩⟩, ⟨.polynomial 25, [25, 8, 56], ⟨246, true, (331131/1000000)⟩⟩, ⟨.polynomial 26, [66, 9, 54], ⟨127, true, (292503/1000000)⟩⟩, ⟨.polynomial 28, [16, 2], ⟨248, true, (124963/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [51, 14, 33, 5, 84, 16, 4], ⟨236, true, (25831/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [52, 15, 34, 6, 82, 1, 19], ⟨268, true, (6311/31250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [53, 16, 35, 7, 23, 62, 59], ⟨569, true, (36501/250000)⟩⟩]
def state8 : List Endpoint := [⟨569, true, (36501/250000)⟩, ⟨268, true, (6311/31250)⟩, ⟨236, true, (25831/125000)⟩, ⟨248, true, (124963/1000000)⟩, ⟨127, true, (292503/1000000)⟩, ⟨246, true, (331131/1000000)⟩, ⟨246, false, (307073/500000)⟩, ⟨123, true, (380323/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,4,6), 7, 4,9, false⟩, [10, 62, 15, 80, 28, 35], ⟨479, true, (46221/250000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 5,9, false⟩, [11, 63, 16, 81, 25, 64, 1], ⟨579, true, (467/3125)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,1, true⟩, [55, 37, 78, 10, 83, 79], ⟨16, true, (108483/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,9, false⟩, [12, 62, 18, 0, 31, 48, 2], ⟨469, true, (243471/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [13, 63, 19, 1, 28, 64, 2], ⟨569, true, (469/3125)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [56, 72, 76, 7, 24, 55], ⟨246, false, (122317/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [56, 23, 77, 11, 80, 55], ⟨256, false, (571057/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [1, 69, 21, 38, 34, 72, 23], ⟨157, true, (220191/1000000)⟩⟩]
def state9 : List Endpoint := [⟨157, true, (220191/1000000)⟩, ⟨256, false, (571057/1000000)⟩, ⟨246, false, (122317/200000)⟩, ⟨569, true, (469/3125)⟩, ⟨469, true, (243471/1000000)⟩, ⟨16, true, (108483/1000000)⟩, ⟨579, true, (467/3125)⟩, ⟨479, true, (46221/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨157, true, (220191/1000000)⟩, ⟨256, false, (571057/1000000)⟩, ⟨246, false, (122317/200000)⟩, ⟨569, true, (469/3125)⟩, ⟨469, true, (243471/1000000)⟩, ⟨16, true, (108483/1000000)⟩, ⟨268, true, (6311/31250)⟩, ⟨236, true, (25831/125000)⟩, ⟨248, true, (124963/1000000)⟩, ⟨127, true, (292503/1000000)⟩, ⟨46, true, (285067/1000000)⟩, ⟨567, true, (106817/1000000)⟩, ⟨679, true, (114517/1000000)⟩, ⟨267, true, (106503/1000000)⟩, ⟨146, true, (169349/1000000)⟩, ⟨234, true, (126987/1000000)⟩, ⟨468, true, (156337/500000)⟩, ⟨149, true, (23039/200000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨45, true, (279/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 16, 19, 20, 22, 25, 27, 28, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [20, 0, 9, 42, 44, 43], ⟨247, true, (13289/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [21, 1, 10, 43, 21], ⟨127, false, (526139/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [22, 2, 11, 44, 17, 42, 41], ⟨347, true, (159201/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [4, 14, 16, 45, 11, 37, 19], ⟨478, true, (134753/1000000)⟩⟩, ⟨.polynomial 29, [36, 16], ⟨49, true, (714367/1000000)⟩⟩, ⟨.polynomial 30, [16, 35], ⟨125, true, (706667/1000000)⟩⟩, ⟨.polynomial 0, [31, 11, 20], ⟨46, false, (475157/1000000)⟩⟩, ⟨.polynomial 0, [32, 17, 12], ⟨146, false, (359439/1000000)⟩⟩]
def state10 : List Endpoint := [⟨146, false, (359439/1000000)⟩, ⟨46, false, (475157/1000000)⟩, ⟨125, true, (706667/1000000)⟩, ⟨49, true, (714367/1000000)⟩, ⟨478, true, (134753/1000000)⟩, ⟨347, true, (159201/1000000)⟩, ⟨127, false, (526139/1000000)⟩, ⟨247, true, (13289/100000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 31, [57, 54, 11], ⟨59, true, (4201/12500)⟩⟩, ⟨.polynomial 32, [16, 50, 46], ⟨123, true, (49081/125000)⟩⟩, ⟨.polynomial 33, [9, 23, 42], ⟨246, true, (332393/1000000)⟩⟩, ⟨.polynomial 34, [52, 17, 40], ⟨128, true, (24247/62500)⟩⟩, ⟨.polynomial 38, [9, 48, 44], ⟨346, true, (345201/1000000)⟩⟩, ⟨.polynomial 35, [45, 9, 41], ⟨468, true, (320753/1000000)⟩⟩, ⟨.polynomial 3, [4, 22, 59, 57, 33], ⟨234, true, (135703/1000000)⟩⟩, ⟨.polynomial 6, [66, 47, 65, 29, 8], ⟨147, true, (84489/500000)⟩⟩]
def state11 : List Endpoint := [⟨147, true, (84489/500000)⟩, ⟨234, true, (135703/1000000)⟩, ⟨468, true, (320753/1000000)⟩, ⟨346, true, (345201/1000000)⟩, ⟨128, true, (24247/62500)⟩, ⟨246, true, (332393/1000000)⟩, ⟨123, true, (49081/125000)⟩, ⟨59, true, (4201/12500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 7, [67, 53, 21, 55, 42], ⟨146, true, (169691/1000000)⟩⟩, ⟨.polynomial 36, [11, 47, 58, 17, 15], ⟨156, true, (16383/100000)⟩⟩, ⟨.polynomial 11, [28, 48, 23, 50, 10], ⟨67, true, (4073/40000)⟩⟩, ⟨.polynomial 37, [8, 49, 60, 51, 11], ⟨267, true, (6879/62500)⟩⟩, ⟨.polynomial 17, [37, 1, 67, 52, 15, 50, 45], ⟨679, true, (115293/1000000)⟩⟩, ⟨.polynomial 18, [65, 51, 56, 1, 15, 53, 42], ⟨567, true, (107537/1000000)⟩⟩, ⟨.polynomial 19, [47, 27, 5], ⟨46, false, (94963/200000)⟩⟩, ⟨.polynomial 20, [48, 73, 7], ⟨17, false, (491011/1000000)⟩⟩]
def state12 : List Endpoint := [⟨17, false, (491011/1000000)⟩, ⟨46, false, (94963/200000)⟩, ⟨567, true, (107537/1000000)⟩, ⟨679, true, (115293/1000000)⟩, ⟨267, true, (6879/62500)⟩, ⟨67, true, (4073/40000)⟩, ⟨156, true, (16383/100000)⟩, ⟨146, true, (169691/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 21, [74, 5, 56], ⟨46, true, (11513/40000)⟩⟩, ⟨.polynomial 25, [24, 5, 57], ⟨246, true, (167977/500000)⟩⟩, ⟨.polynomial 26, [67, 6, 56], ⟨127, true, (4626/15625)⟩⟩, ⟨.polynomial 28, [13, 29], ⟨248, true, (25799/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [53, 11, 33, 3, 84, 13, 18], ⟨236, true, (21369/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [54, 12, 34, 4, 83, 1, 17], ⟨268, true, (210929/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,9, false⟩, [7, 62, 11, 80, 25, 34], ⟨479, true, (187607/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 5,9, false⟩, [8, 63, 12, 81, 22, 64, 34], ⟨579, true, (151791/1000000)⟩⟩]
def state13 : List Endpoint := [⟨579, true, (151791/1000000)⟩, ⟨479, true, (187607/1000000)⟩, ⟨268, true, (210929/1000000)⟩, ⟨236, true, (21369/100000)⟩, ⟨248, true, (25799/200000)⟩, ⟨127, true, (4626/15625)⟩, ⟨246, true, (167977/500000)⟩, ⟨46, true, (11513/40000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 0,1, true⟩, [56, 36, 78, 7, 83, 79], ⟨16, true, (27197/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,9, false⟩, [9, 63, 14, 0, 28, 50, 2], ⟨469, true, (61181/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [10, 64, 15, 1, 25, 65, 2], ⟨569, true, (76033/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [57, 72, 76, 6, 20, 56], ⟨246, false, (610357/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [57, 19, 77, 10, 80, 56], ⟨256, false, (57073/100000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [1, 69, 17, 36, 31, 72, 19], ⟨157, true, (221141/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [58, 0, 11, 80, 82, 81], ⟨247, true, (133571/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [59, 1, 12, 81, 59], ⟨127, false, (525189/1000000)⟩⟩]
def state14 : List Endpoint := [⟨127, false, (525189/1000000)⟩, ⟨247, true, (133571/1000000)⟩, ⟨157, true, (221141/1000000)⟩, ⟨256, false, (57073/100000)⟩, ⟨246, false, (610357/1000000)⟩, ⟨569, true, (76033/500000)⟩, ⟨469, true, (61181/250000)⟩, ⟨16, true, (27197/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨127, false, (525189/1000000)⟩, ⟨247, true, (133571/1000000)⟩, ⟨157, true, (221141/1000000)⟩, ⟨256, false, (57073/100000)⟩, ⟨246, false, (610357/1000000)⟩, ⟨569, true, (76033/500000)⟩, ⟨469, true, (61181/250000)⟩, ⟨16, true, (27197/250000)⟩, ⟨268, true, (210929/1000000)⟩, ⟨236, true, (21369/100000)⟩, ⟨248, true, (25799/200000)⟩, ⟨46, true, (11513/40000)⟩, ⟨567, true, (107537/1000000)⟩, ⟨679, true, (115293/1000000)⟩, ⟨267, true, (6879/62500)⟩, ⟨146, true, (169691/1000000)⟩, ⟨234, true, (135703/1000000)⟩, ⟨468, true, (320753/1000000)⟩, ⟨346, true, (345201/1000000)⟩, ⟨149, true, (23039/200000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨45, true, (279/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 15, 18, 19, 20, 23, 25, 26, 27, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,5,6), 7, 3,4, false⟩, [3, 12, 14, 44, 16, 42, 18], ⟨347, true, (161929/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [4, 13, 15, 45, 11, 37, 18], ⟨478, true, (68447/500000)⟩⟩, ⟨.polynomial 29, [36, 15], ⟨49, true, (715143/1000000)⟩⟩, ⟨.polynomial 30, [15, 35], ⟨125, true, (707387/1000000)⟩⟩, ⟨.polynomial 0, [31, 11, 19], ⟨46, false, (47451/100000)⟩⟩, ⟨.polynomial 0, [32, 16, 12], ⟨146, false, (44547/125000)⟩⟩, ⟨.polynomial 31, [57, 54, 11], ⟨59, true, (169033/500000)⟩⟩, ⟨.polynomial 32, [16, 50, 46], ⟨123, true, (39969/100000)⟩⟩]
def state15 : List Endpoint := [⟨123, true, (39969/100000)⟩, ⟨59, true, (169033/500000)⟩, ⟨146, false, (44547/125000)⟩, ⟨46, false, (47451/100000)⟩, ⟨125, true, (707387/1000000)⟩, ⟨49, true, (715143/1000000)⟩, ⟨478, true, (68447/500000)⟩, ⟨347, true, (161929/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 33, [9, 22, 42], ⟨246, true, (67327/200000)⟩⟩, ⟨.polynomial 34, [52, 17, 40], ⟨128, true, (396929/1000000)⟩⟩, ⟨.polynomial 38, [9, 48, 44], ⟨346, true, (347929/1000000)⟩⟩, ⟨.polynomial 35, [45, 9, 41], ⟨468, true, (161447/500000)⟩⟩, ⟨.polynomial 3, [4, 22, 59, 57, 33], ⟨234, true, (138679/1000000)⟩⟩, ⟨.polynomial 6, [66, 47, 65, 28, 8], ⟨147, true, (42319/250000)⟩⟩, ⟨.polynomial 7, [67, 53, 21, 55, 42], ⟨146, true, (169893/1000000)⟩⟩, ⟨.polynomial 36, [11, 47, 58, 17, 15], ⟨156, true, (82211/500000)⟩⟩]
def state16 : List Endpoint := [⟨156, true, (82211/500000)⟩, ⟨146, true, (169893/1000000)⟩, ⟨147, true, (42319/250000)⟩, ⟨234, true, (138679/1000000)⟩, ⟨468, true, (161447/500000)⟩, ⟨346, true, (347929/1000000)⟩, ⟨128, true, (396929/1000000)⟩, ⟨246, true, (67327/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 11, [27, 48, 23, 50, 10], ⟨67, true, (207/2000)⟩⟩, ⟨.polynomial 37, [8, 49, 60, 51, 11], ⟨267, true, (112117/1000000)⟩⟩, ⟨.polynomial 17, [37, 1, 67, 52, 15, 50, 45], ⟨679, true, (23129/200000)⟩⟩, ⟨.polynomial 18, [65, 51, 56, 1, 15, 53, 42], ⟨567, true, (107903/1000000)⟩⟩, ⟨.polynomial 19, [47, 27, 5], ⟨46, false, (118577/250000)⟩⟩, ⟨.polynomial 20, [48, 73, 7], ⟨17, false, (490713/1000000)⟩⟩, ⟨.polynomial 21, [74, 5, 56], ⟨46, true, (579/2000)⟩⟩, ⟨.polynomial 25, [24, 5, 57], ⟨246, true, (5292/15625)⟩⟩]
def state17 : List Endpoint := [⟨246, true, (5292/15625)⟩, ⟨46, true, (579/2000)⟩, ⟨17, false, (490713/1000000)⟩, ⟨46, false, (118577/250000)⟩, ⟨567, true, (107903/1000000)⟩, ⟨679, true, (23129/200000)⟩, ⟨267, true, (112117/1000000)⟩, ⟨67, true, (207/2000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 26, [67, 6, 56], ⟨127, true, (298117/1000000)⟩⟩, ⟨.polynomial 28, [13, 29], ⟨248, true, (32561/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [53, 11, 33, 3, 84, 13, 18], ⟨236, true, (27189/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [54, 12, 34, 4, 83, 1, 17], ⟨268, true, (215231/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,9, false⟩, [7, 62, 11, 80, 25, 34], ⟨479, true, (94103/500000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 5,9, false⟩, [8, 63, 12, 81, 22, 64, 34], ⟨579, true, (19079/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,1, true⟩, [56, 36, 78, 7, 83, 79], ⟨16, true, (54487/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,9, false⟩, [9, 63, 14, 0, 28, 50, 2], ⟨469, true, (24511/100000)⟩⟩]
def state18 : List Endpoint := [⟨469, true, (24511/100000)⟩, ⟨16, true, (54487/500000)⟩, ⟨579, true, (19079/125000)⟩, ⟨479, true, (94103/500000)⟩, ⟨268, true, (215231/1000000)⟩, ⟨236, true, (27189/125000)⟩, ⟨248, true, (32561/250000)⟩, ⟨127, true, (298117/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [10, 64, 15, 1, 25, 65, 2], ⟨569, true, (152687/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [57, 72, 76, 6, 20, 56], ⟨246, false, (609937/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [57, 19, 77, 10, 80, 56], ⟨256, false, (71317/125000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [1, 69, 17, 36, 31, 72, 19], ⟨157, true, (221493/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [58, 0, 11, 80, 82, 81], ⟨247, true, (33491/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [59, 1, 12, 81, 59], ⟨127, false, (524837/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 3,4, false⟩, [3, 18, 20, 82, 25, 80, 27], ⟨347, true, (162957/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [4, 19, 21, 83, 13, 75, 27], ⟨478, true, (137517/1000000)⟩⟩]
def state19 : List Endpoint := [⟨478, true, (137517/1000000)⟩, ⟨347, true, (162957/1000000)⟩, ⟨127, false, (524837/1000000)⟩, ⟨247, true, (33491/250000)⟩, ⟨157, true, (221493/1000000)⟩, ⟨256, false, (71317/125000)⟩, ⟨246, false, (609937/1000000)⟩, ⟨569, true, (152687/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨478, true, (137517/1000000)⟩, ⟨347, true, (162957/1000000)⟩, ⟨127, false, (524837/1000000)⟩, ⟨247, true, (33491/250000)⟩, ⟨157, true, (221493/1000000)⟩, ⟨246, false, (609937/1000000)⟩, ⟨569, true, (152687/1000000)⟩, ⟨469, true, (24511/100000)⟩, ⟨16, true, (54487/500000)⟩, ⟨268, true, (215231/1000000)⟩, ⟨236, true, (27189/125000)⟩, ⟨248, true, (32561/250000)⟩, ⟨46, true, (579/2000)⟩, ⟨567, true, (107903/1000000)⟩, ⟨679, true, (23129/200000)⟩, ⟨267, true, (112117/1000000)⟩, ⟨146, true, (169893/1000000)⟩, ⟨149, true, (23039/200000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨45, true, (279/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 13, 14, 17, 20, 21, 22, 25, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 29, [32, 14], ⟨49, true, (143099/200000)⟩⟩, ⟨.polynomial 30, [14, 31], ⟨125, true, (707753/1000000)⟩⟩, ⟨.polynomial 0, [27, 10, 18], ⟨46, false, (237061/500000)⟩⟩, ⟨.polynomial 0, [28, 15, 11], ⟨146, false, (70903/200000)⟩⟩, ⟨.polynomial 31, [53, 50, 10], ⟨59, true, (338687/1000000)⟩⟩, ⟨.polynomial 32, [15, 46, 42], ⟨123, true, (50439/125000)⟩⟩, ⟨.polynomial 33, [9, 21, 38], ⟨246, true, (339081/1000000)⟩⟩, ⟨.polynomial 34, [48, 16, 36], ⟨128, true, (401231/1000000)⟩⟩]
def state20 : List Endpoint := [⟨128, true, (401231/1000000)⟩, ⟨246, true, (339081/1000000)⟩, ⟨123, true, (50439/125000)⟩, ⟨59, true, (338687/1000000)⟩, ⟨146, false, (70903/200000)⟩, ⟨46, false, (237061/500000)⟩, ⟨125, true, (707753/1000000)⟩, ⟨49, true, (143099/200000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 38, [9, 44, 40], ⟨346, true, (348957/1000000)⟩⟩, ⟨.polynomial 35, [41, 9, 37], ⟨468, true, (323517/1000000)⟩⟩, ⟨.polynomial 3, [4, 21, 55, 53, 29], ⟨234, true, (13987/100000)⟩⟩, ⟨.polynomial 6, [62, 43, 61, 27, 8], ⟨147, true, (84727/500000)⟩⟩, ⟨.polynomial 7, [63, 49, 20, 51, 38], ⟨146, true, (5313/31250)⟩⟩, ⟨.polynomial 36, [11, 43, 54, 17, 15], ⟨156, true, (8233/50000)⟩⟩, ⟨.polynomial 11, [26, 44, 22, 46, 10], ⟨67, true, (104531/1000000)⟩⟩, ⟨.polynomial 37, [8, 45, 56, 47, 11], ⟨267, true, (113347/1000000)⟩⟩]
def state21 : List Endpoint := [⟨267, true, (113347/1000000)⟩, ⟨67, true, (104531/1000000)⟩, ⟨156, true, (8233/50000)⟩, ⟨146, true, (5313/31250)⟩, ⟨147, true, (84727/500000)⟩, ⟨234, true, (13987/100000)⟩, ⟨468, true, (323517/1000000)⟩, ⟨346, true, (348957/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 17, [33, 1, 63, 48, 15, 46, 41], ⟨679, true, (115847/1000000)⟩⟩, ⟨.polynomial 18, [61, 47, 52, 1, 15, 49, 38], ⟨567, true, (21623/200000)⟩⟩, ⟨.polynomial 19, [43, 26, 5], ⟨46, false, (473999/1000000)⟩⟩, ⟨.polynomial 20, [44, 69, 7], ⟨17, false, (98107/200000)⟩⟩, ⟨.polynomial 21, [70, 5, 52], ⟨46, true, (290531/1000000)⟩⟩, ⟨.polynomial 25, [24, 5, 53], ⟨246, true, (340311/1000000)⟩⟩, ⟨.polynomial 26, [63, 6, 52], ⟨127, true, (299347/1000000)⟩⟩, ⟨.polynomial 28, [13, 28], ⟨248, true, (32657/250000)⟩⟩]
def state22 : List Endpoint := [⟨248, true, (32657/250000)⟩, ⟨127, true, (299347/1000000)⟩, ⟨246, true, (340311/1000000)⟩, ⟨46, true, (290531/1000000)⟩, ⟨17, false, (98107/200000)⟩, ⟨46, false, (473999/1000000)⟩, ⟨567, true, (21623/200000)⟩, ⟨679, true, (115847/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [49, 11, 32, 3, 80, 13, 18], ⟨236, true, (21959/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [50, 12, 33, 4, 79, 1, 17], ⟨268, true, (54343/250000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,9, false⟩, [7, 58, 11, 76, 25, 33], ⟨479, true, (188473/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 5,9, false⟩, [8, 59, 12, 77, 22, 60, 33], ⟨579, true, (30583/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,1, true⟩, [52, 35, 74, 7, 79, 75], ⟨16, true, (3409/31250)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,9, false⟩, [9, 59, 14, 0, 28, 46, 2], ⟨469, true, (245301/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [10, 60, 15, 1, 25, 61, 2], ⟨569, true, (152903/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [53, 68, 72, 6, 20, 52], ⟨246, false, (609769/1000000)⟩⟩]
def state23 : List Endpoint := [⟨246, false, (609769/1000000)⟩, ⟨569, true, (152903/1000000)⟩, ⟨469, true, (245301/1000000)⟩, ⟨16, true, (3409/31250)⟩, ⟨579, true, (30583/200000)⟩, ⟨479, true, (188473/1000000)⟩, ⟨268, true, (54343/250000)⟩, ⟨236, true, (21959/100000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [53, 19, 73, 10, 76, 52], ⟨256, false, (285209/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [1, 65, 17, 36, 31, 68, 19], ⟨157, true, (110827/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [54, 0, 11, 76, 78, 77], ⟨247, true, (671/5000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [55, 1, 12, 77, 55], ⟨127, false, (131169/250000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 3,4, false⟩, [3, 18, 20, 78, 25, 76, 27], ⟨347, true, (40841/250000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [4, 19, 21, 79, 13, 71, 27], ⟨478, true, (68857/500000)⟩⟩, ⟨.polynomial 29, [70, 21], ⟨49, true, (715697/1000000)⟩⟩, ⟨.polynomial 30, [21, 69], ⟨125, true, (141593/200000)⟩⟩]
def state24 : List Endpoint := [⟨125, true, (141593/200000)⟩, ⟨49, true, (715697/1000000)⟩, ⟨478, true, (68857/500000)⟩, ⟨347, true, (40841/250000)⟩, ⟨127, false, (131169/250000)⟩, ⟨247, true, (671/5000)⟩, ⟨157, true, (110827/500000)⟩, ⟨256, false, (285209/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨125, true, (141593/200000)⟩, ⟨49, true, (715697/1000000)⟩, ⟨478, true, (68857/500000)⟩, ⟨347, true, (40841/250000)⟩, ⟨127, false, (131169/250000)⟩, ⟨247, true, (671/5000)⟩, ⟨157, true, (110827/500000)⟩, ⟨246, false, (609769/1000000)⟩, ⟨569, true, (152903/1000000)⟩, ⟨469, true, (245301/1000000)⟩, ⟨16, true, (3409/31250)⟩, ⟨268, true, (54343/250000)⟩, ⟨236, true, (21959/100000)⟩, ⟨248, true, (32657/250000)⟩, ⟨46, true, (290531/1000000)⟩, ⟨267, true, (113347/1000000)⟩, ⟨146, true, (5313/31250)⟩, ⟨149, true, (23039/200000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨45, true, (279/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 14, 15, 16, 19, 24, 27, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 0, [25, 10, 16], ⟨46, false, (94777/200000)⟩⟩, ⟨.polynomial 0, [26, 15, 11], ⟨146, false, (35337/100000)⟩⟩, ⟨.polynomial 31, [51, 48, 10], ⟨59, true, (338903/1000000)⟩⟩, ⟨.polynomial 32, [15, 44, 40], ⟨123, true, (40559/100000)⟩⟩, ⟨.polynomial 33, [9, 19, 36], ⟨246, true, (340547/1000000)⟩⟩, ⟨.polynomial 34, [46, 16, 34], ⟨128, true, (100843/250000)⟩⟩, ⟨.polynomial 38, [9, 42, 38], ⟨346, true, (87341/250000)⟩⟩, ⟨.polynomial 35, [39, 9, 35], ⟨468, true, (161857/500000)⟩⟩]
def state25 : List Endpoint := [⟨468, true, (161857/500000)⟩, ⟨346, true, (87341/250000)⟩, ⟨128, true, (100843/250000)⟩, ⟨246, true, (340547/1000000)⟩, ⟨123, true, (40559/100000)⟩, ⟨59, true, (338903/1000000)⟩, ⟨146, false, (35337/100000)⟩, ⟨46, false, (94777/200000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 3, [4, 21, 53, 51, 27], ⟨234, true, (7019/50000)⟩⟩, ⟨.polynomial 6, [60, 41, 59, 25, 8], ⟨147, true, (169563/1000000)⟩⟩, ⟨.polynomial 7, [61, 47, 20, 49, 36], ⟨146, true, (42523/250000)⟩⟩, ⟨.polynomial 36, [11, 41, 52, 17, 15], ⟨156, true, (164777/1000000)⟩⟩, ⟨.polynomial 11, [26, 42, 22, 44, 10], ⟨67, true, (105171/1000000)⟩⟩, ⟨.polynomial 37, [8, 43, 54, 45, 11], ⟨267, true, (114101/1000000)⟩⟩, ⟨.polynomial 17, [31, 1, 61, 46, 15, 44, 39], ⟨679, true, (115969/1000000)⟩⟩, ⟨.polynomial 18, [59, 45, 50, 1, 15, 47, 36], ⟨567, true, (27061/250000)⟩⟩]
def state26 : List Endpoint := [⟨567, true, (27061/250000)⟩, ⟨679, true, (115969/1000000)⟩, ⟨267, true, (114101/1000000)⟩, ⟨67, true, (105171/1000000)⟩, ⟨156, true, (164777/1000000)⟩, ⟨146, true, (42523/250000)⟩, ⟨147, true, (169563/1000000)⟩, ⟨234, true, (7019/50000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 19, [41, 26, 5], ⟨46, false, (473809/1000000)⟩⟩, ⟨.polynomial 20, [42, 67, 7], ⟨17, false, (245213/500000)⟩⟩, ⟨.polynomial 21, [68, 5, 50], ⟨46, true, (291171/1000000)⟩⟩, ⟨.polynomial 25, [24, 5, 51], ⟨246, true, (341301/1000000)⟩⟩, ⟨.polynomial 26, [61, 6, 50], ⟨127, true, (300101/1000000)⟩⟩, ⟨.polynomial 28, [13, 28], ⟨248, true, (130761/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [47, 11, 32, 3, 78, 13, 18], ⟨236, true, (110369/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [48, 12, 33, 4, 77, 1, 17], ⟨268, true, (218487/1000000)⟩⟩]
def state27 : List Endpoint := [⟨268, true, (218487/1000000)⟩, ⟨236, true, (110369/500000)⟩, ⟨248, true, (130761/1000000)⟩, ⟨127, true, (300101/1000000)⟩, ⟨246, true, (341301/1000000)⟩, ⟨46, true, (291171/1000000)⟩, ⟨17, false, (245213/500000)⟩, ⟨46, false, (473809/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,4,6), 7, 4,9, false⟩, [7, 56, 11, 74, 25, 33], ⟨479, true, (94313/500000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 5,9, false⟩, [8, 57, 12, 75, 22, 58, 33], ⟨579, true, (2391/15625)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,1, true⟩, [50, 35, 72, 7, 77, 73], ⟨16, true, (109159/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,9, false⟩, [9, 57, 14, 0, 28, 44, 2], ⟨469, true, (245413/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [10, 58, 15, 1, 25, 59, 2], ⟨569, true, (15299/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [51, 66, 70, 6, 20, 50], ⟨246, false, (304849/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [51, 19, 71, 10, 74, 50], ⟨256, false, (285173/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [1, 63, 17, 36, 31, 66, 19], ⟨157, true, (11087/50000)⟩⟩]
def state28 : List Endpoint := [⟨157, true, (11087/50000)⟩, ⟨256, false, (285173/500000)⟩, ⟨246, false, (304849/500000)⟩, ⟨569, true, (15299/100000)⟩, ⟨469, true, (245413/1000000)⟩, ⟨16, true, (109159/1000000)⟩, ⟨579, true, (2391/15625)⟩, ⟨479, true, (94313/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [52, 0, 11, 74, 76, 75], ⟨247, true, (16793/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [53, 1, 12, 75, 53], ⟨127, false, (52459/100000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 3,4, false⟩, [3, 18, 20, 76, 25, 74, 27], ⟨347, true, (10221/62500)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [4, 19, 21, 77, 13, 69, 27], ⟨478, true, (68893/500000)⟩⟩, ⟨.polynomial 29, [68, 21], ⟨49, true, (715819/1000000)⟩⟩, ⟨.polynomial 30, [21, 67], ⟨125, true, (354047/500000)⟩⟩, ⟨.polynomial 0, [63, 11, 27], ⟨46, false, (236869/500000)⟩⟩, ⟨.polynomial 0, [64, 20, 12], ⟨146, false, (352659/1000000)⟩⟩]
def state29 : List Endpoint := [⟨146, false, (352659/1000000)⟩, ⟨46, false, (236869/500000)⟩, ⟨125, true, (354047/500000)⟩, ⟨49, true, (715819/1000000)⟩, ⟨478, true, (68893/500000)⟩, ⟨347, true, (10221/62500)⟩, ⟨127, false, (52459/100000)⟩, ⟨247, true, (16793/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨146, false, (352659/1000000)⟩, ⟨46, false, (236869/500000)⟩, ⟨125, true, (354047/500000)⟩, ⟨49, true, (715819/1000000)⟩, ⟨478, true, (68893/500000)⟩, ⟨347, true, (10221/62500)⟩, ⟨127, false, (52459/100000)⟩, ⟨247, true, (16793/125000)⟩, ⟨157, true, (11087/50000)⟩, ⟨246, false, (304849/500000)⟩, ⟨569, true, (15299/100000)⟩, ⟨469, true, (245413/1000000)⟩, ⟨16, true, (109159/1000000)⟩, ⟨268, true, (218487/1000000)⟩, ⟨236, true, (110369/500000)⟩, ⟨248, true, (130761/1000000)⟩, ⟨46, true, (291171/1000000)⟩, ⟨267, true, (114101/1000000)⟩, ⟨146, true, (42523/250000)⟩, ⟨149, true, (23039/200000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨45, true, (279/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 16, 17, 18, 21, 26, 29, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 31, [51, 48, 10], ⟨59, true, (33899/100000)⟩⟩, ⟨.polynomial 32, [15, 44, 40], ⟨123, true, (203369/500000)⟩⟩, ⟨.polynomial 33, [9, 19, 36], ⟨246, true, (68289/200000)⟩⟩, ⟨.polynomial 34, [46, 16, 34], ⟨128, true, (404487/1000000)⟩⟩, ⟨.polynomial 38, [9, 42, 38], ⟨346, true, (10923/31250)⟩⟩, ⟨.polynomial 35, [39, 9, 35], ⟨468, true, (161893/500000)⟩⟩, ⟨.polynomial 3, [4, 21, 53, 51, 27], ⟨234, true, (140623/1000000)⟩⟩, ⟨.polynomial 6, [60, 41, 59, 25, 8], ⟨147, true, (16963/100000)⟩⟩]
def state30 : List Endpoint := [⟨147, true, (16963/100000)⟩, ⟨234, true, (140623/1000000)⟩, ⟨468, true, (161893/500000)⟩, ⟨346, true, (10923/31250)⟩, ⟨128, true, (404487/1000000)⟩, ⟨246, true, (68289/200000)⟩, ⟨123, true, (203369/500000)⟩, ⟨59, true, (33899/100000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 7, [61, 47, 20, 49, 36], ⟨146, true, (170139/1000000)⟩⟩, ⟨.polynomial 36, [11, 41, 52, 17, 15], ⟨156, true, (82421/500000)⟩⟩, ⟨.polynomial 11, [26, 42, 22, 44, 10], ⟨67, true, (105571/1000000)⟩⟩, ⟨.polynomial 37, [8, 43, 54, 45, 11], ⟨267, true, (114567/1000000)⟩⟩, ⟨.polynomial 17, [31, 1, 61, 46, 15, 44, 39], ⟨679, true, (58023/500000)⟩⟩, ⟨.polynomial 18, [59, 45, 50, 1, 15, 47, 36], ⟨567, true, (108323/1000000)⟩⟩, ⟨.polynomial 19, [41, 26, 5], ⟨46, false, (473691/1000000)⟩⟩, ⟨.polynomial 20, [42, 67, 7], ⟨17, false, (490359/1000000)⟩⟩]
def state31 : List Endpoint := [⟨17, false, (490359/1000000)⟩, ⟨46, false, (473691/1000000)⟩, ⟨567, true, (108323/1000000)⟩, ⟨679, true, (58023/500000)⟩, ⟨267, true, (114567/1000000)⟩, ⟨67, true, (105571/1000000)⟩, ⟨156, true, (82421/500000)⟩, ⟨146, true, (170139/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 21, [68, 5, 50], ⟨46, true, (291571/1000000)⟩⟩, ⟨.polynomial 25, [24, 5, 51], ⟨246, true, (341911/1000000)⟩⟩, ⟨.polynomial 26, [61, 6, 50], ⟨127, true, (300567/1000000)⟩⟩, ⟨.polynomial 28, [13, 28], ⟨248, true, (32703/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [47, 11, 32, 3, 78, 13, 18], ⟨236, true, (55347/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [48, 12, 33, 4, 77, 1, 17], ⟨268, true, (43819/200000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,9, false⟩, [7, 56, 11, 74, 25, 33], ⟨479, true, (188719/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 5,9, false⟩, [8, 57, 12, 75, 22, 58, 33], ⟨579, true, (153073/1000000)⟩⟩]
def state32 : List Endpoint := [⟨579, true, (153073/1000000)⟩, ⟨479, true, (188719/1000000)⟩, ⟨268, true, (43819/200000)⟩, ⟨236, true, (55347/250000)⟩, ⟨248, true, (32703/250000)⟩, ⟨127, true, (300567/1000000)⟩, ⟨246, true, (341911/1000000)⟩, ⟨46, true, (291571/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 0,1, true⟩, [50, 35, 72, 7, 77, 73], ⟨16, true, (109203/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,9, false⟩, [9, 57, 14, 0, 28, 44, 2], ⟨469, true, (245481/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [10, 58, 15, 1, 25, 59, 2], ⟨569, true, (153031/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [51, 66, 70, 6, 20, 50], ⟨246, false, (609663/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [51, 19, 71, 10, 74, 50], ⟨256, false, (570301/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [1, 63, 17, 36, 31, 66, 19], ⟨157, true, (221789/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [52, 0, 11, 74, 76, 75], ⟨247, true, (134433/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [53, 1, 12, 75, 53], ⟨127, false, (524541/1000000)⟩⟩]
def state33 : List Endpoint := [⟨127, false, (524541/1000000)⟩, ⟨247, true, (134433/1000000)⟩, ⟨157, true, (221789/1000000)⟩, ⟨256, false, (570301/1000000)⟩, ⟨246, false, (609663/1000000)⟩, ⟨569, true, (153031/1000000)⟩, ⟨469, true, (245481/1000000)⟩, ⟨16, true, (109203/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨127, false, (524541/1000000)⟩, ⟨247, true, (134433/1000000)⟩, ⟨157, true, (221789/1000000)⟩, ⟨256, false, (570301/1000000)⟩, ⟨246, false, (609663/1000000)⟩, ⟨569, true, (153031/1000000)⟩, ⟨469, true, (245481/1000000)⟩, ⟨16, true, (109203/1000000)⟩, ⟨268, true, (43819/200000)⟩, ⟨236, true, (55347/250000)⟩, ⟨248, true, (32703/250000)⟩, ⟨46, true, (291571/1000000)⟩, ⟨567, true, (108323/1000000)⟩, ⟨679, true, (58023/500000)⟩, ⟨267, true, (114567/1000000)⟩, ⟨146, true, (170139/1000000)⟩, ⟨234, true, (140623/1000000)⟩, ⟨468, true, (161893/500000)⟩, ⟨346, true, (10923/31250)⟩, ⟨149, true, (23039/200000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨45, true, (279/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 15, 18, 19, 20, 23, 25, 26, 27, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,5,6), 7, 3,4, false⟩, [3, 12, 14, 44, 16, 42, 18], ⟨347, true, (5113/31250)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [4, 13, 15, 45, 11, 37, 18], ⟨478, true, (17227/125000)⟩⟩, ⟨.polynomial 29, [36, 15], ⟨49, true, (89487/125000)⟩⟩, ⟨.polynomial 30, [15, 35], ⟨125, true, (708173/1000000)⟩⟩, ⟨.polynomial 0, [31, 11, 19], ⟨46, false, (473647/1000000)⟩⟩, ⟨.polynomial 0, [32, 16, 12], ⟨146, false, (70443/200000)⟩⟩, ⟨.polynomial 31, [57, 54, 11], ⟨59, true, (339031/1000000)⟩⟩, ⟨.polynomial 32, [16, 50, 46], ⟨123, true, (101847/250000)⟩⟩]
def state34 : List Endpoint := [⟨123, true, (101847/250000)⟩, ⟨59, true, (339031/1000000)⟩, ⟨146, false, (70443/200000)⟩, ⟨46, false, (473647/1000000)⟩, ⟨125, true, (708173/1000000)⟩, ⟨49, true, (89487/125000)⟩, ⟨478, true, (17227/125000)⟩, ⟨347, true, (5113/31250)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 33, [9, 22, 42], ⟨246, true, (171/500)⟩⟩, ⟨.polynomial 34, [52, 17, 40], ⟨128, true, (81019/200000)⟩⟩, ⟨.polynomial 38, [9, 48, 44], ⟨346, true, (21851/62500)⟩⟩, ⟨.polynomial 35, [45, 9, 41], ⟨468, true, (40477/125000)⟩⟩, ⟨.polynomial 3, [4, 22, 59, 57, 33], ⟨234, true, (563/4000)⟩⟩, ⟨.polynomial 6, [66, 47, 65, 28, 8], ⟨147, true, (21209/125000)⟩⟩, ⟨.polynomial 7, [67, 53, 21, 55, 42], ⟨146, true, (21271/125000)⟩⟩, ⟨.polynomial 36, [11, 47, 58, 17, 15], ⟨156, true, (2061/12500)⟩⟩]
def state35 : List Endpoint := [⟨156, true, (2061/12500)⟩, ⟨146, true, (21271/125000)⟩, ⟨147, true, (21209/125000)⟩, ⟨234, true, (563/4000)⟩, ⟨468, true, (40477/125000)⟩, ⟨346, true, (21851/62500)⟩, ⟨128, true, (81019/200000)⟩, ⟨246, true, (171/500)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 11, [27, 48, 23, 50, 10], ⟨67, true, (105821/1000000)⟩⟩, ⟨.polynomial 37, [8, 49, 60, 51, 11], ⟨267, true, (57429/500000)⟩⟩, ⟨.polynomial 17, [37, 1, 67, 52, 15, 50, 45], ⟨679, true, (116093/1000000)⟩⟩, ⟨.polynomial 18, [65, 51, 56, 1, 15, 53, 42], ⟨567, true, (27093/250000)⟩⟩, ⟨.polynomial 19, [47, 27, 5], ⟨46, false, (236809/500000)⟩⟩, ⟨.polynomial 20, [48, 73, 7], ⟨17, false, (490317/1000000)⟩⟩, ⟨.polynomial 21, [74, 5, 56], ⟨46, true, (291821/1000000)⟩⟩, ⟨.polynomial 25, [24, 5, 57], ⟨246, true, (342291/1000000)⟩⟩]
def state36 : List Endpoint := [⟨246, true, (342291/1000000)⟩, ⟨46, true, (291821/1000000)⟩, ⟨17, false, (490317/1000000)⟩, ⟨46, false, (236809/500000)⟩, ⟨567, true, (27093/250000)⟩, ⟨679, true, (116093/1000000)⟩, ⟨267, true, (57429/500000)⟩, ⟨67, true, (105821/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 26, [67, 6, 56], ⟨127, true, (150429/500000)⟩⟩, ⟨.polynomial 28, [13, 29], ⟨248, true, (26167/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [53, 11, 33, 3, 84, 13, 18], ⟨236, true, (110883/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [54, 12, 34, 4, 83, 1, 17], ⟨268, true, (219439/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,9, false⟩, [7, 62, 11, 80, 25, 34], ⟨479, true, (23597/125000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 5,9, false⟩, [8, 63, 12, 81, 22, 64, 34], ⟨579, true, (76549/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,1, true⟩, [56, 36, 78, 7, 83, 79], ⟨16, true, (109231/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,9, false⟩, [9, 63, 14, 0, 28, 50, 2], ⟨469, true, (245523/1000000)⟩⟩]
def state37 : List Endpoint := [⟨469, true, (245523/1000000)⟩, ⟨16, true, (109231/1000000)⟩, ⟨579, true, (76549/500000)⟩, ⟨479, true, (23597/125000)⟩, ⟨268, true, (219439/1000000)⟩, ⟨236, true, (110883/500000)⟩, ⟨248, true, (26167/200000)⟩, ⟨127, true, (150429/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [10, 64, 15, 1, 25, 65, 2], ⟨569, true, (153053/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [57, 72, 76, 6, 20, 56], ⟨246, false, (121929/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [57, 19, 77, 10, 80, 56], ⟨256, false, (570273/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [1, 69, 17, 36, 31, 72, 19], ⟨157, true, (221819/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [58, 0, 11, 80, 82, 81], ⟨247, true, (134489/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [59, 1, 12, 81, 59], ⟨127, false, (524511/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 3,4, false⟩, [3, 18, 20, 82, 25, 80, 27], ⟨347, true, (20457/125000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [4, 19, 21, 83, 13, 75, 27], ⟨478, true, (137831/1000000)⟩⟩]
def state38 : List Endpoint := [⟨478, true, (137831/1000000)⟩, ⟨347, true, (20457/125000)⟩, ⟨127, false, (524511/1000000)⟩, ⟨247, true, (134489/1000000)⟩, ⟨157, true, (221819/1000000)⟩, ⟨256, false, (570273/1000000)⟩, ⟨246, false, (121929/200000)⟩, ⟨569, true, (153053/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨478, true, (137831/1000000)⟩, ⟨347, true, (20457/125000)⟩, ⟨127, false, (524511/1000000)⟩, ⟨247, true, (134489/1000000)⟩, ⟨157, true, (221819/1000000)⟩, ⟨246, false, (121929/200000)⟩, ⟨569, true, (153053/1000000)⟩, ⟨469, true, (245523/1000000)⟩, ⟨16, true, (109231/1000000)⟩, ⟨268, true, (219439/1000000)⟩, ⟨236, true, (110883/500000)⟩, ⟨248, true, (26167/200000)⟩, ⟨46, true, (291821/1000000)⟩, ⟨567, true, (27093/250000)⟩, ⟨679, true, (116093/1000000)⟩, ⟨267, true, (57429/500000)⟩, ⟨146, true, (21271/125000)⟩, ⟨149, true, (23039/200000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨45, true, (279/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 13, 14, 17, 20, 21, 22, 25, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 29, [32, 14], ⟨49, true, (715943/1000000)⟩⟩, ⟨.polynomial 30, [14, 31], ⟨125, true, (354111/500000)⟩⟩, ⟨.polynomial 0, [27, 10, 18], ⟨46, false, (47359/100000)⟩⟩, ⟨.polynomial 0, [28, 15, 11], ⟨146, false, (351937/1000000)⟩⟩, ⟨.polynomial 31, [53, 50, 10], ⟨59, true, (339053/1000000)⟩⟩, ⟨.polynomial 32, [15, 46, 42], ⟨123, true, (203883/500000)⟩⟩, ⟨.polynomial 33, [9, 21, 38], ⟨246, true, (342347/1000000)⟩⟩, ⟨.polynomial 34, [48, 16, 36], ⟨128, true, (405439/1000000)⟩⟩]
def state39 : List Endpoint := [⟨128, true, (405439/1000000)⟩, ⟨246, true, (342347/1000000)⟩, ⟨123, true, (203883/500000)⟩, ⟨59, true, (339053/1000000)⟩, ⟨146, false, (351937/1000000)⟩, ⟨46, false, (47359/100000)⟩, ⟨125, true, (354111/500000)⟩, ⟨49, true, (715943/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 38, [9, 44, 40], ⟨346, true, (43707/125000)⟩⟩, ⟨.polynomial 35, [41, 9, 37], ⟨468, true, (323831/1000000)⟩⟩, ⟨.polynomial 3, [4, 21, 55, 53, 29], ⟨234, true, (7041/50000)⟩⟩, ⟨.polynomial 6, [62, 43, 61, 27, 8], ⟨147, true, (84849/500000)⟩⟩, ⟨.polynomial 7, [63, 49, 20, 51, 38], ⟨146, true, (85093/500000)⟩⟩, ⟨.polynomial 36, [11, 43, 54, 17, 15], ⟨156, true, (164903/1000000)⟩⟩, ⟨.polynomial 11, [26, 44, 22, 46, 10], ⟨67, true, (52989/500000)⟩⟩, ⟨.polynomial 37, [8, 45, 56, 47, 11], ⟨267, true, (115041/1000000)⟩⟩]
def state40 : List Endpoint := [⟨267, true, (115041/1000000)⟩, ⟨67, true, (52989/500000)⟩, ⟨156, true, (164903/1000000)⟩, ⟨146, true, (85093/500000)⟩, ⟨147, true, (84849/500000)⟩, ⟨234, true, (7041/50000)⟩, ⟨468, true, (323831/1000000)⟩, ⟨346, true, (43707/125000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 17, [33, 1, 63, 48, 15, 46, 41], ⟨679, true, (116123/1000000)⟩⟩, ⟨.polynomial 18, [61, 47, 52, 1, 15, 49, 38], ⟨567, true, (108403/1000000)⟩⟩, ⟨.polynomial 19, [43, 26, 5], ⟨46, false, (118393/250000)⟩⟩, ⟨.polynomial 20, [44, 69, 7], ⟨17, false, (490291/1000000)⟩⟩, ⟨.polynomial 21, [70, 5, 52], ⟨46, true, (145989/500000)⟩⟩, ⟨.polynomial 25, [24, 5, 53], ⟨246, true, (34253/100000)⟩⟩, ⟨.polynomial 26, [63, 6, 52], ⟨127, true, (301041/1000000)⟩⟩, ⟨.polynomial 39, [13, 4], ⟨48, true, (173921/1000000)⟩⟩]
def state41 : List Endpoint := [⟨48, true, (173921/1000000)⟩, ⟨127, true, (301041/1000000)⟩, ⟨246, true, (34253/100000)⟩, ⟨46, true, (145989/500000)⟩, ⟨17, false, (490291/1000000)⟩, ⟨46, false, (118393/250000)⟩, ⟨567, true, (108403/1000000)⟩, ⟨679, true, (116123/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 28, [14, 29], ⟨248, true, (130847/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [50, 12, 33, 4, 81, 14, 19], ⟨236, true, (22199/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [51, 13, 34, 5, 80, 1, 18], ⟨268, true, (219641/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,9, false⟩, [8, 59, 12, 77, 26, 34], ⟨479, true, (47203/250000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 5,9, false⟩, [9, 60, 13, 78, 23, 61, 34], ⟨579, true, (153113/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,1, true⟩, [53, 36, 75, 8, 80, 76], ⟨16, true, (109249/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,9, false⟩, [10, 60, 15, 0, 29, 47, 2], ⟨469, true, (4911/20000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [11, 61, 16, 1, 26, 62, 2], ⟨569, true, (76533/500000)⟩⟩]
def state42 : List Endpoint := [⟨569, true, (76533/500000)⟩, ⟨469, true, (4911/20000)⟩, ⟨16, true, (109249/1000000)⟩, ⟨579, true, (153113/1000000)⟩, ⟨479, true, (47203/250000)⟩, ⟨268, true, (219641/1000000)⟩, ⟨236, true, (22199/100000)⟩, ⟨248, true, (130847/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [54, 69, 73, 6, 21, 53], ⟨246, false, (152409/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [54, 20, 74, 11, 77, 53], ⟨256, false, (35641/62500)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [1, 66, 18, 37, 32, 69, 20], ⟨157, true, (55459/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [55, 0, 12, 77, 79, 78], ⟨247, true, (33631/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [56, 1, 13, 78, 56], ⟨127, false, (262247/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,1, true⟩, [57, 2, 14, 79, 57], ⟨157, false, (445289/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 3,4, false⟩, [4, 20, 22, 80, 27, 78, 29], ⟨347, true, (81839/500000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [5, 21, 23, 81, 14, 73, 29], ⟨478, true, (137839/1000000)⟩⟩]
def state43 : List Endpoint := [⟨478, true, (137839/1000000)⟩, ⟨347, true, (81839/500000)⟩, ⟨157, false, (445289/1000000)⟩, ⟨127, false, (262247/500000)⟩, ⟨247, true, (33631/250000)⟩, ⟨157, true, (55459/250000)⟩, ⟨256, false, (35641/62500)⟩, ⟨246, false, (152409/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨478, true, (137839/1000000)⟩, ⟨347, true, (81839/500000)⟩, ⟨157, false, (445289/1000000)⟩, ⟨127, false, (262247/500000)⟩, ⟨247, true, (33631/250000)⟩, ⟨157, true, (55459/250000)⟩, ⟨246, false, (152409/250000)⟩, ⟨569, true, (76533/500000)⟩, ⟨469, true, (4911/20000)⟩, ⟨16, true, (109249/1000000)⟩, ⟨268, true, (219641/1000000)⟩, ⟨236, true, (22199/100000)⟩, ⟨248, true, (130847/1000000)⟩, ⟨48, true, (173921/1000000)⟩, ⟨127, true, (301041/1000000)⟩, ⟨46, true, (145989/500000)⟩, ⟨567, true, (108403/1000000)⟩, ⟨679, true, (116123/1000000)⟩, ⟨267, true, (115041/1000000)⟩, ⟨67, true, (52989/500000)⟩, ⟨146, true, (85093/500000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨45, true, (279/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 13, 14, 15, 16, 17, 19, 22, 23, 24, 25, 27, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 29, [35, 17], ⟨49, true, (715973/1000000)⟩⟩, ⟨.polynomial 30, [17, 34], ⟨125, true, (708253/1000000)⟩⟩, ⟨.polynomial 0, [30, 11, 22], ⟨46, false, (236777/500000)⟩⟩, ⟨.polynomial 0, [31, 18, 12], ⟨146, false, (175881/500000)⟩⟩, ⟨.polynomial 31, [54, 51, 11], ⟨59, true, (169533/500000)⟩⟩, ⟨.polynomial 40, [14, 24, 38], ⟨17, true, (308227/1000000)⟩⟩, ⟨.polynomial 32, [17, 48, 45], ⟨123, true, (40799/100000)⟩⟩, ⟨.polynomial 33, [11, 25, 42], ⟨246, true, (68513/200000)⟩⟩]
def state44 : List Endpoint := [⟨246, true, (68513/200000)⟩, ⟨123, true, (40799/100000)⟩, ⟨17, true, (308227/1000000)⟩, ⟨59, true, (169533/500000)⟩, ⟨146, false, (175881/500000)⟩, ⟨46, false, (236777/500000)⟩, ⟨125, true, (708253/1000000)⟩, ⟨49, true, (715973/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 34, [50, 18, 40], ⟨128, true, (405641/1000000)⟩⟩, ⟨.polynomial 38, [10, 47, 44], ⟨346, true, (174839/500000)⟩⟩, ⟨.polynomial 35, [45, 10, 41], ⟨468, true, (323839/1000000)⟩⟩, ⟨.polynomial 3, [4, 23, 57, 55, 33], ⟨234, true, (140861/1000000)⟩⟩, ⟨.polynomial 6, [64, 47, 63, 32, 9], ⟨147, true, (33943/200000)⟩⟩, ⟨.polynomial 7, [65, 52, 22, 54, 42], ⟨146, true, (85099/500000)⟩⟩, ⟨.polynomial 36, [12, 47, 56, 19, 17], ⟨156, true, (164917/1000000)⟩⟩, ⟨.polynomial 11, [30, 48, 24, 50, 11], ⟨67, true, (106077/1000000)⟩⟩]
def state45 : List Endpoint := [⟨67, true, (106077/1000000)⟩, ⟨156, true, (164917/1000000)⟩, ⟨146, true, (85099/500000)⟩, ⟨147, true, (33943/200000)⟩, ⟨234, true, (140861/1000000)⟩, ⟨468, true, (323839/1000000)⟩, ⟨346, true, (174839/500000)⟩, ⟨128, true, (405641/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 37, [8, 49, 58, 51, 12], ⟨267, true, (28789/250000)⟩⟩, ⟨.polynomial 41, [66, 31, 11, 60, 19], ⟨27, true, (127247/1000000)⟩⟩, ⟨.polynomial 42, [72, 60, 8, 73, 33, 11, 42], ⟨36, true, (50757/250000)⟩⟩, ⟨.polynomial 43, [34, 10, 8, 74, 32, 61, 43], ⟨68, true, (187941/1000000)⟩⟩, ⟨.polynomial 18, [65, 53, 57, 3, 18, 55, 44], ⟨567, true, (108423/1000000)⟩⟩, ⟨.polynomial 44, [3, 70, 64], ⟨25, true, (313247/1000000)⟩⟩, ⟨.polynomial 45, [3, 31, 61], ⟨13, true, (405277/1000000)⟩⟩, ⟨.polynomial 19, [51, 32, 9], ⟨46, false, (236771/500000)⟩⟩]
def state46 : List Endpoint := [⟨46, false, (236771/500000)⟩, ⟨13, true, (405277/1000000)⟩, ⟨25, true, (313247/1000000)⟩, ⟨567, true, (108423/1000000)⟩, ⟨68, true, (187941/1000000)⟩, ⟨36, true, (50757/250000)⟩, ⟨27, true, (127247/1000000)⟩, ⟨267, true, (28789/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨46, false, (236771/500000)⟩, ⟨13, true, (405277/1000000)⟩, ⟨25, true, (313247/1000000)⟩, ⟨567, true, (108423/1000000)⟩, ⟨68, true, (187941/1000000)⟩, ⟨267, true, (28789/250000)⟩, ⟨67, true, (106077/1000000)⟩, ⟨156, true, (164917/1000000)⟩, ⟨146, true, (85099/500000)⟩, ⟨147, true, (33943/200000)⟩, ⟨234, true, (140861/1000000)⟩, ⟨468, true, (323839/1000000)⟩, ⟨123, true, (40799/100000)⟩, ⟨59, true, (169533/500000)⟩, ⟨125, true, (708253/1000000)⟩, ⟨49, true, (715973/1000000)⟩, ⟨247, true, (33631/250000)⟩, ⟨246, false, (152409/250000)⟩, ⟨469, true, (4911/20000)⟩, ⟨16, true, (109249/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨45, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 17, 19, 22, 23, 28, 30, 32, 33, 45, 47, 48, 49, 50, 51, 52, 54, 55, 57, 58, 59, 60, 61, 63, 64, 66, 67, 69, 70, 71, 72, 74, 75, 76, 77, 80] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 20, [26, 43, 9], ⟨17, false, (245137/500000)⟩⟩, ⟨.polynomial 21, [44, 7, 32], ⟨46, true, (292077/1000000)⟩⟩, ⟨.polynomial 46, [21, 8, 31], ⟨17, true, (154163/500000)⟩⟩, ⟨.polynomial 25, [19, 8, 34], ⟨246, true, (8567/25000)⟩⟩, ⟨.polynomial 47, [41, 9, 7], ⟨256, true, (316579/1000000)⟩⟩, ⟨.polynomial 26, [41, 10, 34], ⟨127, true, (75289/250000)⟩⟩, ⟨.polynomial 28, [17, 23], ⟨248, true, (130853/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,1, false⟩, [33, 15, 26, 5, 33], ⟨16, false, (145357/500000)⟩⟩]
def state47 : List Endpoint := [⟨16, false, (145357/500000)⟩, ⟨248, true, (130853/1000000)⟩, ⟨127, true, (75289/250000)⟩, ⟨256, true, (316579/1000000)⟩, ⟨246, true, (8567/25000)⟩, ⟨17, true, (154163/500000)⟩, ⟨46, true, (292077/1000000)⟩, ⟨17, false, (245137/500000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [34, 16, 27, 6, 54, 18, 20], ⟨236, true, (1777/8000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [35, 18, 6, 52, 55, 19, 21], ⟨237, true, (151501/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,1, false⟩, [10, 41, 16, 53, 54, 18], ⟨147, true, (169721/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,1, true⟩, [36, 29, 51, 9, 55, 52], ⟨16, true, (5463/50000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 5,1, true⟩, [37, 30, 52, 10, 36, 32, 42], ⟨156, false, (77433/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [36, 47, 49, 4, 23, 35], ⟨246, false, (60963/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [36, 22, 50, 10, 52, 35], ⟨256, false, (142561/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [1, 46, 20, 31, 29, 48, 22], ⟨157, true, (27731/125000)⟩⟩]
def state48 : List Endpoint := [⟨157, true, (27731/125000)⟩, ⟨256, false, (142561/250000)⟩, ⟨246, false, (60963/100000)⟩, ⟨156, false, (77433/200000)⟩, ⟨16, true, (5463/50000)⟩, ⟨147, true, (169721/1000000)⟩, ⟨237, true, (151501/1000000)⟩, ⟨236, true, (1777/8000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 5,1, true⟩, [37, 0, 10, 53, 37], ⟨157, false, (222587/500000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [2, 20, 22, 54, 10, 49, 28], ⟨478, true, (34461/250000)⟩⟩]
def state49 : List Endpoint := [⟨478, true, (34461/250000)⟩, ⟨157, false, (222587/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-405277/1000000),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-715973/1000000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-169533/500000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-40799/100000),[])]
def factor5 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-708253/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-1777/8000),[])]
def factor9 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-323839/1000000),[])]
def factor10 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-5463/50000),[])]
def factor11 : Polynomial := [(-1,[5, 6]), (1,[0, 6]), ((145357/500000),[])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-187941/1000000),[])]
def factor14 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-151501/1000000),[])]
def factor15 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-34461/250000),[])]
def factor16 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-154163/500000),[])]
def factor17 : Polynomial := [(-1,[5, 8]), (1,[0, 8]), ((245137/500000),[])]
def factor18 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-27731/125000),[])]
def factor19 : Polynomial := [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8]), ((222587/500000),[])]
def factor20 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-169721/1000000),[])]
def factor21 : Polynomial := [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6]), ((77433/200000),[])]
def factor22 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-316579/1000000),[])]
def factor27 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-292077/1000000),[])]
def factor28 : Polynomial := [(1,[2]),(-1,[4])]
def factor29 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
namespace CoordinateRelation31
def terms : SignedPoly := earSupportTerms (3,8,4,5,0) true (323761/250000)
end CoordinateRelation31
def factor31 : Polynomial := [((220/251),[2, 11]), ((26264011/62750000),[0, 2]), ((-26264011/62750000),[0, 10]), ((-323761/250000),[4, 11]), ((323761/250000),[10]), ((-323761/250000),[2])]
def factor32 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-313247/1000000),[])]
def factor33 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor34 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[4]),(-1,[3])]
def factor43 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state49, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (405277/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((405277/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (715973/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((715973/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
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
  · have he := hb (⟨59, true, (169533/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((169533/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (40799/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((40799/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨125, true, (708253/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((708253/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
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
  · have he := hb (⟨236, true, (1777/8000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((1777/8000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (323839/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((323839/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (5463/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((5463/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, false, (145357/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,1,6)) ≤ (((145357/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (187941/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((187941/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (151501/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((151501/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (34461/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((34461/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (154163/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((154163/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, false, (245137/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,1,7)) ≤ (((245137/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (27731/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((27731/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, false, (222587/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,1,7)) ≤ (((222587/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (169721/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((169721/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, false, (77433/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,1,6)) ≤ (((77433/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (316579/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((316579/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (292077/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((292077/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := ear_support_clause hs 3 8 4 5 0 true (3049/10000) (3049/10000) (2641/5000) (323761/250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨458, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,0) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨45, true, (279/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation31.terms) hs (by decide +kernel) hr
    have hU := hb (⟨35, false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,3,5)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,3,8)) :=
      Bracket.read_sound (b := (0,3,8)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,3,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor31
    norm_num [CoordinateRelation31.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨25, true, (313247/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((313247/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((67763/500000),(22771/125000)), ((11747/62500),(5682/15625)), ((378389/500000),(874153/1000000)), ((129473/250000),(874153/1000000)), ((378389/500000),(874153/1000000)), ((829369/1000000),(875771/1000000)), ((80791/500000),(292693/1000000)), ((97827/200000),(611169/1000000)), ((104099/250000),(149851/250000)), ((196607/500000),(321317/500000)), ((225109/250000),1), ((67763/500000),(489923/1000000)), ((62817/500000),(164559/500000)), ((960207/1000000),1)]

def box0 : Box := [((31/251),(36499/200000)), ((31/251),(31657/55000)), ((21529/40000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((163501/200000),(220/251)), ((31/251),(110777/200000)), ((43301/200000),(161721/250000)), ((370523/1000000),(220/251)), ((147967/1000000),(184509/250000)), ((702049/1000000),1), ((31/251),(558181/1000000)), ((31/251),(533449/1000000)), ((876643/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(41411/100000)⟩, ⟨0,2,true,(21529/40000)⟩, ⟨0,5,true,(58589/100000)⟩, ⟨1,0,false,(52849/200000)⟩, ⟨1,12,false,(533449/1000000)⟩, ⟨1,13,true,(876643/1000000)⟩, ⟨2,0,false,(36499/200000)⟩, ⟨2,5,true,(163501/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsR.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(36499/200000)), ((31/251),(82203/200000)), ((117797/200000),(220/251)), ((23343/55000),(220/251)), ((93767/125000),(220/251)), ((163501/200000),(220/251)), ((31/251),(110777/200000)), ((43301/200000),(161721/250000)), ((370523/1000000),(220/251)), ((147967/1000000),(184509/250000)), ((150601/200000),1), ((31/251),(558181/1000000)), ((31/251),(91723/250000)), ((237331/250000),1)]
def cutGroup1 : List Cut := [⟨3,4,true,(510349/1000000)⟩, ⟨3,12,false,(489651/1000000)⟩, ⟨4,1,false,(82203/200000)⟩, ⟨4,2,true,(117797/200000)⟩, ⟨5,4,true,(93767/125000)⟩, ⟨6,10,true,(150601/200000)⟩, ⟨7,12,false,(91723/250000)⟩, ⟨7,13,true,(237331/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(36499/200000)), ((31/251),(82203/200000)), ((117797/200000),(220/251)), ((108147/250000),(220/251)), ((93767/125000),(220/251)), ((163501/200000),(220/251)), ((145101/1000000),(457811/1000000)), ((155723/500000),(625289/1000000)), ((370523/1000000),(220/251)), ((201199/1000000),(184509/250000)), ((150601/200000),1), ((31/251),(31689/62500)), ((31/251),(91723/250000)), ((237331/250000),1)]
def cutGroup2 : List Cut := [⟨8,7,true,(294991/1000000)⟩, ⟨9,3,true,(108147/250000)⟩, ⟨9,11,false,(31689/62500)⟩, ⟨10,6,true,(145101/1000000)⟩, ⟨11,6,false,(457811/1000000)⟩, ⟨12,7,false,(625289/1000000)⟩, ⟨13,7,true,(155723/500000)⟩, ⟨14,9,true,(201199/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(36499/200000)), ((31/251),(82203/200000)), ((117797/200000),(220/251)), ((108147/250000),(220/251)), ((93767/125000),(220/251)), ((163501/200000),(220/251)), ((145101/1000000),(457811/1000000)), ((336679/1000000),(625289/1000000)), ((409469/1000000),(772073/1000000)), ((323663/1000000),(140147/200000)), ((150601/200000),1), ((31/251),(31689/62500)), ((31/251),(91723/250000)), ((237331/250000),1)]
def cutGroup3 : List Cut := [⟨15,8,false,(408469/500000)⟩, ⟨16,8,true,(409469/1000000)⟩, ⟨17,8,false,(772073/1000000)⟩, ⟨18,9,false,(366089/500000)⟩, ⟨19,9,true,(323663/1000000)⟩, ⟨20,9,false,(353387/500000)⟩, ⟨21,7,true,(336679/1000000)⟩, ⟨22,9,false,(140147/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(36499/200000)), ((31/251),(91723/250000)), ((93767/125000),(220/251)), ((108147/250000),(220/251)), ((93767/125000),(220/251)), ((163501/200000),(220/251)), ((145101/1000000),(77099/200000)), ((460431/1000000),(625289/1000000)), ((409469/1000000),(644193/1000000)), ((68613/200000),(140147/200000)), ((150601/200000),1), ((31/251),(31689/62500)), ((31/251),(91723/250000)), ((237331/250000),1)]
def cutGroup4 : List Cut := [⟨23,6,false,(395679/1000000)⟩, ⟨23,7,true,(374711/1000000)⟩, ⟨24,9,true,(68613/200000)⟩, ⟨25,8,false,(644193/1000000)⟩, ⟨26,6,false,(77099/200000)⟩, ⟨27,7,true,(460431/1000000)⟩, ⟨28,2,true,(93767/125000)⟩, ⟨29,1,false,(91723/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(36499/200000)), ((187511/1000000),(91723/250000)), ((93767/125000),(874581/1000000)), ((507183/1000000),(220/251)), ((756353/1000000),(220/251)), ((163501/200000),(220/251)), ((145101/1000000),(77099/200000)), ((460431/1000000),(625289/1000000)), ((409469/1000000),(644193/1000000)), ((68613/200000),(140147/200000)), ((781323/1000000),1), ((134981/1000000),(126073/250000)), ((31/251),(91723/250000)), ((237331/250000),1)]
def cutGroup5 : List Cut := [⟨30,3,true,(123927/250000)⟩, ⟨30,11,false,(126073/250000)⟩, ⟨31,10,true,(781323/1000000)⟩, ⟨32,1,true,(187511/1000000)⟩, ⟨33,11,true,(134981/1000000)⟩, ⟨5,4,true,(756353/1000000)⟩, ⟨6,2,false,(874581/1000000)⟩, ⟨6,3,true,(507183/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31/251),(36499/200000)), ((187511/1000000),(91723/250000)), ((93767/125000),(874581/1000000)), ((507183/1000000),(220/251)), ((756353/1000000),(220/251)), ((163501/200000),(220/251)), ((7679/50000),(309051/1000000)), ((460431/1000000),(31237/50000)), ((409469/1000000),(644193/1000000)), ((373609/1000000),(66293/100000)), ((894719/1000000),1), ((134981/1000000),(497691/1000000)), ((31/251),(91723/250000)), ((237331/250000),1)]
def cutGroup6 : List Cut := [⟨6,10,true,(894719/1000000)⟩, ⟨9,11,false,(497691/1000000)⟩, ⟨12,6,false,(309051/1000000)⟩, ⟨12,7,false,(31237/50000)⟩, ⟨34,9,true,(367811/1000000)⟩, ⟨22,9,false,(66293/100000)⟩, ⟨24,9,true,(373609/1000000)⟩, ⟨35,6,true,(7679/50000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((135357/1000000),(36499/200000)), ((187511/1000000),(182489/500000)), ((756353/1000000),(874581/1000000)), ((507183/1000000),(220/251)), ((756353/1000000),(874581/1000000)), ((163501/200000),(220/251)), ((6319/40000),(309051/1000000)), ((238097/500000),(31237/50000)), ((409469/1000000),(611723/1000000)), ((373609/1000000),(66293/100000)), ((894719/1000000),1), ((135357/1000000),(497691/1000000)), ((31/251),(91723/250000)), ((237331/250000),1)]
def cutGroup7 : List Cut := [⟨25,8,false,(611723/1000000)⟩, ⟨36,6,true,(6319/40000)⟩, ⟨27,7,true,(238097/500000)⟩, ⟨28,2,true,(756353/1000000)⟩, ⟨28,4,false,(874581/1000000)⟩, ⟨29,0,true,(135357/1000000)⟩, ⟨29,1,false,(182489/500000)⟩, ⟨37,11,true,(135357/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((135357/1000000),(36499/200000)), ((187511/1000000),(182489/500000)), ((756353/1000000),(437259/500000)), ((8079/15625),(109521/125000)), ((756353/1000000),(437259/500000)), ((163501/200000),(109521/125000)), ((6319/40000),(309051/1000000)), ((238097/500000),(31237/50000)), ((409469/1000000),(611723/1000000)), ((373609/1000000),(66293/100000)), ((894719/1000000),1), ((135357/1000000),(98959/200000)), ((62769/500000),(72983/200000)), ((237331/250000),1)]
def cutGroup8 : List Cut := [⟨30,2,false,(437259/500000)⟩, ⟨30,3,true,(8079/15625)⟩, ⟨30,11,false,(98959/200000)⟩, ⟨38,4,false,(437259/500000)⟩, ⟨39,3,false,(109521/125000)⟩, ⟨40,5,false,(109521/125000)⟩, ⟨40,12,false,(72983/200000)⟩, ⟨41,12,true,(62769/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((135369/1000000),(22771/125000)), ((11747/62500),(72983/200000)), ((756353/1000000),(437259/500000)), ((8079/15625),(437259/500000)), ((378389/500000),(437259/500000)), ((829369/1000000),(109521/125000)), ((6319/40000),(309051/1000000)), ((238097/500000),(31237/50000)), ((409469/1000000),(611723/1000000)), ((373609/1000000),(66293/100000)), ((894719/1000000),1), ((4233/31250),(98959/200000)), ((62769/500000),(72983/200000)), ((237331/250000),1)]
def cutGroup9 : List Cut := [⟨42,3,false,(437259/500000)⟩, ⟨43,0,true,(135369/1000000)⟩, ⟨43,1,false,(72983/200000)⟩, ⟨32,1,true,(11747/62500)⟩, ⟨2,0,false,(22771/125000)⟩, ⟨2,5,true,(829369/1000000)⟩, ⟨33,11,true,(4233/31250)⟩, ⟨5,4,true,(378389/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((135369/1000000),(22771/125000)), ((11747/62500),(72983/200000)), ((756353/1000000),(174833/200000)), ((103431/200000),(437259/500000)), ((378389/500000),(437259/500000)), ((829369/1000000),(109479/125000)), ((6319/40000),(309051/1000000)), ((238097/500000),(31237/50000)), ((409469/1000000),(611723/1000000)), ((373609/1000000),(66293/100000)), ((225109/250000),1), ((4233/31250),(489923/1000000)), ((62769/500000),(329483/1000000)), ((960207/1000000),1)]
def cutGroup10 : List Cut := [⟨6,2,false,(174833/200000)⟩, ⟨6,3,true,(103431/200000)⟩, ⟨6,10,true,(225109/250000)⟩, ⟨6,11,false,(492819/1000000)⟩, ⟨7,5,false,(109479/125000)⟩, ⟨7,12,false,(329483/1000000)⟩, ⟨7,13,true,(960207/1000000)⟩, ⟨9,11,false,(489923/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((135369/1000000),(22771/125000)), ((11747/62500),(72983/200000)), ((756353/1000000),(174833/200000)), ((103431/200000),(437259/500000)), ((378389/500000),(437259/500000)), ((829369/1000000),(109479/125000)), ((80791/500000),(292693/1000000)), ((97827/200000),(611169/1000000)), ((104099/250000),(149851/250000)), ((196607/500000),(321317/500000)), ((225109/250000),1), ((4233/31250),(489923/1000000)), ((62769/500000),(329483/1000000)), ((960207/1000000),1)]
def cutGroup11 : List Cut := [⟨12,6,false,(292693/1000000)⟩, ⟨12,7,false,(611169/1000000)⟩, ⟨16,8,true,(104099/250000)⟩, ⟨34,9,true,(196607/500000)⟩, ⟨22,9,false,(321317/500000)⟩, ⟨25,8,false,(149851/250000)⟩, ⟨36,6,true,(80791/500000)⟩, ⟨27,7,true,(97827/200000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((67763/500000),(22771/125000)), ((11747/62500),(5682/15625)), ((378389/500000),(874153/1000000)), ((129473/250000),(437259/500000)), ((378389/500000),(874153/1000000)), ((829369/1000000),(109479/125000)), ((80791/500000),(292693/1000000)), ((97827/200000),(611169/1000000)), ((104099/250000),(149851/250000)), ((196607/500000),(321317/500000)), ((225109/250000),1), ((67763/500000),(489923/1000000)), ((62769/500000),(329483/1000000)), ((960207/1000000),1)]
def cutGroup12 : List Cut := [⟨28,2,true,(378389/500000)⟩, ⟨28,4,false,(174833/200000)⟩, ⟨29,0,true,(67763/500000)⟩, ⟨29,1,false,(5682/15625)⟩, ⟨37,11,true,(67763/500000)⟩, ⟨30,2,false,(874153/1000000)⟩, ⟨30,3,true,(129473/250000)⟩, ⟨38,4,false,(874153/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨40,5,false,(875771/1000000)⟩, ⟨40,12,false,(164559/500000)⟩, ⟨41,12,true,(62817/500000)⟩, ⟨42,3,false,(874153/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state49, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBFQ hBHP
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
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  exact coordinate_bounds p hbox hs hstate49


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (2,5,7) true, Bracket.fact (2,1,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,9) true :: Bracket.fact (2,5,7) true :: Bracket.fact (2,1,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-58892249079/250000000000))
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
            [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6])] ((-20885566879/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,6) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((4166323191/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,5,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-21553084807/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-305641439107/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((10090839471/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((-17349170551/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-46684760171/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-27217804571/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-3928944269/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-4014167391/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-92817/200000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,5,6) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-78687/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,5,7) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-59882018259/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,6,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-231294258323/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,6,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-8514932021/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,7,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-292577768343/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-65805671313/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (5,7,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((6607853999/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (1,6,8) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-132664957297/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb20 := (Bracket.fact (6,8,9) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨158, false, (777155939979/1000000000000)⟩, ⟨156, false, (74867995601/200000000000)⟩, ⟨145, false, (442909553981/1000000000000)⟩, ⟨378, false, (161531848667/500000000000)⟩, ⟨135, false, (874153/1000000)⟩, ⟨134, false, (218636633299/250000000000)⟩, ⟨345, false, (121611/500000)⟩, ⟨258, false, (183739321881/250000000000)⟩, ⟨256, false, (102814166069/200000000000)⟩, ⟨125, false, (162146694871/200000000000)⟩, ⟨246, false, (282777607793/500000000000)⟩, ⟨124, false, (27358340427/31250000000)⟩, ⟨123, false, (600954935971/1000000000000)⟩, ⟨235, false, (686201/1000000)⟩, ⟨17, false, (22185290699/50000000000)⟩, ⟨59, false, (323537607003/500000000000)⟩, ⟨58, false, (432237/500000)⟩, ⟨15, false, (129417477497/200000000000)⟩, ⟨49, false, (204108957489/250000000000)⟩, ⟨46, false, (103464884247/250000000000)⟩, ⟨14, false, (148049/200000)⟩, ⟨39, false, (80028658659/100000000000)⟩, ⟨13, false, (129417477497/200000000000)⟩, ⟨35, false, (874153/1000000)⟩, ⟨34, false, (157413752741/200000000000)⟩, ⟨29, false, (17948414361/50000000000)⟩, ⟨12, false, (420607209/1562500000)⟩, ⟨25, false, (11416141871/25000000000)⟩, ⟨23, false, (15625482971/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (122108211477/1000000000000)⟩, ⟨145, true, (31363366701/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (378389/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (557090446019/1000000000000)⟩, ⟨345, true, (125847/1000000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (57335971777/200000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (11189078311/15625000000)⟩, ⟨245, true, (38018504547/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (3845872851/20000000000)⟩, ⟨235, true, (39313/100000)⟩, ⟨234, true, (5089972049/25000000000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (145690769909/250000000000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (52288015991/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (244893739189/500000000000)⟩, ⟨49, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (279/1000)⟩, ⟨14, true, (347/500)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (305844646427/500000000000)⟩, ⟨38, true, (15254061167/125000000000)⟩, ⟨36, true, (130870471051/500000000000)⟩, ⟨13, true, (244893739189/500000000000)⟩, ⟨35, true, (378389/500000)⟩, ⟨34, true, (106223044187/250000000000)⟩, ⟨28, true, (15254061167/125000000000)⟩, ⟨27, true, (13108182409/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (7602670147/62500000000)⟩, ⟨24, true, (6481014201/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (777155939979/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((777155939979/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (74867995601/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((74867995601/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (442909553981/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((442909553981/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (161531848667/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((161531848667/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (874153/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((874153/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (218636633299/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((218636633299/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (121611/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((121611/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (183739321881/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((183739321881/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,6) true (102814166069/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 true
              [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((102814166069/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (162146694871/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((162146694871/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,6) true (282777607793/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 true
              [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3])] ((282777607793/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (27358340427/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((27358340427/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (600954935971/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((600954935971/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (686201/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((686201/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (22185290699/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((22185290699/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (323537607003/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((323537607003/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (432237/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((432237/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (129417477497/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((129417477497/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (204108957489/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((204108957489/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,6) true (103464884247/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 6 true
              [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((103464884247/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (148049/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((148049/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (80028658659/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((80028658659/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (129417477497/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((129417477497/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (874153/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((874153/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (157413752741/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((157413752741/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (17948414361/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((17948414361/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (420607209/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((420607209/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (11416141871/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((11416141871/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (15625482971/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((15625482971/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (122108211477/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-122108211477/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (31363366701/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31363366701/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (378389/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-378389/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (557090446019/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-557090446019/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (125847/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-125847/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,8) false (57335971777/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 true
              [(1,[4, 11]), (-1,[1, 11]), (-1,[10]), (1,[1])] ((-57335971777/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (11189078311/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-11189078311/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (38018504547/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-38018504547/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,6) true (3845872851/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-3845872851/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,5) true (39313/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-39313/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,4) true (5089972049/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-5089972049/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,8) false (145690769909/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 true
              [(-1,[5, 10]), (1,[0, 10])] ((-145690769909/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (52288015991/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-52288015991/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,1) true (244893739189/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 false
              [(-1,[4, 5]), (1,[0, 4])] ((-244893739189/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (305844646427/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-305844646427/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (15254061167/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-15254061167/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (130870471051/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-130870471051/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,1) true (244893739189/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 false
              [(-1,[2, 5]), (1,[0, 2])] ((-244893739189/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (378389/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-378389/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (106223044187/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-106223044187/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (15254061167/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-15254061167/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (13108182409/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-13108182409/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,1) true (7602670147/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 false
              [(-1,[1, 5]), (1,[0, 1])] ((-7602670147/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (6481014201/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-6481014201/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,1,6,9⟩
def clause : Clause := [[(-1,[14, 69]), (-1,[46, 19]), (1,[49, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,1,7⟩
def clause : Clause := [[(-1,[245, 127]), (-1,[124, 257]), (1,[247, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,6,7,8⟩
def clause : Clause := [[(1,[46, 478]), (-1,[47, 468]), (-1,[48, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(1,[25, 457]), (-1,[45, 257]), (-1,[57, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,0,4,1,7⟩
def clause : Clause := [[(-1,[46, 167]), (-1,[16, 467]), (1,[67, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(-1,[247, 167]), (-1,[127, 467]), (1,[267, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 1 4 6 7 8
def clause : Clause := [[(-1,[467, 18]), (-1,[678, 14]), (-1,[478, 16]), (1,[468, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 5 4 6 7 8
def clause : Clause := [[(-1,[467, 258]), (-1,[678, 245]), (1,[478, 256]), (-1,[468, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 2 5 7
def clause : Clause := [[(-1,[25, 137]), (-1,[257, 13]), (-1,[57, 123]), (1,[27, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (1,[469, 13]), (-1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 4 5 6 7
def clause : Clause := [[(-1,[456, 137]), (1,[567, 134]), (-1,[467, 135]), (-1,[457, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 0 4 5 1
def clause : Clause := [[(-1,[45, 167]), (-1,[145, 67]), (-1,[15, 467]), (1,[14, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 0 4 1 9
def clause : Clause := [[(1,[14, 679]), (-1,[149, 67]), (-1,[19, 467]), (-1,[49, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(1,[46]), (-1,[67]), (-1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (-1,[478]), (1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.supportQuad (4,0,1,9) [6, 7] false 2
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.supportPent (7,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,4,9)]), (-1,[(4,6,7)]), (-1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,5,1)]), (-1,[(5,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨4,0,5,6,7⟩
def clause : Clause := [[(-1,[45, 467]), (1,[46, 457]), (-1,[47, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨4,0,1,6,7⟩
def clause : Clause := [[(-1,[14, 467]), (1,[46, 147]), (-1,[47, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(-1,[246, 167]), (-1,[126, 467]), (1,[267, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 0 9 4 1 6 7
def clause : Clause := [[(1,[146, 79]), (-1,[167, 49]), (-1,[467, 19]), (-1,[147, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (-1,[167, 245]), (-1,[467, 125]), (1,[147, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 1 6 0 2 5 7
def clause : Clause := [[(-1,[25, 167]), (-1,[257, 16]), (-1,[57, 126]), (1,[27, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [[(1,[23]), (1,[35]), (-1,[25]), (-1,[235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [[(1,[27, 157]), (-1,[57, 127]), (-1,[17, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (-1,[57, 147]), (1,[17, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨6,0,4,1,9⟩
def clause : Clause := [[(-1,[46, 169]), (1,[16, 469]), (-1,[69, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,3,5,1)
def clause : Clause := [[(1,[235]), (1,[125]), (-1,[123]), (-1,[135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (4,0,1,9) [6, 7] false 2 (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C37.terms (by
      have hS := p.triangle_spread (i := 0) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 0) (W 4) (W 9) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have hS := p.triangle_spread (i := 1) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 5) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [75, 61, 48], ⟨25, true, (58173/200000)⟩⟩, ⟨.polynomial 1, [21, 66, 61], ⟨146, false, (356669/1000000)⟩⟩, ⟨.polynomial 2, [22, 66, 61], ⟨147, false, (73649/200000)⟩⟩, ⟨.polynomial 3, [56, 49, 43], ⟨123, true, (378293/1000000)⟩⟩, ⟨.polynomial 4, [70, 60, 69, 61, 22], ⟨16, true, (55417/500000)⟩⟩, ⟨.polynomial 5, [56, 50, 55, 53, 14], ⟨247, true, (147561/1000000)⟩⟩, ⟨.polynomial 6, [78, 48, 75, 50, 30], ⟨358, true, (108933/1000000)⟩⟩, ⟨.polynomial 7, [80, 43, 74, 49, 13], ⟨48, true, (33643/125000)⟩⟩]
def state0 : List Endpoint := [⟨48, true, (33643/125000)⟩, ⟨358, true, (108933/1000000)⟩, ⟨247, true, (147561/1000000)⟩, ⟨16, true, (55417/500000)⟩, ⟨123, true, (378293/1000000)⟩, ⟨147, false, (73649/200000)⟩, ⟨146, false, (356669/1000000)⟩, ⟨25, true, (58173/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [72, 41, 0, 42, 27], ⟨478, true, (4927/40000)⟩⟩, ⟨.polynomial 9, [81, 57, 70, 63, 36], ⟨357, true, (234189/1000000)⟩⟩, ⟨.polynomial 10, [77, 58, 71, 61, 37], ⟨457, true, (47767/500000)⟩⟩, ⟨.polynomial 11, [77, 43, 68, 49, 28], ⟨149, true, (29443/250000)⟩⟩, ⟨.polynomial 12, [62, 52, 58, 55, 24], ⟨146, true, (197031/1000000)⟩⟩, ⟨.polynomial 13, [62, 53, 59, 54, 25], ⟨156, true, (224513/1000000)⟩⟩, ⟨.polynomial 14, [55, 44, 54, 46, 15], ⟨139, true, (52779/250000)⟩⟩, ⟨.polynomial 15, [80, 46, 10, 49, 13], ⟨67, true, (101647/1000000)⟩⟩]
def state1 : List Endpoint := [⟨67, true, (101647/1000000)⟩, ⟨139, true, (52779/250000)⟩, ⟨156, true, (224513/1000000)⟩, ⟨146, true, (197031/1000000)⟩, ⟨149, true, (29443/250000)⟩, ⟨457, true, (47767/500000)⟩, ⟨357, true, (234189/1000000)⟩, ⟨478, true, (4927/40000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [10, 47, 61, 50, 13], ⟨267, true, (107727/1000000)⟩⟩, ⟨.polynomial 17, [13, 82, 57, 95, 63, 90, 37], ⟨236, true, (44403/200000)⟩⟩, ⟨.polynomial 18, [58, 81, 48, 91, 3, 83, 38], ⟨369, true, (220141/1000000)⟩⟩, ⟨.polynomial 19, [53, 77, 48, 85, 10, 14, 33], ⟨468, true, (2387/8000)⟩⟩, ⟨.polynomial 20, [54, 67, 49, 71, 0, 68, 28], ⟨478, true, (140231/1000000)⟩⟩, ⟨.polynomial 21, [20, 60, 69, 92, 82, 17, 25], ⟨27, true, (61649/500000)⟩⟩, ⟨.polynomial 22, [87, 7, 78, 65, 85, 62, 44], ⟨469, true, (270833/1000000)⟩⟩, ⟨.polynomial 23, [60, 62, 57, 64, 12, 63, 28], ⟨567, true, (5181/50000)⟩⟩]
def state2 : List Endpoint := [⟨567, true, (5181/50000)⟩, ⟨469, true, (270833/1000000)⟩, ⟨27, true, (61649/500000)⟩, ⟨478, true, (140231/1000000)⟩, ⟨468, true, (2387/8000)⟩, ⟨369, true, (220141/1000000)⟩, ⟨236, true, (44403/200000)⟩, ⟨267, true, (107727/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [96, 53, 17, 8, 93, 0, 40], ⟨367, true, (2177/20000)⟩⟩, ⟨.polynomial 25, [92, 56, 63, 9, 87, 59, 45], ⟨567, true, (28453/250000)⟩⟩, ⟨.polynomial 26, [14, 10, 83, 60, 89, 57, 46], ⟨679, true, (23009/200000)⟩⟩, ⟨.polynomial 27, [5, 88, 75], ⟨25, true, (154649/500000)⟩⟩, ⟨.polynomial 28, [92, 89, 17], ⟨45, true, (140767/500000)⟩⟩, ⟨.polynomial 29, [93, 13, 63], ⟨46, true, (287647/1000000)⟩⟩, ⟨.polynomial 30, [12, 76, 70], ⟨123, true, (81603/200000)⟩⟩, ⟨.polynomial 31, [25, 14, 65], ⟨246, true, (5442/15625)⟩⟩]
def state3 : List Endpoint := [⟨246, true, (5442/15625)⟩, ⟨123, true, (81603/200000)⟩, ⟨46, true, (287647/1000000)⟩, ⟨45, true, (140767/500000)⟩, ⟨25, true, (154649/500000)⟩, ⟨679, true, (23009/200000)⟩, ⟨567, true, (28453/250000)⟩, ⟨367, true, (2177/20000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [41, 78, 18], ⟨256, false, (493221/1000000)⟩⟩, ⟨.polynomial 33, [79, 16, 64], ⟨127, true, (293727/1000000)⟩⟩, ⟨.polynomial 34, [68, 13, 63], ⟨468, true, (326231/1000000)⟩⟩, ⟨.polynomial 35, [98, 55], ⟨149, true, (121279/1000000)⟩⟩, ⟨.polynomial 36, [26, 39], ⟨578, true, (20029/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,1, false⟩, [64, 85, 98, 15, 63, 54], ⟨17, false, (21917/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,9, false⟩, [65, 86, 99, 16, 63, 53], ⟨79, false, (456617/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [60, 20, 95, 109, 10, 83, 74], ⟨456, true, (74339/500000)⟩⟩]
def state4 : List Endpoint := [⟨456, true, (74339/500000)⟩, ⟨79, false, (456617/1000000)⟩, ⟨17, false, (21917/50000)⟩, ⟨578, true, (20029/125000)⟩, ⟨149, true, (121279/1000000)⟩, ⟨468, true, (326231/1000000)⟩, ⟨127, true, (293727/1000000)⟩, ⟨256, false, (493221/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨456, true, (74339/500000)⟩, ⟨79, false, (456617/1000000)⟩, ⟨17, false, (21917/50000)⟩, ⟨578, true, (20029/125000)⟩, ⟨149, true, (121279/1000000)⟩, ⟨468, true, (326231/1000000)⟩, ⟨127, true, (293727/1000000)⟩, ⟨256, false, (493221/1000000)⟩, ⟨246, true, (5442/15625)⟩, ⟨123, true, (81603/200000)⟩, ⟨46, true, (287647/1000000)⟩, ⟨45, true, (140767/500000)⟩, ⟨25, true, (154649/500000)⟩, ⟨679, true, (23009/200000)⟩, ⟨567, true, (28453/250000)⟩, ⟨367, true, (2177/20000)⟩, ⟨469, true, (270833/1000000)⟩, ⟨267, true, (107727/1000000)⟩, ⟨67, true, (101647/1000000)⟩, ⟨156, true, (224513/1000000)⟩, ⟨146, true, (197031/1000000)⟩, ⟨357, true, (234189/1000000)⟩, ⟨358, true, (108933/1000000)⟩, ⟨247, true, (147561/1000000)⟩, ⟨16, true, (55417/500000)⟩, ⟨158, false, (777155939979/1000000000000)⟩, ⟨145, false, (442909553981/1000000000000)⟩, ⟨135, false, (874153/1000000)⟩, ⟨258, false, (183739321881/250000000000)⟩, ⟨125, false, (162146694871/200000000000)⟩, ⟨246, false, (282777607793/500000000000)⟩, ⟨124, false, (27358340427/31250000000)⟩, ⟨123, false, (600954935971/1000000000000)⟩, ⟨235, false, (686201/1000000)⟩, ⟨58, false, (432237/500000)⟩, ⟨15, false, (129417477497/200000000000)⟩, ⟨49, false, (204108957489/250000000000)⟩, ⟨46, false, (103464884247/250000000000)⟩, ⟨14, false, (148049/200000)⟩, ⟨39, false, (80028658659/100000000000)⟩, ⟨13, false, (129417477497/200000000000)⟩, ⟨35, false, (874153/1000000)⟩, ⟨34, false, (157413752741/200000000000)⟩, ⟨25, false, (11416141871/25000000000)⟩, ⟨23, false, (15625482971/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31363366701/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (378389/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (557090446019/1000000000000)⟩, ⟨345, true, (125847/1000000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (11189078311/15625000000)⟩, ⟨245, true, (38018504547/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (5089972049/25000000000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (244893739189/500000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨39, true, (305844646427/500000000000)⟩, ⟨38, true, (15254061167/125000000000)⟩, ⟨35, true, (378389/500000)⟩, ⟨34, true, (106223044187/250000000000)⟩, ⟨28, true, (15254061167/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (7602670147/62500000000)⟩, ⟨24, true, (6481014201/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 23, 24, 26, 27, 30, 33, 34, 35, 40, 42, 44, 47, 49, 50, 51, 52, 53, 56, 57, 58, 59, 60, 61, 62, 63, 64, 67, 68, 69, 70, 71, 72, 74, 75, 76, 78, 80, 81, 82, 83, 84, 86, 88, 89, 90, 91, 92, 95, 96, 97, 101, 102, 104, 106, 108, 109, 112, 113, 114, 116, 117, 118, 119] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [38, 20, 24, 10, 79, 64, 9], ⟨236, true, (231969/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,5, false⟩, [38, 50, 19, 70, 12, 1], ⟨457, true, (48337/500000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,1, false⟩, [39, 51, 20, 71, 72, 22], ⟨147, true, (200227/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,3, false⟩, [39, 19, 68, 13, 77, 74], ⟨36, true, (263909/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,1, true⟩, [40, 20, 69, 14, 74, 70], ⟨16, true, (111819/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 5,1, true⟩, [41, 21, 70, 15, 40, 31, 53], ⟨156, false, (181541/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,1, false⟩, [8, 53, 24, 1, 76, 3], ⟨146, true, (198319/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 0,4, true⟩, [39, 60, 65, 6, 85, 81, 45], ⟨46, false, (206643/500000)⟩⟩]
def state5 : List Endpoint := [⟨46, false, (206643/500000)⟩, ⟨146, true, (198319/1000000)⟩, ⟨156, false, (181541/500000)⟩, ⟨16, true, (111819/1000000)⟩, ⟨36, true, (263909/1000000)⟩, ⟨147, true, (200227/1000000)⟩, ⟨457, true, (48337/500000)⟩, ⟨236, true, (231969/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 3,5, true⟩, [40, 61, 66, 7, 41, 35], ⟨356, false, (709789/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,8, false⟩, [40, 2, 67, 17, 37, 60, 34], ⟨568, false, (675161/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [40, 59, 27, 33, 70, 62, 29], ⟨157, true, (244791/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [40, 0, 17, 70, 73, 72], ⟨247, true, (75507/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [3, 26, 27, 33, 67, 63, 17], ⟨478, true, (5311/31250)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [3, 58, 16, 27, 25, 89, 88], ⟨27, true, (127687/1000000)⟩⟩, ⟨.polynomial 37, [63, 27], ⟨49, true, (142979/200000)⟩⟩, ⟨.polynomial 38, [29, 62], ⟨125, true, (356831/500000)⟩⟩]
def state6 : List Endpoint := [⟨125, true, (356831/500000)⟩, ⟨49, true, (142979/200000)⟩, ⟨27, true, (127687/1000000)⟩, ⟨478, true, (5311/31250)⟩, ⟨247, true, (75507/500000)⟩, ⟨157, true, (244791/1000000)⟩, ⟨568, false, (675161/1000000)⟩, ⟨356, false, (709789/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 0, [2, 83, 75], ⟨25, true, (313687/1000000)⟩⟩, ⟨.polynomial 39, [86, 84, 15], ⟨45, true, (141337/500000)⟩⟩, ⟨.polynomial 1, [56, 28, 13], ⟨146, false, (340779/1000000)⟩⟩, ⟨.polynomial 3, [18, 77, 72], ⟨123, true, (417969/1000000)⟩⟩, ⟨.polynomial 40, [8, 37, 69], ⟨246, true, (351741/1000000)⟩⟩, ⟨.polynomial 41, [70, 8, 66], ⟨468, true, (22247/62500)⟩⟩, ⟨.polynomial 42, [4, 71, 91, 22, 14], ⟨457, true, (19413/200000)⟩⟩, ⟨.polynomial 43, [93, 72, 92, 16, 15], ⟨147, true, (100397/500000)⟩⟩]
def state7 : List Endpoint := [⟨147, true, (100397/500000)⟩, ⟨457, true, (19413/200000)⟩, ⟨468, true, (22247/62500)⟩, ⟨246, true, (351741/1000000)⟩, ⟨123, true, (417969/1000000)⟩, ⟨146, false, (340779/1000000)⟩, ⟨45, true, (141337/500000)⟩, ⟨25, true, (313687/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨147, true, (100397/500000)⟩, ⟨457, true, (19413/200000)⟩, ⟨468, true, (22247/62500)⟩, ⟨246, true, (351741/1000000)⟩, ⟨123, true, (417969/1000000)⟩, ⟨146, false, (340779/1000000)⟩, ⟨45, true, (141337/500000)⟩, ⟨25, true, (313687/1000000)⟩, ⟨125, true, (356831/500000)⟩, ⟨49, true, (142979/200000)⟩, ⟨247, true, (75507/500000)⟩, ⟨46, false, (206643/500000)⟩, ⟨156, false, (181541/500000)⟩, ⟨16, true, (111819/1000000)⟩, ⟨36, true, (263909/1000000)⟩, ⟨79, false, (456617/1000000)⟩, ⟨149, true, (121279/1000000)⟩, ⟨256, false, (493221/1000000)⟩, ⟨46, true, (287647/1000000)⟩, ⟨567, true, (28453/250000)⟩, ⟨357, true, (234189/1000000)⟩, ⟨358, true, (108933/1000000)⟩, ⟨145, false, (442909553981/1000000000000)⟩, ⟨135, false, (874153/1000000)⟩, ⟨125, false, (162146694871/200000000000)⟩, ⟨246, false, (282777607793/500000000000)⟩, ⟨123, false, (600954935971/1000000000000)⟩, ⟨58, false, (432237/500000)⟩, ⟨15, false, (129417477497/200000000000)⟩, ⟨49, false, (204108957489/250000000000)⟩, ⟨14, false, (148049/200000)⟩, ⟨39, false, (80028658659/100000000000)⟩, ⟨13, false, (129417477497/200000000000)⟩, ⟨35, false, (874153/1000000)⟩, ⟨34, false, (157413752741/200000000000)⟩, ⟨25, false, (11416141871/25000000000)⟩, ⟨23, false, (15625482971/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31363366701/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (378389/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (557090446019/1000000000000)⟩, ⟨345, true, (125847/1000000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11189078311/15625000000)⟩, ⟨245, true, (38018504547/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (5089972049/25000000000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (244893739189/500000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨39, true, (305844646427/500000000000)⟩, ⟨38, true, (15254061167/125000000000)⟩, ⟨35, true, (378389/500000)⟩, ⟨34, true, (106223044187/250000000000)⟩, ⟨12, true, (7602670147/62500000000)⟩, ⟨24, true, (6481014201/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 16, 18, 19, 20, 25, 28, 31, 34, 38, 45, 46, 50, 51, 53, 54, 56, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 101, 102, 103] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 13, [8, 45, 50, 46, 26], ⟨156, true, (56889/250000)⟩⟩, ⟨.polynomial 14, [47, 39, 46, 41, 13], ⟨139, true, (108831/500000)⟩⟩, ⟨.polynomial 15, [20, 41, 15, 43, 7], ⟨67, true, (21803/200000)⟩⟩, ⟨.polynomial 44, [6, 42, 53, 44, 8], ⟨267, true, (121371/1000000)⟩⟩, ⟨.polynomial 17, [8, 22, 49, 71, 54, 69, 34], ⟨236, true, (60463/250000)⟩⟩, ⟨.polynomial 18, [50, 14, 43, 70, 3, 23, 35], ⟨369, true, (9111/40000)⟩⟩, ⟨.polynomial 45, [45, 15, 47, 63, 6, 62, 21], ⟨146, true, (205441/1000000)⟩⟩, ⟨.polynomial 46, [0, 58, 46, 60, 48, 15, 24], ⟨147, true, (41829/200000)⟩⟩]
def state8 : List Endpoint := [⟨147, true, (41829/200000)⟩, ⟨146, true, (205441/1000000)⟩, ⟨369, true, (9111/40000)⟩, ⟨236, true, (60463/250000)⟩, ⟨267, true, (121371/1000000)⟩, ⟨67, true, (21803/200000)⟩, ⟨139, true, (108831/500000)⟩, ⟨156, true, (56889/250000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 22, [26, 6, 64, 56, 17, 53, 40], ⟨469, true, (279567/1000000)⟩⟩, ⟨.polynomial 47, [16, 48, 60, 22, 67, 59, 21], ⟨27, true, (13281/100000)⟩⟩, ⟨.polynomial 24, [74, 47, 31, 7, 73, 29, 37], ⟨367, true, (111217/1000000)⟩⟩, ⟨.polynomial 25, [17, 50, 55, 8, 70, 52, 41], ⟨567, true, (57761/500000)⟩⟩, ⟨.polynomial 26, [28, 9, 69, 53, 21, 51, 42], ⟨679, true, (119359/1000000)⟩⟩, ⟨.polynomial 48, [49, 20, 46], ⟨235, false, (68547/100000)⟩⟩, ⟨.polynomial 27, [4, 72, 65], ⟨25, true, (31881/100000)⟩⟩, ⟨.polynomial 28, [75, 73, 16], ⟨45, true, (56613/200000)⟩⟩]
def state9 : List Endpoint := [⟨45, true, (56613/200000)⟩, ⟨25, true, (31881/100000)⟩, ⟨235, false, (68547/100000)⟩, ⟨679, true, (119359/1000000)⟩, ⟨567, true, (57761/500000)⟩, ⟨367, true, (111217/1000000)⟩, ⟨27, true, (13281/100000)⟩, ⟨469, true, (279567/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 29, [76, 13, 57], ⟨46, true, (59003/200000)⟩⟩, ⟨.polynomial 30, [12, 67, 62], ⟨123, true, (106963/250000)⟩⟩, ⟨.polynomial 32, [42, 68, 17], ⟨256, false, (245089/500000)⟩⟩, ⟨.polynomial 33, [69, 15, 58], ⟨127, true, (307371/1000000)⟩⟩, ⟨.polynomial 35, [29, 50], ⟨149, true, (124931/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [52, 15, 77, 35, 5, 70, 63], ⟨456, true, (2358/15625)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [52, 15, 35, 5, 90, 77, 4], ⟨236, true, (243157/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,5, false⟩, [34, 64, 20, 83, 7, 1], ⟨457, true, (12207/125000)⟩⟩]
def state10 : List Endpoint := [⟨457, true, (12207/125000)⟩, ⟨236, true, (243157/1000000)⟩, ⟨456, true, (2358/15625)⟩, ⟨149, true, (124931/1000000)⟩, ⟨127, true, (307371/1000000)⟩, ⟨256, false, (245089/500000)⟩, ⟨123, true, (106963/250000)⟩, ⟨46, true, (59003/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 0,3, false⟩, [53, 15, 80, 7, 89, 86], ⟨36, true, (26943/100000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,1, true⟩, [54, 16, 81, 8, 86, 82], ⟨16, true, (56329/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 5,1, true⟩, [55, 17, 82, 9, 54, 48, 66], ⟨156, false, (356403/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, true⟩, [53, 72, 77, 4, 13, 50], ⟨356, false, (177419/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [53, 69, 24, 38, 36, 72, 27], ⟨157, true, (249441/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,2, false⟩, [53, 0, 9, 80, 14, 95], ⟨27, true, (134823/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [54, 1, 10, 81, 83, 82], ⟨247, true, (154213/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,1, true⟩, [55, 2, 11, 82, 55], ⟨157, false, (410363/1000000)⟩⟩]
def state11 : List Endpoint := [⟨157, false, (410363/1000000)⟩, ⟨247, true, (154213/1000000)⟩, ⟨27, true, (134823/1000000)⟩, ⟨157, true, (249441/1000000)⟩, ⟨356, false, (177419/250000)⟩, ⟨156, false, (356403/1000000)⟩, ⟨16, true, (56329/500000)⟩, ⟨36, true, (26943/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [4, 20, 21, 52, 79, 75, 34], ⟨478, true, (44943/250000)⟩⟩, ⟨.polynomial 37, [74, 20], ⟨49, true, (719209/1000000)⟩⟩, ⟨.polynomial 38, [22, 73], ⟨125, true, (178843/250000)⟩⟩, ⟨.polynomial 0, [5, 93, 86], ⟨25, true, (320823/1000000)⟩⟩, ⟨.polynomial 39, [96, 94, 12], ⟨45, true, (35457/125000)⟩⟩, ⟨.polynomial 1, [67, 20, 11], ⟨146, false, (83143/250000)⟩⟩, ⟨.polynomial 49, [12, 35, 77], ⟨17, true, (314673/1000000)⟩⟩, ⟨.polynomial 3, [16, 89, 84], ⟨123, true, (429157/1000000)⟩⟩]
def state12 : List Endpoint := [⟨123, true, (429157/1000000)⟩, ⟨17, true, (314673/1000000)⟩, ⟨146, false, (83143/250000)⟩, ⟨45, true, (35457/125000)⟩, ⟨25, true, (320823/1000000)⟩, ⟨125, true, (178843/250000)⟩, ⟨49, true, (719209/1000000)⟩, ⟨478, true, (44943/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨123, true, (429157/1000000)⟩, ⟨17, true, (314673/1000000)⟩, ⟨146, false, (83143/250000)⟩, ⟨45, true, (35457/125000)⟩, ⟨25, true, (320823/1000000)⟩, ⟨125, true, (178843/250000)⟩, ⟨49, true, (719209/1000000)⟩, ⟨478, true, (44943/250000)⟩, ⟨157, false, (410363/1000000)⟩, ⟨247, true, (154213/1000000)⟩, ⟨156, false, (356403/1000000)⟩, ⟨16, true, (56329/500000)⟩, ⟨36, true, (26943/100000)⟩, ⟨456, true, (2358/15625)⟩, ⟨149, true, (124931/1000000)⟩, ⟨127, true, (307371/1000000)⟩, ⟨256, false, (245089/500000)⟩, ⟨46, true, (59003/200000)⟩, ⟨567, true, (57761/500000)⟩, ⟨147, true, (41829/200000)⟩, ⟨267, true, (121371/1000000)⟩, ⟨46, false, (206643/500000)⟩, ⟨79, false, (456617/1000000)⟩, ⟨357, true, (234189/1000000)⟩, ⟨358, true, (108933/1000000)⟩, ⟨145, false, (442909553981/1000000000000)⟩, ⟨135, false, (874153/1000000)⟩, ⟨125, false, (162146694871/200000000000)⟩, ⟨246, false, (282777607793/500000000000)⟩, ⟨123, false, (600954935971/1000000000000)⟩, ⟨58, false, (432237/500000)⟩, ⟨15, false, (129417477497/200000000000)⟩, ⟨49, false, (204108957489/250000000000)⟩, ⟨14, false, (148049/200000)⟩, ⟨39, false, (80028658659/100000000000)⟩, ⟨13, false, (129417477497/200000000000)⟩, ⟨35, false, (874153/1000000)⟩, ⟨34, false, (157413752741/200000000000)⟩, ⟨25, false, (11416141871/25000000000)⟩, ⟨23, false, (15625482971/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31363366701/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (378389/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (557090446019/1000000000000)⟩, ⟨345, true, (125847/1000000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11189078311/15625000000)⟩, ⟨245, true, (38018504547/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (244893739189/500000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨38, true, (15254061167/125000000000)⟩, ⟨35, true, (378389/500000)⟩, ⟨34, true, (106223044187/250000000000)⟩, ⟨12, true, (7602670147/62500000000)⟩, ⟨24, true, (6481014201/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 18, 19, 20, 21, 23, 28, 32, 36, 51, 55, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 40, [9, 20, 44], ⟨246, true, (46073/125000)⟩⟩, ⟨.polynomial 41, [45, 8, 41], ⟨468, true, (91443/250000)⟩⟩, ⟨.polynomial 42, [5, 46, 64, 15, 23], ⟨457, true, (24447/250000)⟩⟩, ⟨.polynomial 13, [8, 51, 56, 52, 32], ⟨156, true, (11391/50000)⟩⟩, ⟨.polynomial 14, [53, 45, 52, 47, 14], ⟨139, true, (221741/1000000)⟩⟩, ⟨.polynomial 15, [22, 47, 16, 49, 7], ⟨67, true, (114001/1000000)⟩⟩, ⟨.polynomial 44, [5, 48, 59, 50, 8], ⟨267, true, (32269/250000)⟩⟩, ⟨.polynomial 50, [67, 22, 8, 61, 15], ⟨27, true, (35243/250000)⟩⟩]
def state13 : List Endpoint := [⟨27, true, (35243/250000)⟩, ⟨267, true, (32269/250000)⟩, ⟨67, true, (114001/1000000)⟩, ⟨139, true, (221741/1000000)⟩, ⟨156, true, (11391/50000)⟩, ⟨457, true, (24447/250000)⟩, ⟨468, true, (91443/250000)⟩, ⟨246, true, (46073/125000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 17, [8, 25, 56, 76, 61, 74, 41], ⟨236, true, (250471/1000000)⟩⟩, ⟨.polynomial 18, [57, 15, 50, 75, 4, 26, 42], ⟨369, true, (23211/100000)⟩⟩, ⟨.polynomial 45, [52, 16, 54, 69, 29, 68, 32], ⟨146, true, (10401/50000)⟩⟩, ⟨.polynomial 46, [0, 65, 53, 67, 55, 16, 27], ⟨147, true, (105629/500000)⟩⟩, ⟨.polynomial 22, [29, 7, 70, 63, 18, 60, 47], ⟨469, true, (11381/40000)⟩⟩, ⟨.polynomial 24, [78, 53, 37, 7, 77, 31, 43], ⟨367, true, (56043/500000)⟩⟩, ⟨.polynomial 25, [17, 56, 61, 8, 75, 58, 47], ⟨567, true, (116491/1000000)⟩⟩, ⟨.polynomial 26, [29, 9, 74, 59, 21, 57, 48], ⟨679, true, (121281/1000000)⟩⟩]
def state14 : List Endpoint := [⟨679, true, (121281/1000000)⟩, ⟨567, true, (116491/1000000)⟩, ⟨367, true, (56043/500000)⟩, ⟨469, true, (11381/40000)⟩, ⟨147, true, (105629/500000)⟩, ⟨146, true, (10401/50000)⟩, ⟨369, true, (23211/100000)⟩, ⟨236, true, (250471/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 48, [55, 20, 52], ⟨235, false, (339167/500000)⟩⟩, ⟨.polynomial 27, [9, 77, 71], ⟨25, true, (81743/250000)⟩⟩, ⟨.polynomial 28, [80, 78, 15], ⟨45, true, (70947/250000)⟩⟩, ⟨.polynomial 51, [52, 81, 7], ⟨17, false, (435987/1000000)⟩⟩, ⟨.polynomial 29, [82, 14, 64], ⟨46, true, (300001/1000000)⟩⟩, ⟨.polynomial 30, [12, 74, 69], ⟨123, true, (436471/1000000)⟩⟩, ⟨.polynomial 32, [49, 75, 18], ⟨256, false, (244957/500000)⟩⟩, ⟨.polynomial 33, [76, 16, 65], ⟨127, true, (78769/250000)⟩⟩]
def state15 : List Endpoint := [⟨127, true, (78769/250000)⟩, ⟨256, false, (244957/500000)⟩, ⟨123, true, (436471/1000000)⟩, ⟨46, true, (300001/1000000)⟩, ⟨17, false, (435987/1000000)⟩, ⟨45, true, (70947/250000)⟩, ⟨25, true, (81743/250000)⟩, ⟨235, false, (339167/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 35, [30, 57], ⟨149, true, (25137/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [59, 15, 83, 37, 6, 77, 70], ⟨456, true, (19019/125000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,5, false⟩, [47, 70, 20, 88, 7, 0], ⟨457, true, (98097/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,1, true⟩, [59, 14, 85, 6, 90, 86], ⟨16, true, (56613/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 5,1, true⟩, [60, 15, 86, 7, 59, 53, 71], ⟨156, false, (351883/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, true⟩, [58, 77, 82, 20, 12, 55], ⟨356, false, (708571/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [58, 74, 23, 39, 35, 77, 26], ⟨157, true, (62593/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,2, false⟩, [58, 0, 7, 85, 13, 98], ⟨27, true, (5641/40000)⟩⟩]
def state16 : List Endpoint := [⟨27, true, (5641/40000)⟩, ⟨157, true, (62593/250000)⟩, ⟨356, false, (708571/1000000)⟩, ⟨156, false, (351883/1000000)⟩, ⟨16, true, (56613/500000)⟩, ⟨457, true, (98097/1000000)⟩, ⟨456, true, (19019/125000)⟩, ⟨149, true, (25137/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨27, true, (5641/40000)⟩, ⟨157, true, (62593/250000)⟩, ⟨356, false, (708571/1000000)⟩, ⟨156, false, (351883/1000000)⟩, ⟨16, true, (56613/500000)⟩, ⟨457, true, (98097/1000000)⟩, ⟨149, true, (25137/200000)⟩, ⟨127, true, (78769/250000)⟩, ⟨256, false, (244957/500000)⟩, ⟨123, true, (436471/1000000)⟩, ⟨46, true, (300001/1000000)⟩, ⟨17, false, (435987/1000000)⟩, ⟨679, true, (121281/1000000)⟩, ⟨567, true, (116491/1000000)⟩, ⟨367, true, (56043/500000)⟩, ⟨147, true, (105629/500000)⟩, ⟨267, true, (32269/250000)⟩, ⟨67, true, (114001/1000000)⟩, ⟨468, true, (91443/250000)⟩, ⟨79, false, (456617/1000000)⟩, ⟨357, true, (234189/1000000)⟩, ⟨358, true, (108933/1000000)⟩, ⟨145, false, (442909553981/1000000000000)⟩, ⟨135, false, (874153/1000000)⟩, ⟨125, false, (162146694871/200000000000)⟩, ⟨246, false, (282777607793/500000000000)⟩, ⟨123, false, (600954935971/1000000000000)⟩, ⟨58, false, (432237/500000)⟩, ⟨15, false, (129417477497/200000000000)⟩, ⟨49, false, (204108957489/250000000000)⟩, ⟨14, false, (148049/200000)⟩, ⟨13, false, (129417477497/200000000000)⟩, ⟨35, false, (874153/1000000)⟩, ⟨34, false, (157413752741/200000000000)⟩, ⟨25, false, (11416141871/25000000000)⟩, ⟨23, false, (15625482971/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31363366701/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (378389/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (557090446019/1000000000000)⟩, ⟨345, true, (125847/1000000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11189078311/15625000000)⟩, ⟨245, true, (38018504547/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (244893739189/500000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨38, true, (15254061167/125000000000)⟩, ⟨35, true, (378389/500000)⟩, ⟨34, true, (106223044187/250000000000)⟩, ⟨24, true, (6481014201/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 16, 17, 18, 20, 25, 26, 30, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [24, 1, 7, 49, 51, 50], ⟨247, true, (7801/50000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,1, true⟩, [25, 2, 8, 50, 25], ⟨157, false, (201329/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [4, 15, 16, 22, 47, 43, 20], ⟨478, true, (183153/1000000)⟩⟩, ⟨.polynomial 37, [43, 15], ⟨49, true, (721131/1000000)⟩⟩, ⟨.polynomial 38, [17, 42], ⟨125, true, (716341/1000000)⟩⟩, ⟨.polynomial 0, [5, 60, 54], ⟨25, true, (13081/40000)⟩⟩, ⟨.polynomial 39, [63, 61, 11], ⟨45, true, (284097/1000000)⟩⟩, ⟨.polynomial 1, [37, 17, 11], ⟨146, false, (163509/500000)⟩⟩]
def state17 : List Endpoint := [⟨146, false, (163509/500000)⟩, ⟨45, true, (284097/1000000)⟩, ⟨25, true, (13081/40000)⟩, ⟨125, true, (716341/1000000)⟩, ⟨49, true, (721131/1000000)⟩, ⟨478, true, (183153/1000000)⟩, ⟨157, false, (201329/500000)⟩, ⟨247, true, (7801/50000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 49, [12, 25, 46], ⟨17, true, (320227/1000000)⟩⟩, ⟨.polynomial 40, [8, 25, 49], ⟨246, true, (23631/62500)⟩⟩, ⟨.polynomial 41, [50, 7, 46], ⟨468, true, (369153/1000000)⟩⟩, ⟨.polynomial 13, [6, 54, 59, 55, 37], ⟨156, true, (22797/100000)⟩⟩, ⟨.polynomial 14, [56, 49, 55, 51, 15], ⟨139, true, (224589/1000000)⟩⟩, ⟨.polynomial 15, [23, 51, 17, 53, 5], ⟨67, true, (29379/250000)⟩⟩, ⟨.polynomial 44, [4, 52, 62, 54, 6], ⟨267, true, (66987/500000)⟩⟩, ⟨.polynomial 50, [70, 22, 6, 64, 13], ⟨27, true, (36683/250000)⟩⟩]
def state18 : List Endpoint := [⟨27, true, (36683/250000)⟩, ⟨267, true, (66987/500000)⟩, ⟨67, true, (29379/250000)⟩, ⟨139, true, (224589/1000000)⟩, ⟨156, true, (22797/100000)⟩, ⟨468, true, (369153/1000000)⟩, ⟨246, true, (23631/62500)⟩, ⟨17, true, (320227/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 52, [73, 17, 71, 31, 27], ⟨457, true, (98469/1000000)⟩⟩, ⟨.polynomial 17, [26, 27, 60, 79, 65, 78, 47], ⟨236, true, (128163/500000)⟩⟩, ⟨.polynomial 45, [56, 14, 58, 72, 33, 71, 37], ⟨146, true, (104421/500000)⟩⟩, ⟨.polynomial 46, [0, 68, 57, 70, 59, 14, 27], ⟨147, true, (211711/1000000)⟩⟩, ⟨.polynomial 22, [30, 7, 73, 66, 16, 63, 51], ⟨469, true, (28783/100000)⟩⟩, ⟨.polynomial 24, [81, 57, 42, 7, 80, 34, 48], ⟨367, true, (56333/500000)⟩⟩, ⟨.polynomial 25, [15, 60, 64, 8, 78, 62, 52], ⟨567, true, (58571/500000)⟩⟩, ⟨.polynomial 26, [29, 9, 77, 63, 19, 61, 53], ⟨679, true, (24447/200000)⟩⟩]
def state19 : List Endpoint := [⟨679, true, (24447/200000)⟩, ⟨567, true, (58571/500000)⟩, ⟨367, true, (56333/500000)⟩, ⟨469, true, (28783/100000)⟩, ⟨147, true, (211711/1000000)⟩, ⟨146, true, (104421/500000)⟩, ⟨236, true, (128163/500000)⟩, ⟨457, true, (98469/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 48, [59, 18, 56], ⟨235, false, (168033/250000)⟩⟩, ⟨.polynomial 27, [9, 80, 74], ⟨25, true, (83183/250000)⟩⟩, ⟨.polynomial 28, [83, 81, 9], ⟨45, true, (284469/1000000)⟩⟩, ⟨.polynomial 51, [57, 84, 7], ⟨17, false, (217767/500000)⟩⟩, ⟨.polynomial 29, [85, 14, 68], ⟨46, true, (75879/250000)⟩⟩, ⟨.polynomial 30, [11, 77, 72], ⟨123, true, (221163/500000)⟩⟩, ⟨.polynomial 32, [54, 78, 18], ⟨256, false, (122441/250000)⟩⟩, ⟨.polynomial 33, [79, 16, 69], ⟨127, true, (159987/500000)⟩⟩]
def state20 : List Endpoint := [⟨127, true, (159987/500000)⟩, ⟨256, false, (122441/250000)⟩, ⟨123, true, (221163/500000)⟩, ⟨46, true, (75879/250000)⟩, ⟨17, false, (217767/500000)⟩, ⟨45, true, (284469/1000000)⟩, ⟨25, true, (83183/250000)⟩, ⟨235, false, (168033/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 35, [28, 62], ⟨149, true, (126021/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,1, true⟩, [62, 12, 86, 4, 91, 87], ⟨16, true, (56813/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 5,1, true⟩, [63, 13, 87, 5, 62, 56, 73], ⟨156, false, (348697/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, true⟩, [61, 78, 83, 17, 10, 58], ⟨356, false, (176903/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [61, 76, 21, 35, 31, 78, 24], ⟨157, true, (2509/10000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [61, 0, 5, 86, 88, 87], ⟨247, true, (9823/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,1, true⟩, [62, 1, 6, 87, 62], ⟨157, false, (1243/3125)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [3, 16, 17, 59, 84, 80, 28], ⟨478, true, (92197/500000)⟩⟩]
def state21 : List Endpoint := [⟨478, true, (92197/500000)⟩, ⟨157, false, (1243/3125)⟩, ⟨247, true, (9823/62500)⟩, ⟨157, true, (2509/10000)⟩, ⟨356, false, (176903/250000)⟩, ⟨156, false, (348697/1000000)⟩, ⟨16, true, (56813/500000)⟩, ⟨149, true, (126021/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨478, true, (92197/500000)⟩, ⟨157, false, (1243/3125)⟩, ⟨247, true, (9823/62500)⟩, ⟨157, true, (2509/10000)⟩, ⟨156, false, (348697/1000000)⟩, ⟨16, true, (56813/500000)⟩, ⟨149, true, (126021/1000000)⟩, ⟨127, true, (159987/500000)⟩, ⟨256, false, (122441/250000)⟩, ⟨123, true, (221163/500000)⟩, ⟨46, true, (75879/250000)⟩, ⟨17, false, (217767/500000)⟩, ⟨45, true, (284469/1000000)⟩, ⟨25, true, (83183/250000)⟩, ⟨679, true, (24447/200000)⟩, ⟨567, true, (58571/500000)⟩, ⟨147, true, (211711/1000000)⟩, ⟨267, true, (66987/500000)⟩, ⟨67, true, (29379/250000)⟩, ⟨79, false, (456617/1000000)⟩, ⟨357, true, (234189/1000000)⟩, ⟨358, true, (108933/1000000)⟩, ⟨135, false, (874153/1000000)⟩, ⟨125, false, (162146694871/200000000000)⟩, ⟨246, false, (282777607793/500000000000)⟩, ⟨123, false, (600954935971/1000000000000)⟩, ⟨58, false, (432237/500000)⟩, ⟨49, false, (204108957489/250000000000)⟩, ⟨14, false, (148049/200000)⟩, ⟨13, false, (129417477497/200000000000)⟩, ⟨35, false, (874153/1000000)⟩, ⟨34, false, (157413752741/200000000000)⟩, ⟨25, false, (11416141871/25000000000)⟩, ⟨23, false, (15625482971/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31363366701/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (378389/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (557090446019/1000000000000)⟩, ⟨345, true, (125847/1000000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11189078311/15625000000)⟩, ⟨245, true, (38018504547/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (244893739189/500000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨38, true, (15254061167/125000000000)⟩, ⟨35, true, (378389/500000)⟩, ⟨34, true, (106223044187/250000000000)⟩, ⟨24, true, (6481014201/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 25, 26, 59, 60, 61, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 37, [38, 14], ⟨49, true, (144417/200000)⟩⟩, ⟨.polynomial 38, [16, 37], ⟨125, true, (11203/15625)⟩⟩, ⟨.polynomial 1, [30, 12, 7], ⟨146, false, (323103/1000000)⟩⟩, ⟨.polynomial 49, [8, 21, 39], ⟨17, true, (162071/500000)⟩⟩, ⟨.polynomial 40, [6, 21, 42], ⟨246, true, (192071/500000)⟩⟩, ⟨.polynomial 41, [43, 5, 39], ⟨468, true, (185197/500000)⟩⟩, ⟨.polynomial 13, [4, 47, 52, 48, 31], ⟨156, true, (228071/1000000)⟩⟩, ⟨.polynomial 14, [49, 42, 48, 44, 11], ⟨139, true, (226641/1000000)⟩⟩]
def state22 : List Endpoint := [⟨139, true, (226641/1000000)⟩, ⟨156, true, (228071/1000000)⟩, ⟨468, true, (185197/500000)⟩, ⟨246, true, (192071/500000)⟩, ⟨17, true, (162071/500000)⟩, ⟨146, false, (323103/1000000)⟩, ⟨125, true, (11203/15625)⟩, ⟨49, true, (144417/200000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 15, [18, 44, 13, 46, 5], ⟨67, true, (120067/1000000)⟩⟩, ⟨.polynomial 44, [4, 45, 55, 47, 6], ⟨267, true, (137337/1000000)⟩⟩, ⟨.polynomial 50, [63, 17, 6, 57, 11], ⟨27, true, (753/5000)⟩⟩, ⟨.polynomial 52, [66, 14, 64, 27, 22], ⟨457, true, (98781/1000000)⟩⟩, ⟨.polynomial 17, [21, 22, 53, 72, 58, 71, 40], ⟨236, true, (260799/1000000)⟩⟩, ⟨.polynomial 45, [49, 12, 51, 65, 29, 64, 32], ⟨146, true, (209129/1000000)⟩⟩, ⟨.polynomial 46, [0, 61, 50, 63, 52, 12, 22], ⟨147, true, (105977/500000)⟩⟩, ⟨.polynomial 22, [25, 7, 66, 59, 14, 56, 44], ⟨469, true, (5803/20000)⟩⟩]
def state23 : List Endpoint := [⟨469, true, (5803/20000)⟩, ⟨147, true, (105977/500000)⟩, ⟨146, true, (209129/1000000)⟩, ⟨236, true, (260799/1000000)⟩, ⟨457, true, (98781/1000000)⟩, ⟨27, true, (753/5000)⟩, ⟨267, true, (137337/1000000)⟩, ⟨67, true, (120067/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 24, [74, 50, 37, 7, 73, 31, 42], ⟨367, true, (2827/25000)⟩⟩, ⟨.polynomial 25, [29, 53, 57, 8, 71, 55, 45], ⟨567, true, (117621/1000000)⟩⟩, ⟨.polynomial 26, [24, 9, 70, 56, 17, 54, 46], ⟨679, true, (61421/500000)⟩⟩, ⟨.polynomial 48, [52, 32, 49], ⟨235, false, (26657/40000)⟩⟩, ⟨.polynomial 27, [9, 73, 67], ⟨25, true, (1683/5000)⟩⟩, ⟨.polynomial 28, [76, 74, 9], ⟨45, true, (284781/1000000)⟩⟩, ⟨.polynomial 51, [50, 77, 7], ⟨17, false, (435291/1000000)⟩⟩, ⟨.polynomial 29, [78, 14, 61], ⟨46, true, (306067/1000000)⟩⟩]
def state24 : List Endpoint := [⟨46, true, (306067/1000000)⟩, ⟨17, false, (435291/1000000)⟩, ⟨45, true, (284781/1000000)⟩, ⟨25, true, (1683/5000)⟩, ⟨235, false, (26657/40000)⟩, ⟨679, true, (61421/500000)⟩, ⟨567, true, (117621/1000000)⟩, ⟨367, true, (2827/25000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 53, [0, 51, 75], ⟨469, false, (417369/1000000)⟩⟩, ⟨.polynomial 30, [12, 71, 66], ⟨123, true, (446799/1000000)⟩⟩, ⟨.polynomial 32, [49, 72, 19], ⟨256, false, (489663/1000000)⟩⟩, ⟨.polynomial 33, [73, 17, 63], ⟨127, true, (323337/1000000)⟩⟩, ⟨.polynomial 35, [27, 56], ⟨149, true, (126187/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,1, true⟩, [56, 13, 80, 5, 85, 81], ⟨16, true, (113917/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, true⟩, [55, 71, 76, 17, 10, 52], ⟨356, false, (88341/125000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [55, 69, 21, 33, 29, 71, 24], ⟨157, true, (251243/1000000)⟩⟩]
def state25 : List Endpoint := [⟨157, true, (251243/1000000)⟩, ⟨356, false, (88341/125000)⟩, ⟨16, true, (113917/1000000)⟩, ⟨149, true, (126187/1000000)⟩, ⟨127, true, (323337/1000000)⟩, ⟨256, false, (489663/1000000)⟩, ⟨123, true, (446799/1000000)⟩, ⟨469, false, (417369/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨157, true, (251243/1000000)⟩, ⟨356, false, (88341/125000)⟩, ⟨16, true, (113917/1000000)⟩, ⟨149, true, (126187/1000000)⟩, ⟨127, true, (323337/1000000)⟩, ⟨256, false, (489663/1000000)⟩, ⟨123, true, (446799/1000000)⟩, ⟨469, false, (417369/1000000)⟩, ⟨46, true, (306067/1000000)⟩, ⟨17, false, (435291/1000000)⟩, ⟨45, true, (284781/1000000)⟩, ⟨25, true, (1683/5000)⟩, ⟨679, true, (61421/500000)⟩, ⟨567, true, (117621/1000000)⟩, ⟨367, true, (2827/25000)⟩, ⟨147, true, (105977/500000)⟩, ⟨146, true, (209129/1000000)⟩, ⟨267, true, (137337/1000000)⟩, ⟨67, true, (120067/1000000)⟩, ⟨468, true, (185197/500000)⟩, ⟨79, false, (456617/1000000)⟩, ⟨357, true, (234189/1000000)⟩, ⟨358, true, (108933/1000000)⟩, ⟨135, false, (874153/1000000)⟩, ⟨125, false, (162146694871/200000000000)⟩, ⟨246, false, (282777607793/500000000000)⟩, ⟨123, false, (600954935971/1000000000000)⟩, ⟨58, false, (432237/500000)⟩, ⟨49, false, (204108957489/250000000000)⟩, ⟨14, false, (148049/200000)⟩, ⟨35, false, (874153/1000000)⟩, ⟨34, false, (157413752741/200000000000)⟩, ⟨25, false, (11416141871/25000000000)⟩, ⟨23, false, (15625482971/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31363366701/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (378389/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (125847/1000000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11189078311/15625000000)⟩, ⟨245, true, (38018504547/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (244893739189/500000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨38, true, (15254061167/125000000000)⟩, ⟨35, true, (378389/500000)⟩, ⟨34, true, (106223044187/250000000000)⟩, ⟨24, true, (6481014201/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 22, 23, 26, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [24, 0, 4, 46, 48, 47], ⟨247, true, (157957/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,1, true⟩, [25, 1, 5, 47, 25], ⟨157, false, (394397/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [3, 15, 16, 23, 45, 41, 21], ⟨478, true, (4623/25000)⟩⟩, ⟨.polynomial 37, [41, 15], ⟨49, true, (180673/250000)⟩⟩, ⟨.polynomial 38, [17, 40], ⟨125, true, (717471/1000000)⟩⟩, ⟨.polynomial 1, [34, 13, 7], ⟨146, false, (320261/1000000)⟩⟩, ⟨.polynomial 49, [8, 24, 42], ⟨17, true, (40873/125000)⟩⟩, ⟨.polynomial 40, [6, 24, 45], ⟨246, true, (194147/500000)⟩⟩]
def state26 : List Endpoint := [⟨246, true, (194147/500000)⟩, ⟨17, true, (40873/125000)⟩, ⟨146, false, (320261/1000000)⟩, ⟨125, true, (717471/1000000)⟩, ⟨49, true, (180673/250000)⟩, ⟨478, true, (4623/25000)⟩, ⟨157, false, (394397/1000000)⟩, ⟨247, true, (157957/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 41, [46, 5, 42], ⟨468, true, (9273/25000)⟩⟩, ⟨.polynomial 13, [4, 50, 54, 51, 35], ⟨156, true, (45629/200000)⟩⟩, ⟨.polynomial 15, [18, 46, 12, 48, 4], ⟨67, true, (60979/500000)⟩⟩, ⟨.polynomial 54, [19, 46, 61, 27, 18], ⟨16, true, (57399/500000)⟩⟩, ⟨.polynomial 44, [4, 48, 57, 50, 6], ⟨267, true, (69881/500000)⟩⟩, ⟨.polynomial 50, [65, 17, 6, 59, 11], ⟨27, true, (153347/1000000)⟩⟩, ⟨.polynomial 52, [68, 14, 66, 29, 23], ⟨457, true, (49481/500000)⟩⟩, ⟨.polynomial 17, [21, 23, 56, 74, 60, 73, 44], ⟨236, true, (264173/1000000)⟩⟩]
def state27 : List Endpoint := [⟨236, true, (264173/1000000)⟩, ⟨457, true, (49481/500000)⟩, ⟨27, true, (153347/1000000)⟩, ⟨267, true, (69881/500000)⟩, ⟨16, true, (57399/500000)⟩, ⟨67, true, (60979/500000)⟩, ⟨156, true, (45629/200000)⟩, ⟨468, true, (9273/25000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 45, [52, 12, 54, 67, 31, 66, 36], ⟨146, true, (104651/500000)⟩⟩, ⟨.polynomial 46, [0, 63, 53, 65, 55, 12, 22], ⟨147, true, (106061/500000)⟩⟩, ⟨.polynomial 24, [75, 52, 40, 7, 74, 31, 45], ⟨367, true, (22677/200000)⟩⟩, ⟨.polynomial 25, [29, 55, 59, 8, 72, 57, 48], ⟨567, true, (117981/1000000)⟩⟩, ⟨.polynomial 26, [23, 9, 71, 58, 16, 56, 49], ⟨679, true, (30817/250000)⟩⟩, ⟨.polynomial 48, [54, 32, 51], ⟨235, false, (662557/1000000)⟩⟩, ⟨.polynomial 27, [8, 74, 68], ⟨25, true, (339347/1000000)⟩⟩, ⟨.polynomial 28, [77, 75, 8], ⟨45, true, (142481/500000)⟩⟩]
def state28 : List Endpoint := [⟨45, true, (142481/500000)⟩, ⟨25, true, (339347/1000000)⟩, ⟨235, false, (662557/1000000)⟩, ⟨679, true, (30817/250000)⟩, ⟨567, true, (117981/1000000)⟩, ⟨367, true, (22677/200000)⟩, ⟨147, true, (106061/500000)⟩, ⟨146, true, (104651/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 51, [53, 78, 6], ⟨17, false, (435123/1000000)⟩⟩, ⟨.polynomial 29, [79, 14, 63], ⟨46, true, (153979/500000)⟩⟩, ⟨.polynomial 53, [0, 54, 76], ⟨469, false, (207739/500000)⟩⟩, ⟨.polynomial 55, [15, 16, 63], ⟨17, true, (82439/250000)⟩⟩, ⟨.polynomial 30, [12, 73, 69], ⟨123, true, (450173/1000000)⟩⟩, ⟨.polynomial 32, [53, 74, 19], ⟨256, false, (489589/1000000)⟩⟩, ⟨.polynomial 33, [75, 17, 66], ⟨127, true, (162881/500000)⟩⟩, ⟨.polynomial 35, [27, 60], ⟨149, true, (126293/1000000)⟩⟩]
def state29 : List Endpoint := [⟨149, true, (126293/1000000)⟩, ⟨127, true, (162881/500000)⟩, ⟨256, false, (489589/1000000)⟩, ⟨123, true, (450173/1000000)⟩, ⟨17, true, (82439/250000)⟩, ⟨469, false, (207739/500000)⟩, ⟨46, true, (153979/500000)⟩, ⟨17, false, (435123/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 4,1, true⟩, [61, 15, 20, 6, 61], ⟨146, false, (317489/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, true⟩, [59, 74, 78, 17, 11, 56], ⟨356, false, (70613/100000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [59, 72, 21, 33, 29, 74, 24], ⟨157, true, (125743/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [59, 0, 4, 81, 83, 82], ⟨247, true, (6341/40000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,1, true⟩, [60, 1, 5, 82, 60], ⟨157, false, (97993/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [3, 17, 18, 58, 80, 76, 28], ⟨478, true, (46293/250000)⟩⟩, ⟨.polynomial 37, [76, 17], ⟨49, true, (361559/500000)⟩⟩, ⟨.polynomial 38, [19, 75], ⟨125, true, (717831/1000000)⟩⟩]
def state30 : List Endpoint := [⟨125, true, (717831/1000000)⟩, ⟨49, true, (361559/500000)⟩, ⟨478, true, (46293/250000)⟩, ⟨157, false, (97993/250000)⟩, ⟨247, true, (6341/40000)⟩, ⟨157, true, (125743/500000)⟩, ⟨356, false, (70613/100000)⟩, ⟨146, false, (317489/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨125, true, (717831/1000000)⟩, ⟨49, true, (361559/500000)⟩, ⟨478, true, (46293/250000)⟩, ⟨157, false, (97993/250000)⟩, ⟨247, true, (6341/40000)⟩, ⟨157, true, (125743/500000)⟩, ⟨146, false, (317489/1000000)⟩, ⟨149, true, (126293/1000000)⟩, ⟨127, true, (162881/500000)⟩, ⟨256, false, (489589/1000000)⟩, ⟨123, true, (450173/1000000)⟩, ⟨17, true, (82439/250000)⟩, ⟨469, false, (207739/500000)⟩, ⟨46, true, (153979/500000)⟩, ⟨17, false, (435123/1000000)⟩, ⟨45, true, (142481/500000)⟩, ⟨25, true, (339347/1000000)⟩, ⟨567, true, (117981/1000000)⟩, ⟨147, true, (106061/500000)⟩, ⟨146, true, (104651/500000)⟩, ⟨267, true, (69881/500000)⟩, ⟨16, true, (57399/500000)⟩, ⟨79, false, (456617/1000000)⟩, ⟨358, true, (108933/1000000)⟩, ⟨135, false, (874153/1000000)⟩, ⟨125, false, (162146694871/200000000000)⟩, ⟨246, false, (282777607793/500000000000)⟩, ⟨123, false, (600954935971/1000000000000)⟩, ⟨58, false, (432237/500000)⟩, ⟨49, false, (204108957489/250000000000)⟩, ⟨14, false, (148049/200000)⟩, ⟨35, false, (874153/1000000)⟩, ⟨34, false, (157413752741/200000000000)⟩, ⟨25, false, (11416141871/25000000000)⟩, ⟨23, false, (15625482971/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31363366701/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (378389/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (125847/1000000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11189078311/15625000000)⟩, ⟨245, true, (38018504547/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (244893739189/500000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨38, true, (15254061167/125000000000)⟩, ⟨35, true, (378389/500000)⟩, ⟨34, true, (106223044187/250000000000)⟩, ⟨24, true, (6481014201/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 22, 23, 27, 28, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 40, [4, 20, 39], ⟨246, true, (391287/1000000)⟩⟩, ⟨.polynomial 41, [40, 3, 36], ⟨468, true, (92793/250000)⟩⟩, ⟨.polynomial 13, [2, 44, 48, 45, 29], ⟨156, true, (228201/1000000)⟩⟩, ⟨.polynomial 15, [16, 40, 24, 42, 9], ⟨67, true, (24767/200000)⟩⟩, ⟨.polynomial 54, [17, 40, 55, 23, 16], ⟨16, true, (57891/500000)⟩⟩, ⟨.polynomial 44, [4, 42, 51, 44, 11], ⟨267, true, (141859/1000000)⟩⟩, ⟨.polynomial 50, [59, 14, 17, 53, 9], ⟨27, true, (155529/1000000)⟩⟩, ⟨.polynomial 52, [62, 12, 60, 25, 21], ⟨457, true, (6193/62500)⟩⟩]
def state31 : List Endpoint := [⟨457, true, (6193/62500)⟩, ⟨27, true, (155529/1000000)⟩, ⟨267, true, (141859/1000000)⟩, ⟨16, true, (57891/500000)⟩, ⟨67, true, (24767/200000)⟩, ⟨156, true, (228201/1000000)⟩, ⟨468, true, (92793/250000)⟩, ⟨246, true, (391287/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 17, [18, 21, 50, 68, 54, 67, 38], ⟨236, true, (133359/500000)⟩⟩, ⟨.polynomial 45, [46, 10, 48, 61, 27, 60, 31], ⟨146, true, (209423/1000000)⟩⟩, ⟨.polynomial 46, [0, 57, 47, 59, 49, 10, 19], ⟨147, true, (42449/200000)⟩⟩, ⟨.polynomial 24, [69, 46, 34, 7, 68, 28, 39], ⟨367, true, (113673/1000000)⟩⟩, ⟨.polynomial 25, [27, 49, 53, 8, 66, 51, 42], ⟨567, true, (118321/1000000)⟩⟩, ⟨.polynomial 26, [20, 9, 65, 52, 14, 50, 43], ⟨679, true, (123659/1000000)⟩⟩, ⟨.polynomial 48, [48, 30, 45], ⟨235, false, (65981/100000)⟩⟩, ⟨.polynomial 27, [8, 68, 62], ⟨25, true, (341529/1000000)⟩⟩]
def state32 : List Endpoint := [⟨25, true, (341529/1000000)⟩, ⟨235, false, (65981/100000)⟩, ⟨679, true, (123659/1000000)⟩, ⟨567, true, (118321/1000000)⟩, ⟨367, true, (113673/1000000)⟩, ⟨147, true, (42449/200000)⟩, ⟨146, true, (209423/1000000)⟩, ⟨236, true, (133359/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 28, [71, 69, 8], ⟨45, true, (8909/31250)⟩⟩, ⟨.polynomial 51, [47, 72, 6], ⟨17, false, (87/200)⟩⟩, ⟨.polynomial 29, [73, 14, 57], ⟨46, true, (61967/200000)⟩⟩, ⟨.polynomial 53, [0, 48, 70], ⟨469, false, (413601/1000000)⟩⟩, ⟨.polynomial 55, [15, 16, 57], ⟨17, true, (332617/1000000)⟩⟩, ⟨.polynomial 56, [31, 46, 64], ⟨235, true, (396217/1000000)⟩⟩, ⟨.polynomial 30, [13, 68, 64], ⟨123, true, (226359/500000)⟩⟩, ⟨.polynomial 32, [48, 69, 20], ⟨256, false, (489533/1000000)⟩⟩]
def state33 : List Endpoint := [⟨256, false, (489533/1000000)⟩, ⟨123, true, (226359/500000)⟩, ⟨235, true, (396217/1000000)⟩, ⟨17, true, (332617/1000000)⟩, ⟨469, false, (413601/1000000)⟩, ⟨46, true, (61967/200000)⟩, ⟨17, false, (87/200)⟩, ⟨45, true, (8909/31250)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 33, [70, 18, 61], ⟨127, true, (327859/1000000)⟩⟩, ⟨.polynomial 35, [26, 55], ⟨149, true, (3949/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [59, 73, 79, 19, 84, 4], ⟨357, true, (234817/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,1, true⟩, [57, 17, 22, 8, 57], ⟨146, false, (78657/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, true⟩, [55, 70, 74, 19, 13, 52], ⟨356, false, (141141/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [55, 68, 23, 33, 29, 70, 26], ⟨157, true, (15729/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [55, 0, 5, 77, 79, 78], ⟨247, true, (159017/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,1, true⟩, [56, 1, 6, 78, 56], ⟨157, false, (3119/8000)⟩⟩]
def state34 : List Endpoint := [⟨157, false, (3119/8000)⟩, ⟨247, true, (159017/1000000)⟩, ⟨157, true, (15729/62500)⟩, ⟨356, false, (141141/200000)⟩, ⟨146, false, (78657/250000)⟩, ⟨357, true, (234817/1000000)⟩, ⟨149, true, (3949/31250)⟩, ⟨127, true, (327859/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [3, 19, 20, 5, 76, 72, 30], ⟨478, true, (185559/1000000)⟩⟩, ⟨.polynomial 37, [72, 19], ⟨49, true, (723509/1000000)⟩⟩, ⟨.polynomial 38, [21, 71], ⟨125, true, (718171/1000000)⟩⟩, ⟨.polynomial 40, [4, 29, 74], ⟨246, true, (98469/250000)⟩⟩, ⟨.polynomial 41, [75, 3, 71], ⟨468, true, (371559/1000000)⟩⟩, ⟨.polynomial 13, [2, 79, 83, 80, 64], ⟨156, true, (228253/1000000)⟩⟩, ⟨.polynomial 15, [19, 75, 33, 77, 10], ⟨67, true, (62903/500000)⟩⟩, ⟨.polynomial 54, [20, 75, 90, 29, 19], ⟨16, true, (116757/1000000)⟩⟩]
def state35 : List Endpoint := [⟨16, true, (116757/1000000)⟩, ⟨67, true, (62903/500000)⟩, ⟨156, true, (228253/1000000)⟩, ⟨468, true, (371559/1000000)⟩, ⟨246, true, (98469/250000)⟩, ⟨125, true, (718171/1000000)⟩, ⟨49, true, (723509/1000000)⟩, ⟨478, true, (185559/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨16, true, (116757/1000000)⟩, ⟨67, true, (62903/500000)⟩, ⟨156, true, (228253/1000000)⟩, ⟨468, true, (371559/1000000)⟩, ⟨246, true, (98469/250000)⟩, ⟨125, true, (718171/1000000)⟩, ⟨49, true, (723509/1000000)⟩, ⟨157, false, (3119/8000)⟩, ⟨247, true, (159017/1000000)⟩, ⟨157, true, (15729/62500)⟩, ⟨146, false, (78657/250000)⟩, ⟨149, true, (3949/31250)⟩, ⟨127, true, (327859/1000000)⟩, ⟨256, false, (489533/1000000)⟩, ⟨123, true, (226359/500000)⟩, ⟨17, true, (332617/1000000)⟩, ⟨46, true, (61967/200000)⟩, ⟨17, false, (87/200)⟩, ⟨45, true, (8909/31250)⟩, ⟨25, true, (341529/1000000)⟩, ⟨567, true, (118321/1000000)⟩, ⟨147, true, (42449/200000)⟩, ⟨79, false, (456617/1000000)⟩, ⟨358, true, (108933/1000000)⟩, ⟨135, false, (874153/1000000)⟩, ⟨125, false, (162146694871/200000000000)⟩, ⟨246, false, (282777607793/500000000000)⟩, ⟨123, false, (600954935971/1000000000000)⟩, ⟨58, false, (432237/500000)⟩, ⟨49, false, (204108957489/250000000000)⟩, ⟨14, false, (148049/200000)⟩, ⟨35, false, (874153/1000000)⟩, ⟨34, false, (157413752741/200000000000)⟩, ⟨25, false, (11416141871/25000000000)⟩, ⟨23, false, (15625482971/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31363366701/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (378389/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (125847/1000000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11189078311/15625000000)⟩, ⟨245, true, (38018504547/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (244893739189/500000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨38, true, (15254061167/125000000000)⟩, ⟨35, true, (378389/500000)⟩, ⟨34, true, (106223044187/250000000000)⟩, ⟨24, true, (6481014201/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 14, 15, 16, 17, 19, 21, 22, 23, 24, 27, 29, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 44, [4, 37, 46, 39, 10], ⟨267, true, (71957/500000)⟩⟩, ⟨.polynomial 50, [54, 13, 16, 48, 8], ⟨27, true, (39387/250000)⟩⟩, ⟨.polynomial 52, [57, 11, 55, 23, 19], ⟨457, true, (4959/50000)⟩⟩, ⟨.polynomial 17, [17, 19, 45, 63, 49, 62, 33], ⟨236, true, (67231/250000)⟩⟩, ⟨.polynomial 45, [41, 10, 43, 56, 25, 55, 26], ⟨146, true, (26191/125000)⟩⟩, ⟨.polynomial 46, [0, 52, 42, 54, 44, 10, 18], ⟨147, true, (106177/500000)⟩⟩, ⟨.polynomial 24, [64, 41, 29, 7, 63, 26, 34], ⟨367, true, (113969/1000000)⟩⟩, ⟨.polynomial 25, [25, 44, 48, 8, 61, 46, 37], ⟨567, true, (118671/1000000)⟩⟩]
def state36 : List Endpoint := [⟨567, true, (118671/1000000)⟩, ⟨367, true, (113969/1000000)⟩, ⟨147, true, (106177/500000)⟩, ⟨146, true, (26191/125000)⟩, ⟨236, true, (67231/250000)⟩, ⟨457, true, (4959/50000)⟩, ⟨27, true, (39387/250000)⟩, ⟨267, true, (71957/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 26, [19, 9, 60, 47, 14, 45, 38], ⟨679, true, (124057/1000000)⟩⟩, ⟨.polynomial 48, [43, 28, 40], ⟨235, false, (164407/250000)⟩⟩, ⟨.polynomial 27, [8, 63, 57], ⟨25, true, (85887/250000)⟩⟩, ⟨.polynomial 28, [66, 64, 8], ⟨45, true, (14259/50000)⟩⟩, ⟨.polynomial 29, [67, 13, 51], ⟨46, true, (155903/500000)⟩⟩, ⟨.polynomial 53, [0, 42, 64], ⟨469, false, (41163/100000)⟩⟩, ⟨.polynomial 55, [14, 15, 51], ⟨17, true, (335563/1000000)⟩⟩, ⟨.polynomial 56, [29, 40, 58], ⟨235, true, (199381/500000)⟩⟩]
def state37 : List Endpoint := [⟨235, true, (199381/500000)⟩, ⟨17, true, (335563/1000000)⟩, ⟨469, false, (41163/100000)⟩, ⟨46, true, (155903/500000)⟩, ⟨45, true, (14259/50000)⟩, ⟨25, true, (85887/250000)⟩, ⟨235, false, (164407/250000)⟩, ⟨679, true, (124057/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 30, [12, 62, 58], ⟨123, true, (113731/250000)⟩⟩, ⟨.polynomial 33, [63, 16, 54], ⟨127, true, (164957/500000)⟩⟩, ⟨.polynomial 35, [24, 48], ⟨149, true, (31609/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [52, 66, 72, 17, 77, 3], ⟨357, true, (29417/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,1, true⟩, [50, 15, 20, 7, 50], ⟨146, false, (155841/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, true⟩, [48, 63, 67, 17, 11, 45], ⟨356, false, (705367/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [48, 61, 21, 30, 27, 63, 24], ⟨157, true, (15739/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [48, 0, 5, 70, 72, 71], ⟨247, true, (159499/1000000)⟩⟩]
def state38 : List Endpoint := [⟨247, true, (159499/1000000)⟩, ⟨157, true, (15739/62500)⟩, ⟨356, false, (705367/1000000)⟩, ⟨146, false, (155841/500000)⟩, ⟨357, true, (29417/125000)⟩, ⟨149, true, (31609/250000)⟩, ⟨127, true, (164957/500000)⟩, ⟨123, true, (113731/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 5,1, true⟩, [49, 1, 6, 71, 49], ⟨157, false, (19391/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [3, 17, 18, 5, 69, 65, 28], ⟨478, true, (185937/1000000)⟩⟩, ⟨.polynomial 37, [65, 17], ⟨49, true, (723907/1000000)⟩⟩, ⟨.polynomial 38, [19, 64], ⟨125, true, (718521/1000000)⟩⟩, ⟨.polynomial 40, [4, 27, 67], ⟨246, true, (396413/1000000)⟩⟩, ⟨.polynomial 41, [68, 3, 64], ⟨468, true, (371937/1000000)⟩⟩, ⟨.polynomial 57, [91, 53, 88, 80, 20], ⟨38, true, (61213/500000)⟩⟩, ⟨.polynomial 6, [89, 75, 0, 76, 63], ⟨358, true, (21799/200000)⟩⟩]
def state39 : List Endpoint := [⟨358, true, (21799/200000)⟩, ⟨38, true, (61213/500000)⟩, ⟨468, true, (371937/1000000)⟩, ⟨246, true, (396413/1000000)⟩, ⟨125, true, (718521/1000000)⟩, ⟨49, true, (723907/1000000)⟩, ⟨478, true, (185937/1000000)⟩, ⟨157, false, (19391/50000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨358, true, (21799/200000)⟩, ⟨38, true, (61213/500000)⟩, ⟨468, true, (371937/1000000)⟩, ⟨246, true, (396413/1000000)⟩, ⟨125, true, (718521/1000000)⟩, ⟨49, true, (723907/1000000)⟩, ⟨157, false, (19391/50000)⟩, ⟨247, true, (159499/1000000)⟩, ⟨146, false, (155841/500000)⟩, ⟨149, true, (31609/250000)⟩, ⟨127, true, (164957/500000)⟩, ⟨123, true, (113731/250000)⟩, ⟨17, true, (335563/1000000)⟩, ⟨469, false, (41163/100000)⟩, ⟨46, true, (155903/500000)⟩, ⟨45, true, (14259/50000)⟩, ⟨25, true, (85887/250000)⟩, ⟨567, true, (118671/1000000)⟩, ⟨147, true, (106177/500000)⟩, ⟨146, true, (26191/125000)⟩, ⟨16, true, (116757/1000000)⟩, ⟨79, false, (456617/1000000)⟩, ⟨135, false, (874153/1000000)⟩, ⟨125, false, (162146694871/200000000000)⟩, ⟨246, false, (282777607793/500000000000)⟩, ⟨123, false, (600954935971/1000000000000)⟩, ⟨58, false, (432237/500000)⟩, ⟨49, false, (204108957489/250000000000)⟩, ⟨14, false, (148049/200000)⟩, ⟨35, false, (874153/1000000)⟩, ⟨25, false, (11416141871/25000000000)⟩, ⟨23, false, (15625482971/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31363366701/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (378389/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (11189078311/15625000000)⟩, ⟨245, true, (38018504547/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (244893739189/500000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨35, true, (378389/500000)⟩, ⟨34, true, (106223044187/250000000000)⟩, ⟨24, true, (6481014201/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 7, 8, 11, 13, 14, 15, 17, 18, 19, 20, 21, 24, 26, 27, 32, 54, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 13, [4, 39, 42, 40, 25], ⟨156, true, (228307/1000000)⟩⟩, ⟨.polynomial 15, [15, 35, 21, 37, 9], ⟨67, true, (1023/8000)⟩⟩, ⟨.polynomial 54, [16, 35, 49, 21, 15], ⟨16, true, (23557/200000)⟩⟩, ⟨.polynomial 44, [6, 37, 45, 39, 11], ⟨267, true, (146031/1000000)⟩⟩, ⟨.polynomial 50, [53, 14, 16, 47, 10], ⟨27, true, (79791/500000)⟩⟩, ⟨.polynomial 17, [16, 19, 44, 60, 47, 59, 33], ⟨236, true, (271059/1000000)⟩⟩, ⟨.polynomial 45, [40, 11, 42, 54, 24, 53, 27], ⟨146, true, (209631/1000000)⟩⟩, ⟨.polynomial 24, [60, 39, 7, 5, 8, 24, 33], ⟨367, true, (57171/500000)⟩⟩]
def state40 : List Endpoint := [⟨367, true, (57171/500000)⟩, ⟨146, true, (209631/1000000)⟩, ⟨236, true, (271059/1000000)⟩, ⟨27, true, (79791/500000)⟩, ⟨267, true, (146031/1000000)⟩, ⟨16, true, (23557/200000)⟩, ⟨67, true, (1023/8000)⟩, ⟨156, true, (228307/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 25, [23, 42, 46, 6, 58, 44, 36], ⟨567, true, (59517/500000)⟩⟩, ⟨.polynomial 26, [18, 7, 57, 45, 14, 43, 37], ⟨679, true, (15559/125000)⟩⟩, ⟨.polynomial 48, [41, 26, 39], ⟨235, false, (655609/1000000)⟩⟩, ⟨.polynomial 29, [62, 9, 47], ⟨46, true, (2511/8000)⟩⟩, ⟨.polynomial 53, [0, 39, 59], ⟨469, false, (409561/1000000)⟩⟩, ⟨.polynomial 55, [10, 11, 47], ⟨17, true, (16933/50000)⟩⟩, ⟨.polynomial 56, [25, 37, 54], ⟨235, true, (50121/125000)⟩⟩, ⟨.polynomial 30, [9, 57, 54], ⟨123, true, (457059/1000000)⟩⟩]
def state41 : List Endpoint := [⟨123, true, (457059/1000000)⟩, ⟨235, true, (50121/125000)⟩, ⟨17, true, (16933/50000)⟩, ⟨469, false, (409561/1000000)⟩, ⟨46, true, (2511/8000)⟩, ⟨235, false, (655609/1000000)⟩, ⟨679, true, (15559/125000)⟩, ⟨567, true, (59517/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 33, [58, 12, 50], ⟨127, true, (332031/1000000)⟩⟩, ⟨.polynomial 35, [22, 45], ⟨149, true, (63253/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [48, 61, 67, 13, 71, 3], ⟨357, true, (47157/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,1, true⟩, [47, 12, 16, 7, 47], ⟨146, false, (61717/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, true⟩, [45, 59, 62, 14, 9, 42], ⟨356, false, (141011/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [45, 57, 17, 28, 25, 59, 20], ⟨157, true, (15749/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [45, 0, 5, 65, 67, 66], ⟨247, true, (31999/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,1, true⟩, [46, 1, 6, 66, 46], ⟨157, false, (385703/1000000)⟩⟩]
def state42 : List Endpoint := [⟨157, false, (385703/1000000)⟩, ⟨247, true, (31999/200000)⟩, ⟨157, true, (15749/62500)⟩, ⟨356, false, (141011/200000)⟩, ⟨146, false, (61717/200000)⟩, ⟨357, true, (47157/200000)⟩, ⟨149, true, (63253/500000)⟩, ⟨127, true, (332031/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨157, false, (385703/1000000)⟩, ⟨247, true, (31999/200000)⟩, ⟨356, false, (141011/200000)⟩, ⟨146, false, (61717/200000)⟩, ⟨357, true, (47157/200000)⟩, ⟨149, true, (63253/500000)⟩, ⟨127, true, (332031/1000000)⟩, ⟨123, true, (457059/1000000)⟩, ⟨17, true, (16933/50000)⟩, ⟨469, false, (409561/1000000)⟩, ⟨46, true, (2511/8000)⟩, ⟨679, true, (15559/125000)⟩, ⟨567, true, (59517/500000)⟩, ⟨367, true, (57171/500000)⟩, ⟨146, true, (209631/1000000)⟩, ⟨267, true, (146031/1000000)⟩, ⟨16, true, (23557/200000)⟩, ⟨468, true, (371937/1000000)⟩, ⟨125, false, (162146694871/200000000000)⟩, ⟨246, false, (282777607793/500000000000)⟩, ⟨123, false, (600954935971/1000000000000)⟩, ⟨14, false, (148049/200000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31363366701/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (378389/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (106223044187/250000000000)⟩, ⟨24, true, (6481014201/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 20, 21, 26, 47, 48, 49, 52, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 70, 71, 72, 73, 75, 76, 78, 79, 80] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [2, 12, 13, 4, 31, 27, 17], ⟨478, true, (93141/500000)⟩⟩, ⟨.polynomial 37, [27, 12], ⟨49, true, (362161/500000)⟩⟩, ⟨.polynomial 38, [14, 26], ⟨125, true, (179721/250000)⟩⟩, ⟨.polynomial 40, [4, 18, 29], ⟨246, true, (199513/500000)⟩⟩, ⟨.polynomial 41, [30, 3, 26], ⟨468, true, (186141/500000)⟩⟩, ⟨.polynomial 13, [2, 34, 37, 35, 25], ⟨156, true, (57091/250000)⟩⟩, ⟨.polynomial 15, [16, 30, 22, 32, 9], ⟨67, true, (130091/1000000)⟩⟩, ⟨.polynomial 54, [17, 30, 42, 21, 16], ⟨16, true, (118873/1000000)⟩⟩]
def state43 : List Endpoint := [⟨16, true, (118873/1000000)⟩, ⟨67, true, (130091/1000000)⟩, ⟨156, true, (57091/250000)⟩, ⟨468, true, (186141/500000)⟩, ⟨246, true, (199513/500000)⟩, ⟨125, true, (179721/250000)⟩, ⟨49, true, (362161/500000)⟩, ⟨478, true, (93141/500000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 44, [4, 32, 40, 34, 11], ⟨267, true, (37071/250000)⟩⟩, ⟨.polynomial 50, [46, 15, 17, 42, 9], ⟨27, true, (32343/200000)⟩⟩, ⟨.polynomial 17, [17, 20, 39, 51, 42, 50, 31], ⟨236, true, (68309/250000)⟩⟩, ⟨.polynomial 26, [16, 4, 47, 37, 9, 35, 32], ⟨679, true, (24983/200000)⟩⟩, ⟨.polynomial 27, [2, 49, 45], ⟨25, true, (69543/200000)⟩⟩, ⟨.polynomial 29, [51, 6, 39], ⟨46, true, (316091/1000000)⟩⟩, ⟨.polynomial 55, [6, 7, 38], ⟨17, true, (85491/250000)⟩⟩, ⟨.polynomial 58, [8, 50, 3], ⟨79, true, (174003/500000)⟩⟩]
def state44 : List Endpoint := [⟨79, true, (174003/500000)⟩, ⟨17, true, (85491/250000)⟩, ⟨46, true, (316091/1000000)⟩, ⟨25, true, (69543/200000)⟩, ⟨679, true, (24983/200000)⟩, ⟨236, true, (68309/250000)⟩, ⟨27, true, (32343/200000)⟩, ⟨267, true, (37071/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 30, [5, 48, 45], ⟨123, true, (114809/250000)⟩⟩, ⟨.polynomial 33, [49, 8, 41], ⟨127, true, (83571/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [37, 44, 9, 19, 15, 46, 12], ⟨157, true, (5043/20000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,1, true⟩, [37, 0, 1, 52, 37], ⟨157, false, (7669/20000)⟩⟩]
def state45 : List Endpoint := [⟨157, false, (7669/20000)⟩, ⟨157, true, (5043/20000)⟩, ⟨127, true, (83571/250000)⟩, ⟨123, true, (114809/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-69543/200000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-114809/250000),[])]
def factor5 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-179721/250000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-186141/500000),[])]
def factor9 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-85491/250000),[])]
def factor12 : Polynomial := [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8]), ((7669/20000),[])]
def factor13 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-316091/1000000),[])]
def factor18 : Polynomial := [(1,[2]),(-1,[4])]
def factor19 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]),(-1,[3])]
def factor26 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-362161/500000),[])]
def factor27 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-174003/500000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state45, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨25, true, (69543/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((69543/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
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
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (114809/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((114809/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨125, true, (179721/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((179721/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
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
  · have he := hb (⟨468, true, (186141/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((186141/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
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
  · have he := hb (⟨17, true, (85491/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((85491/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, false, (7669/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,1,7)) ≤ (((7669/20000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (316091/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((316091/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨49, true, (362161/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((362161/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (174003/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((174003/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((5811/40000),(176233/1000000)), ((231571/1000000),(43003/125000)), ((774721/1000000),(427201/500000)), ((598497/1000000),(784019/1000000)), ((774721/1000000),(427201/500000)), ((20977/25000),(861323/1000000)), ((48489/250000),(222631/1000000)), ((549113/1000000),(585097/1000000)), ((236509/500000),(574141/1000000)), ((451899/1000000),(305759/500000)), ((916689/1000000),1), ((5811/40000),(185599/500000)), ((9189/50000),(123807/500000)), ((974401/1000000),1)]

def box0 : Box := [((67763/500000),(181771/1000000)), ((230453/1000000),(174887/500000)), ((378389/500000),(872547/1000000)), ((129473/250000),(874153/1000000)), ((385621/500000),(874153/1000000)), ((414763/500000),(875771/1000000)), ((80791/500000),(292693/1000000)), ((97827/200000),(611169/1000000)), ((104099/250000),(149851/250000)), ((196607/500000),(321317/500000)), ((225109/250000),1), ((144477/1000000),(489923/1000000)), ((62817/500000),(164559/500000)), ((960207/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,false,(90909/250000)⟩, ⟨1,1,true,(230453/1000000)⟩, ⟨2,0,false,(181771/1000000)⟩, ⟨2,5,true,(414763/500000)⟩, ⟨3,11,true,(144477/1000000)⟩, ⟨4,1,false,(174887/500000)⟩, ⟨5,4,true,(385621/500000)⟩, ⟨6,2,false,(872547/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((67763/500000),(181771/1000000)), ((230453/1000000),(174887/500000)), ((378389/500000),(872547/1000000)), ((585553/1000000),(874153/1000000)), ((385621/500000),(874153/1000000)), ((414763/500000),(175151/200000)), ((80791/500000),(292693/1000000)), ((97827/200000),(611169/1000000)), ((104099/250000),(149851/250000)), ((196607/500000),(321317/500000)), ((180673/200000),1), ((144477/1000000),(107531/250000)), ((126629/1000000),(41077/125000)), ((192083/200000),1)]
def cutGroup1 : List Cut := [⟨6,3,true,(526843/1000000)⟩, ⟨6,10,true,(180673/200000)⟩, ⟨7,5,false,(175151/200000)⟩, ⟨7,12,false,(41077/125000)⟩, ⟨7,13,true,(192083/200000)⟩, ⟨8,3,true,(585553/1000000)⟩, ⟨8,11,false,(107531/250000)⟩, ⟨9,12,true,(126629/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((67763/500000),(181771/1000000)), ((230453/1000000),(174887/500000)), ((378389/500000),(872547/1000000)), ((585553/1000000),(874153/1000000)), ((385621/500000),(874153/1000000)), ((414763/500000),(175151/200000)), ((86967/500000),(27901/100000)), ((97827/200000),(121399/200000)), ((46197/100000),(29503/50000)), ((54553/125000),(317791/500000)), ((180673/200000),1), ((144477/1000000),(107531/250000)), ((126629/1000000),(41077/125000)), ((192083/200000),1)]
def cutGroup2 : List Cut := [⟨10,6,false,(27901/100000)⟩, ⟨10,7,false,(121399/200000)⟩, ⟨11,8,true,(46197/100000)⟩, ⟨12,9,true,(434453/1000000)⟩, ⟨13,9,false,(317791/500000)⟩, ⟨14,9,true,(54553/125000)⟩, ⟨15,8,false,(29503/50000)⟩, ⟨16,6,true,(86967/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((72419/500000),(181771/1000000)), ((230453/1000000),(174887/500000)), ((385621/500000),(218121/250000)), ((585553/1000000),(874153/1000000)), ((385621/500000),(218121/250000)), ((414763/500000),(875311/1000000)), ((86967/500000),(27901/100000)), ((529891/1000000),(121399/200000)), ((46197/100000),(29503/50000)), ((54553/125000),(317791/500000)), ((180673/200000),1), ((72419/500000),(107531/250000)), ((126629/1000000),(41077/125000)), ((192083/200000),1)]
def cutGroup3 : List Cut := [⟨17,7,true,(529891/1000000)⟩, ⟨18,2,true,(385621/500000)⟩, ⟨18,4,false,(872547/1000000)⟩, ⟨19,0,true,(72419/500000)⟩, ⟨20,11,true,(72419/500000)⟩, ⟨21,2,false,(218121/250000)⟩, ⟨22,4,false,(218121/250000)⟩, ⟨23,5,false,(875311/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((36213/250000),(181311/1000000)), ((7223/31250),(174887/500000)), ((385621/500000),(218121/250000)), ((585553/1000000),(218121/250000)), ((385621/500000),(218121/250000)), ((209713/250000),(875311/1000000)), ((86967/500000),(27901/100000)), ((529891/1000000),(121399/200000)), ((46197/100000),(29503/50000)), ((54553/125000),(317791/500000)), ((180673/200000),1), ((72419/500000),(107531/250000)), ((63657/500000),(296859/1000000)), ((192083/200000),1)]
def cutGroup4 : List Cut := [⟨23,12,false,(326947/1000000)⟩, ⟨24,12,true,(63657/500000)⟩, ⟨25,3,false,(218121/250000)⟩, ⟨0,0,true,(36213/250000)⟩, ⟨1,1,true,(7223/31250)⟩, ⟨26,12,false,(296859/1000000)⟩, ⟨2,0,false,(181311/1000000)⟩, ⟨2,5,true,(209713/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((36213/250000),(181311/1000000)), ((7223/31250),(34783/100000)), ((385621/500000),(872161/1000000)), ((585553/1000000),(218121/250000)), ((771741/1000000),(218121/250000)), ((209713/250000),(875197/1000000)), ((86967/500000),(27901/100000)), ((529891/1000000),(121399/200000)), ((46197/100000),(29503/50000)), ((54553/125000),(317791/500000)), ((915853/1000000),1), ((145007/1000000),(107531/250000)), ((63657/500000),(2363/8000)), ((968959/1000000),1)]
def cutGroup5 : List Cut := [⟨3,11,true,(145007/1000000)⟩, ⟨4,1,false,(34783/100000)⟩, ⟨5,4,true,(771741/1000000)⟩, ⟨6,2,false,(872161/1000000)⟩, ⟨6,10,true,(915853/1000000)⟩, ⟨7,5,false,(875197/1000000)⟩, ⟨7,12,false,(2363/8000)⟩, ⟨7,13,true,(968959/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((36213/250000),(181311/1000000)), ((7223/31250),(34783/100000)), ((385621/500000),(872161/1000000)), ((594391/1000000),(218121/250000)), ((771741/1000000),(218121/250000)), ((209713/250000),(875197/1000000)), ((86967/500000),(237847/1000000)), ((529891/1000000),(297013/500000)), ((234111/500000),(29503/50000)), ((219879/500000),(155429/250000)), ((915853/1000000),1), ((145007/1000000),(52727/125000)), ((77741/500000),(2363/8000)), ((968959/1000000),1)]
def cutGroup6 : List Cut := [⟨8,3,true,(594391/1000000)⟩, ⟨8,11,false,(52727/125000)⟩, ⟨9,12,true,(77741/500000)⟩, ⟨10,6,false,(237847/1000000)⟩, ⟨10,7,false,(297013/500000)⟩, ⟨11,8,true,(234111/500000)⟩, ⟨12,9,true,(219879/500000)⟩, ⟨13,9,false,(155429/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((3627/25000),(181311/1000000)), ((7223/31250),(34783/100000)), ((771741/1000000),(872161/1000000)), ((594391/1000000),(218121/250000)), ((771741/1000000),(872161/1000000)), ((209713/250000),(875197/1000000)), ((4469/25000),(237847/1000000)), ((270651/500000),(297013/500000)), ((234111/500000),(72627/125000)), ((28021/62500),(155429/250000)), ((915853/1000000),1), ((145007/1000000),(52727/125000)), ((77741/500000),(291821/1000000)), ((968959/1000000),1)]
def cutGroup7 : List Cut := [⟨14,9,true,(28021/62500)⟩, ⟨27,6,true,(4469/25000)⟩, ⟨27,12,false,(291821/1000000)⟩, ⟨15,8,false,(72627/125000)⟩, ⟨17,7,true,(270651/500000)⟩, ⟨18,2,true,(771741/1000000)⟩, ⟨18,4,false,(872161/1000000)⟩, ⟨19,0,true,(3627/25000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((3627/25000),(176233/1000000)), ((231571/1000000),(34783/100000)), ((771741/1000000),(872149/1000000)), ((594391/1000000),(870233/1000000)), ((771741/1000000),(872149/1000000)), ((209713/250000),(870233/1000000)), ((4469/25000),(237847/1000000)), ((270651/500000),(297013/500000)), ((234111/500000),(72627/125000)), ((28021/62500),(155429/250000)), ((915853/1000000),1), ((3627/25000),(52727/125000)), ((77741/500000),(290663/1000000)), ((968959/1000000),1)]
def cutGroup8 : List Cut := [⟨20,11,true,(3627/25000)⟩, ⟨21,2,false,(872149/1000000)⟩, ⟨22,4,false,(872149/1000000)⟩, ⟨28,3,false,(870233/1000000)⟩, ⟨23,5,false,(870233/1000000)⟩, ⟨1,1,true,(231571/1000000)⟩, ⟨26,12,false,(290663/1000000)⟩, ⟨2,0,false,(176233/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((3627/25000),(176233/1000000)), ((231571/1000000),(344433/1000000)), ((771741/1000000),(435867/500000)), ((598497/1000000),(870233/1000000)), ((774721/1000000),(872149/1000000)), ((20977/25000),(870233/1000000)), ((4469/25000),(237847/1000000)), ((270651/500000),(297013/500000)), ((234111/500000),(72627/125000)), ((28021/62500),(155429/250000)), ((916689/1000000),1), ((145181/1000000),(52727/125000)), ((77741/500000),(290663/1000000)), ((974401/1000000),1)]
def cutGroup9 : List Cut := [⟨2,5,true,(20977/25000)⟩, ⟨3,11,true,(145181/1000000)⟩, ⟨4,1,false,(344433/1000000)⟩, ⟨5,4,true,(774721/1000000)⟩, ⟨6,2,false,(435867/500000)⟩, ⟨6,10,true,(916689/1000000)⟩, ⟨7,13,true,(974401/1000000)⟩, ⟨8,3,true,(598497/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((3627/25000),(176233/1000000)), ((231571/1000000),(344433/1000000)), ((771741/1000000),(435867/500000)), ((598497/1000000),(870233/1000000)), ((774721/1000000),(872149/1000000)), ((20977/25000),(870233/1000000)), ((4469/25000),(222631/1000000)), ((270651/500000),(585097/1000000)), ((235787/500000),(72627/125000)), ((451899/1000000),(305759/500000)), ((916689/1000000),1), ((145181/1000000),(416917/1000000)), ((9189/50000),(290663/1000000)), ((974401/1000000),1)]
def cutGroup10 : List Cut := [⟨8,11,false,(416917/1000000)⟩, ⟨9,12,true,(9189/50000)⟩, ⟨10,6,false,(222631/1000000)⟩, ⟨10,7,false,(585097/1000000)⟩, ⟨11,8,true,(235787/500000)⟩, ⟨29,9,true,(225699/500000)⟩, ⟨13,9,false,(305759/500000)⟩, ⟨14,9,true,(451899/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((3627/25000),(176233/1000000)), ((231571/1000000),(344433/1000000)), ((774721/1000000),(435867/500000)), ((598497/1000000),(784019/1000000)), ((774721/1000000),(435867/500000)), ((20977/25000),(870233/1000000)), ((48489/250000),(222631/1000000)), ((549113/1000000),(585097/1000000)), ((236509/500000),(574141/1000000)), ((451899/1000000),(305759/500000)), ((916689/1000000),1), ((145181/1000000),(416917/1000000)), ((9189/50000),(123807/500000)), ((974401/1000000),1)]
def cutGroup11 : List Cut := [⟨27,6,true,(48489/250000)⟩, ⟨27,12,false,(123807/500000)⟩, ⟨15,8,false,(574141/1000000)⟩, ⟨17,3,false,(784019/1000000)⟩, ⟨17,7,true,(549113/1000000)⟩, ⟨30,8,true,(236509/500000)⟩, ⟨18,2,true,(774721/1000000)⟩, ⟨18,4,false,(435867/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨19,0,true,(5811/40000)⟩, ⟨19,1,false,(43003/125000)⟩, ⟨20,11,true,(5811/40000)⟩, ⟨21,2,false,(427201/500000)⟩, ⟨21,11,false,(185599/500000)⟩, ⟨22,4,false,(427201/500000)⟩, ⟨23,5,false,(861323/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state45, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBFQ hBHP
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
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  exact coordinate_bounds p hbox hs hstate45


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (2,5,7) true, Bracket.fact (2,1,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,9) true :: Bracket.fact (2,5,7) true :: Bracket.fact (2,1,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-14846281019/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 6 false
            [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6])] ((-118783997517/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,6) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-1485339591/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,5,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-134882585517/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-427304916657/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-78670907841/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((-6143814519/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-32962548387/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-16604658211/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,6,9) false) := by
    apply Bracket.fact_intro (2,6,9) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 9 true
            [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7])] ((19251225787/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-173367770669/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-5289358287/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,7,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-55209/100000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,5,6) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-10029/50000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,5,7) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-192199241813/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (3,6,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-5953263857/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,6,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-37363525229/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb17 := (Bracket.fact (4,7,9) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-101514561321/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (5,6,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-22659639717/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (5,7,8) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-19590230333/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb20 := (Bracket.fact (1,6,8) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-25311203111/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb21 := (Bracket.fact (6,8,9) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((57698237839/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb22 := (Bracket.fact (7,8,9) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBFQ hBHP
  have hm := p.domain.triangle_checked (t := (2,9,1)) (sg := true)
    (ps := [6]) hs (by decide +kernel)
  have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 9 1 true
      [(1,[5, 12]), (-1,[1, 5]), (1,[1, 13])] ((657820743/2500000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ,sgArea,Bracket.eval,
    vertices,sixConfig,nConfig,sarea] at hm hcap
  nlinarith only [hm,hcap]


end Stage2

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEQ hAPS hBFQ hBHP
  have hbox := Stage1.phaseOne_box p hc hbox hAFP hAEQ hAPS hBFQ hBHP
  exact Stage2.excluded p hc hbox hAFP hAEQ hAPS hBFQ hBHP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rppppm
