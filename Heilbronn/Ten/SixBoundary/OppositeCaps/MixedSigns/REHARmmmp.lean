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

/-! The scalar contradiction of the HA/RE route Rmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmmmp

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

def facts : List SFact := [Bracket.fact (2,4,7) false, Bracket.fact (2,5,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (9,2,7) true, Bracket.fact (5,0,7) true, Bracket.fact (2,4,6) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) true, Bracket.fact (1,6,2) false, Bracket.fact (6,9,0) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) false, Bracket.fact (2,5,6) false, Bracket.fact (3,5,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) false :: Bracket.fact (2,5,6) false :: Bracket.fact (3,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, base_holds p hc⟩⟩⟩⟩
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
  let tb11 := (Bracket.fact (1,6,2) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,8) false) :: tb3
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨1, .hull 6, .central false, .hull 4, false, false⟩]) ht3 (by rfl)
  let tb15 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,2) true) :: tb11
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
  have hf15 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    exact p.exit_cap_outside (k := 1) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb16 := (Bracket.fact (2,4,6) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,0,7) true) := by
    apply Bracket.fact_intro (5,0,7) true
    exact p.entry_cap_outside (k := 5) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb17 := (Bracket.fact (5,0,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb18 := (Bracket.fact (9,2,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  let tb21 := (Bracket.fact (2,5,7) false) :: (Bracket.fact (0,7,9) true) :: (Bracket.fact (0,4,7) false) :: tb18
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyTrace_sound (steps := [(⟨0,2,4,6,7⟩, Bracket.fact (0,4,7) false), (⟨0,2,4,7,9⟩, Bracket.fact (0,7,9) true), (⟨2,0,5,6,7⟩, Bracket.fact (2,5,7) false)]) ht18 (by decide +kernel)
  have hf21 : SFact.Holds W (Bracket.fact (2,4,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 4) (W 0) := ⟨Bracket.read_sound (b := (2,4,6)) (sg := true) ht21 (by decide), Bracket.read_sound (b := (4,0,6)) (sg := true) ht21 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht21 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 4) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,0,7)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (2,4,7) false
    exact h
  let tb22 := (Bracket.fact (2,4,7) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (279/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10257793639/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (347/500)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,2,3)]), (1,[(2,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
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
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,4,8⟩
def clause : Clause := [[(-1,[23, 48]), (-1,[24, 38]), (1,[28, 34])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,4,6,7⟩
def clause : Clause := [[(-1,[34, 67]), (1,[36, 47]), (-1,[37, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,6⟩
def clause : Clause := [[(-1,[23, 356]), (1,[35, 236]), (-1,[36, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [[(1,[234, 358]), (-1,[235, 348]), (-1,[238, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,5,6,7⟩
def clause : Clause := [[(-1,[235, 367]), (-1,[236, 357]), (1,[237, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,2,3,6⟩
def clause : Clause := [[(-1,[25, 356]), (-1,[35, 256]), (1,[56, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,2,3,7,8⟩
def clause : Clause := [[(1,[235, 578]), (-1,[257, 358]), (-1,[258, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨6,0,2,3,7⟩
def clause : Clause := [[(-1,[26, 367]), (1,[36, 267]), (-1,[67, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,0,3,7,8⟩
def clause : Clause := [[(-1,[36, 678]), (-1,[67, 368]), (1,[68, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,2,3,6⟩
def clause : Clause := [[(-1,[27, 367]), (1,[37, 267]), (-1,[67, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨7,0,3,6,8⟩
def clause : Clause := [[(-1,[37, 678]), (-1,[67, 378]), (1,[78, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,2,3,4⟩
def clause : Clause := [[(-1,[28, 348]), (1,[38, 248]), (-1,[48, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,4,5,7⟩
def clause : Clause := [[(-1,[48, 578]), (1,[58, 478]), (-1,[78, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,4,6,7⟩
def clause : Clause := [[(-1,[48, 678]), (-1,[68, 478]), (1,[78, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 4 3 5 7 8
def clause : Clause := [[(-1,[357, 48]), (1,[578, 34]), (-1,[378, 45]), (-1,[358, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 5 0 3 7 8
def clause : Clause := [[(1,[37, 258]), (-1,[378, 25]), (-1,[78, 235]), (-1,[38, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 0 6 7 8
def clause : Clause := [[(-1,[67, 258]), (-1,[678, 25]), (-1,[78, 256]), (1,[68, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 0 2 6 8
def clause : Clause := [[(-1,[26, 358]), (1,[268, 35]), (-1,[68, 235]), (-1,[28, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 0 4 7 8
def clause : Clause := [[(-1,[47, 358]), (1,[478, 35]), (-1,[78, 345]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(-1,[67, 358]), (-1,[678, 35]), (1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 5 2 6 7 8
def clause : Clause := [[(-1,[267, 358]), (-1,[678, 235]), (1,[278, 356]), (-1,[268, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [[(-1,[46, 137]), (1,[467, 13]), (-1,[67, 134]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 7 0 2 5 8
def clause : Clause := [[(-1,[25, 678]), (-1,[258, 67]), (1,[58, 267]), (-1,[28, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 7 0 3 4 8
def clause : Clause := [[(-1,[34, 678]), (-1,[348, 67]), (1,[48, 367]), (-1,[38, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(-1,[34, 678]), (-1,[347, 68]), (-1,[47, 368]), (1,[37, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(-1,[46]), (-1,[67]), (1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(-1,[256]), (-1,[267]), (1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (-1,[478]), (1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨0,2,4,6,7⟩
def clause : Clause := [[(-1,[24, 67]), (1,[26, 47]), (-1,[27, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨2,3,5,6,7⟩
def clause : Clause := [[(-1,[235, 267]), (1,[236, 257]), (-1,[237, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(-1,[56, 678]), (-1,[67, 568]), (1,[68, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨7,0,2,5,6⟩
def clause : Clause := [[(-1,[27, 567]), (1,[57, 267]), (-1,[67, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨7,0,2,6,8⟩
def clause : Clause := [[(-1,[27, 678]), (-1,[67, 278]), (1,[78, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(1,[37, 578]), (-1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨7,0,4,6,8⟩
def clause : Clause := [[(-1,[47, 678]), (-1,[67, 478]), (1,[78, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨7,0,5,6,8⟩
def clause : Clause := [[(-1,[57, 678]), (-1,[67, 578]), (1,[78, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨7,3,5,6,8⟩
def clause : Clause := [[(-1,[357, 678]), (1,[367, 578]), (-1,[378, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨8,0,2,3,7⟩
def clause : Clause := [[(-1,[28, 378]), (1,[38, 278]), (-1,[78, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 0 7 2 3 5 6
def clause : Clause := [[(-1,[235, 67]), (-1,[356, 27]), (-1,[256, 37]), (1,[236, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 2 3 0 5 7 8
def clause : Clause := [[(-1,[57, 238]), (-1,[578, 23]), (-1,[78, 235]), (1,[58, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 2 5 0 3 6 7
def clause : Clause := [[(1,[36, 257]), (-1,[367, 25]), (-1,[67, 235]), (-1,[37, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 6 7 0 2 3 5
def clause : Clause := [[(-1,[23, 567]), (-1,[235, 67]), (1,[35, 267]), (-1,[25, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 7 8 0 2 5 6
def clause : Clause := [[(-1,[25, 678]), (-1,[256, 78]), (1,[56, 278]), (-1,[26, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause]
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
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    signed_clause hs C40.terms (by
      have hS := p.triangle_spread (i := 4) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 4) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C41.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [2, 14], ⟨267, false, (153139/1000000)⟩⟩, ⟨.polynomial 0, [3, 24], ⟨367, false, (153139/1000000)⟩⟩, ⟨.polynomial 1, [7, 39, 34], ⟨468, false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [8, 34, 13], ⟨47, false, (566989/1000000)⟩⟩, ⟨.polynomial 3, [6, 33, 30], ⟨356, false, (566989/1000000)⟩⟩, ⟨.polynomial 4, [7, 33, 22], ⟨257, false, (566989/1000000)⟩⟩, ⟨.polynomial 5, [53, 41, 52, 45, 14], ⟨28, true, (108087/1000000)⟩⟩, ⟨.polynomial 6, [49, 40, 47, 44, 3], ⟨36, true, (129087/1000000)⟩⟩]
def state0 : List Endpoint := [⟨36, true, (129087/1000000)⟩, ⟨28, true, (108087/1000000)⟩, ⟨257, false, (566989/1000000)⟩, ⟨356, false, (566989/1000000)⟩, ⟨47, false, (566989/1000000)⟩, ⟨468, false, (566989/1000000)⟩, ⟨367, false, (153139/1000000)⟩, ⟨267, false, (153139/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [55, 26, 0, 38, 15], ⟨236, true, (131813/1000000)⟩⟩, ⟨.polynomial 8, [39, 29, 36, 31, 12], ⟨358, true, (23039/200000)⟩⟩, ⟨.polynomial 9, [40, 24, 1, 27, 5], ⟨237, true, (135453/1000000)⟩⟩, ⟨.polynomial 10, [56, 29, 52, 37, 13], ⟨56, true, (72623/500000)⟩⟩, ⟨.polynomial 11, [37, 2, 36, 29, 14], ⟨578, true, (32099/250000)⟩⟩, ⟨.polynomial 12, [57, 27, 46, 4, 12], ⟨36, true, (136527/1000000)⟩⟩, ⟨.polynomial 13, [0, 23, 47, 27, 12], ⟨68, true, (139389/1000000)⟩⟩, ⟨.polynomial 14, [58, 29, 48, 4, 14], ⟨37, true, (138737/1000000)⟩⟩]
def state1 : List Endpoint := [⟨37, true, (138737/1000000)⟩, ⟨68, true, (139389/1000000)⟩, ⟨36, true, (136527/1000000)⟩, ⟨578, true, (32099/250000)⟩, ⟨56, true, (72623/500000)⟩, ⟨237, true, (135453/1000000)⟩, ⟨358, true, (23039/200000)⟩, ⟨236, true, (131813/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [0, 25, 49, 28, 14], ⟨78, true, (140731/1000000)⟩⟩, ⟨.polynomial 16, [10, 37, 52, 44, 18], ⟨38, true, (113023/1000000)⟩⟩, ⟨.polynomial 17, [53, 5, 1, 29, 22], ⟨478, true, (58297/500000)⟩⟩, ⟨.polynomial 18, [54, 28, 4, 0, 16], ⟨78, true, (4453/31250)⟩⟩, ⟨.polynomial 19, [37, 55, 32, 58, 10, 56, 28], ⟨578, true, (133571/1000000)⟩⟩, ⟨.polynomial 20, [33, 66, 1, 51, 3, 46, 21], ⟨37, true, (34639/200000)⟩⟩, ⟨.polynomial 21, [55, 46, 31, 67, 2, 48, 16], ⟨68, true, (163559/1000000)⟩⟩, ⟨.polynomial 22, [67, 13, 0, 53, 16, 41, 30], ⟨268, true, (44033/250000)⟩⟩]
def state2 : List Endpoint := [⟨268, true, (44033/250000)⟩, ⟨68, true, (163559/1000000)⟩, ⟨37, true, (34639/200000)⟩, ⟨578, true, (133571/1000000)⟩, ⟨78, true, (4453/31250)⟩, ⟨478, true, (58297/500000)⟩, ⟨38, true, (113023/1000000)⟩, ⟨78, true, (140731/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [60, 14, 4, 46, 59, 41, 31], ⟨478, true, (130383/1000000)⟩⟩, ⟨.polynomial 24, [58, 15, 34, 66, 2, 42, 20], ⟨78, true, (31911/200000)⟩⟩, ⟨.polynomial 25, [49, 16, 35, 56, 2, 43, 21], ⟨278, true, (161617/1000000)⟩⟩, ⟨.polynomial 26, [64, 42, 60, 48, 63, 43, 33], ⟨467, true, (14257/125000)⟩⟩, ⟨.polynomial 27, [16, 43, 61, 47, 62, 44, 34], ⟨567, true, (60709/500000)⟩⟩, ⟨.polynomial 28, [67, 41, 40, 7, 64, 46, 33], ⟨347, true, (109289/1000000)⟩⟩, ⟨.polynomial 29, [75, 39, 54, 63, 23, 1, 34], ⟨267, true, (105657/1000000)⟩⟩, ⟨.polynomial 30, [73, 40, 51, 64, 13, 3, 36], ⟨367, true, (1429/12500)⟩⟩]
def state3 : List Endpoint := [⟨367, true, (1429/12500)⟩, ⟨267, true, (105657/1000000)⟩, ⟨347, true, (109289/1000000)⟩, ⟨567, true, (60709/500000)⟩, ⟨467, true, (14257/125000)⟩, ⟨278, true, (161617/1000000)⟩, ⟨78, true, (31911/200000)⟩, ⟨478, true, (130383/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨367, true, (1429/12500)⟩, ⟨267, true, (105657/1000000)⟩, ⟨347, true, (109289/1000000)⟩, ⟨567, true, (60709/500000)⟩, ⟨467, true, (14257/125000)⟩, ⟨278, true, (161617/1000000)⟩, ⟨78, true, (31911/200000)⟩, ⟨478, true, (130383/1000000)⟩, ⟨68, true, (163559/1000000)⟩, ⟨578, true, (133571/1000000)⟩, ⟨38, true, (113023/1000000)⟩, ⟨56, true, (72623/500000)⟩, ⟨358, true, (23039/200000)⟩, ⟨28, true, (108087/1000000)⟩, ⟨468, false, (566989/1000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 14, 20, 22, 25, 29, 32, 34, 36, 37, 39, 40, 41, 43, 44, 45, 49, 52, 56, 58, 59, 62, 65, 67, 68, 69, 74, 76, 77, 78, 79] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [35, 21, 2, 8, 33, 24, 14], ⟨37, true, (95561/500000)⟩⟩, ⟨.polynomial 32, [35, 32, 5], ⟨47, true, (37507/125000)⟩⟩, ⟨.polynomial 33, [20, 8, 9], ⟨47, false, (463051/1000000)⟩⟩, ⟨.polynomial 34, [14, 34, 6], ⟨57, true, (22479/62500)⟩⟩, ⟨.polynomial 35, [21, 10, 13], ⟨57, false, (583369/1000000)⟩⟩, ⟨.polynomial 36, [33, 6, 8], ⟨257, true, (12803/40000)⟩⟩, ⟨.polynomial 37, [31, 6, 9], ⟨356, true, (164369/500000)⟩⟩, ⟨.polynomial 38, [11, 14, 28], ⟨468, true, (337439/1000000)⟩⟩]
def state4 : List Endpoint := [⟨468, true, (337439/1000000)⟩, ⟨356, true, (164369/500000)⟩, ⟨257, true, (12803/40000)⟩, ⟨57, false, (583369/1000000)⟩, ⟨57, true, (22479/62500)⟩, ⟨47, false, (463051/1000000)⟩, ⟨47, true, (37507/125000)⟩, ⟨37, true, (95561/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [11, 17, 29], ⟨568, true, (347989/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [28, 34, 5, 8, 41, 35, 31], ⟨478, true, (4899/31250)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,8, false⟩, [7, 14, 41, 44, 42, 16], ⟨68, true, (171429/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,8, true⟩, [29, 3, 0, 45, 29], ⟨68, false, (6451/20000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [30, 4, 1, 46, 32, 38], ⟨346, false, (5317/10000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [31, 5, 2, 47, 31], ⟨468, false, (6107/12500)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [32, 4, 20, 12, 32], ⟨78, false, (59233/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,8, false⟩, [10, 18, 46, 26, 28, 42, 20], ⟨268, true, (10741/50000)⟩⟩]
def state5 : List Endpoint := [⟨268, true, (10741/50000)⟩, ⟨78, false, (59233/200000)⟩, ⟨468, false, (6107/12500)⟩, ⟨346, false, (5317/10000)⟩, ⟨68, false, (6451/20000)⟩, ⟨68, true, (171429/1000000)⟩, ⟨478, true, (4899/31250)⟩, ⟨568, true, (347989/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [33, 7, 5, 27, 55, 46, 45], ⟨236, true, (105273/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [34, 26, 23, 13, 56, 47, 46], ⟨237, true, (50601/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 2,3, true⟩, [34, 11, 46, 1, 34], ⟨236, false, (331251/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,5, true⟩, [35, 12, 47, 2, 35], ⟨356, false, (449443/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [36, 45, 14, 2, 59, 39], ⟨37, false, (19209/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,8, true⟩, [37, 46, 15, 3, 48, 33], ⟨578, true, (3367/25000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 5,8, false⟩, [37, 13, 6, 50, 37], ⟨568, false, (53151/100000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [10, 27, 23, 25, 62, 61, 59], ⟨27, true, (132991/1000000)⟩⟩]
def state6 : List Endpoint := [⟨27, true, (132991/1000000)⟩, ⟨568, false, (53151/100000)⟩, ⟨578, true, (3367/25000)⟩, ⟨37, false, (19209/50000)⟩, ⟨356, false, (449443/1000000)⟩, ⟨236, false, (331251/1000000)⟩, ⟨237, true, (50601/250000)⟩, ⟨236, true, (105273/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 0,8, false⟩, [10, 45, 14, 28, 56, 13], ⟨78, true, (93557/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [2, 46, 3, 28, 55, 8, 54], ⟨237, true, (28493/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,8, false⟩, [3, 47, 4, 29, 53, 10], ⟨278, true, (21983/125000)⟩⟩, ⟨.polynomial 40, [58, 27], ⟨34, true, (71417/100000)⟩⟩, ⟨.polynomial 41, [59, 28], ⟨35, true, (71417/100000)⟩⟩, ⟨.polynomial 0, [30, 29], ⟨235, true, (726827/1000000)⟩⟩, ⟨.polynomial 0, [46, 30], ⟨267, false, (131819/1000000)⟩⟩, ⟨.polynomial 0, [47, 32], ⟨367, false, (70241/500000)⟩⟩]
def state7 : List Endpoint := [⟨367, false, (70241/500000)⟩, ⟨267, false, (131819/1000000)⟩, ⟨235, true, (726827/1000000)⟩, ⟨35, true, (71417/100000)⟩, ⟨34, true, (71417/100000)⟩, ⟨278, true, (21983/125000)⟩, ⟨237, true, (28493/125000)⟩, ⟨78, true, (93557/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨367, false, (70241/500000)⟩, ⟨267, false, (131819/1000000)⟩, ⟨235, true, (726827/1000000)⟩, ⟨35, true, (71417/100000)⟩, ⟨34, true, (71417/100000)⟩, ⟨278, true, (21983/125000)⟩, ⟨237, true, (28493/125000)⟩, ⟨78, true, (93557/500000)⟩, ⟨27, true, (132991/1000000)⟩, ⟨578, true, (3367/25000)⟩, ⟨37, false, (19209/50000)⟩, ⟨356, false, (449443/1000000)⟩, ⟨236, false, (331251/1000000)⟩, ⟨78, false, (59233/200000)⟩, ⟨68, false, (6451/20000)⟩, ⟨478, true, (4899/31250)⟩, ⟨356, true, (164369/500000)⟩, ⟨257, true, (12803/40000)⟩, ⟨47, true, (37507/125000)⟩, ⟨367, true, (1429/12500)⟩, ⟨267, true, (105657/1000000)⟩, ⟨567, true, (60709/500000)⟩, ⟨38, true, (113023/1000000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 17, 20, 22, 25, 26, 30, 32, 33, 35, 42, 48, 49, 50, 51, 52, 53, 55, 57, 58, 60, 61, 63, 64, 66, 69, 70, 71] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 2, [25, 7, 15], ⟨47, false, (409107/1000000)⟩⟩, ⟨.polynomial 4, [24, 7, 31], ⟨257, false, (86409/200000)⟩⟩, ⟨.polynomial 42, [23, 11, 30], ⟨568, true, (174549/500000)⟩⟩, ⟨.polynomial 5, [42, 38, 41, 25, 30], ⟨28, true, (2869/25000)⟩⟩, ⟨.polynomial 43, [42, 38, 12, 40, 3], ⟨26, true, (18731/200000)⟩⟩, ⟨.polynomial 44, [7, 25, 11, 37, 3], ⟨236, true, (56703/250000)⟩⟩, ⟨.polynomial 9, [8, 25, 0, 36, 17], ⟨237, true, (231807/1000000)⟩⟩, ⟨.polynomial 10, [44, 23, 10, 39, 30], ⟨56, true, (3167/20000)⟩⟩]
def state8 : List Endpoint := [⟨56, true, (3167/20000)⟩, ⟨237, true, (231807/1000000)⟩, ⟨236, true, (56703/250000)⟩, ⟨26, true, (18731/200000)⟩, ⟨28, true, (2869/25000)⟩, ⟨568, true, (174549/500000)⟩, ⟨257, false, (86409/200000)⟩, ⟨47, false, (409107/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [0, 36, 42, 5, 22], ⟨567, true, (146311/1000000)⟩⟩, ⟨.polynomial 14, [17, 28, 43, 2, 10], ⟨37, true, (278879/1000000)⟩⟩, ⟨.polynomial 46, [18, 1, 44, 27, 11], ⟨57, true, (93357/250000)⟩⟩, ⟨.polynomial 47, [19, 39, 45, 16, 12], ⟨78, true, (217901/1000000)⟩⟩, ⟨.polynomial 47, [25, 13, 20, 40, 46], ⟨278, false, (71699/250000)⟩⟩, ⟨.polynomial 48, [2, 42, 1, 43, 23], ⟨578, true, (28629/200000)⟩⟩, ⟨.polynomial 15, [4, 42, 48, 43, 14], ⟨78, true, (123093/500000)⟩⟩, ⟨.polynomial 15, [5, 43, 49, 44, 28], ⟨367, true, (4671/40000)⟩⟩]
def state9 : List Endpoint := [⟨367, true, (4671/40000)⟩, ⟨78, true, (123093/500000)⟩, ⟨578, true, (28629/200000)⟩, ⟨278, false, (71699/250000)⟩, ⟨78, true, (217901/1000000)⟩, ⟨57, true, (93357/250000)⟩, ⟨37, true, (278879/1000000)⟩, ⟨567, true, (146311/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 49, [34, 44, 50, 31, 29], ⟨467, true, (143449/1000000)⟩⟩, ⟨.polynomial 50, [6, 45, 51, 3, 30], ⟨567, true, (162211/1000000)⟩⟩, ⟨.polynomial 51, [48, 46, 47, 0, 18], ⟨578, true, (168951/1000000)⟩⟩, ⟨.polynomial 52, [15, 48, 4, 52, 6], ⟨38, true, (29261/250000)⟩⟩, ⟨.polynomial 53, [22, 54, 36, 28, 52, 10, 32], ⟨57, true, (414337/1000000)⟩⟩, ⟨.polynomial 54, [0, 54, 2, 60, 6, 23, 45], ⟨237, true, (266037/1000000)⟩⟩, ⟨.polynomial 55, [6, 59, 56, 24, 12, 54, 20], ⟨36, true, (25991/100000)⟩⟩, ⟨.polynomial 56, [62, 5, 25, 57, 60, 7, 49], ⟨267, true, (115737/1000000)⟩⟩]
def state10 : List Endpoint := [⟨267, true, (115737/1000000)⟩, ⟨36, true, (25991/100000)⟩, ⟨237, true, (266037/1000000)⟩, ⟨57, true, (414337/1000000)⟩, ⟨38, true, (29261/250000)⟩, ⟨578, true, (168951/1000000)⟩, ⟨567, true, (162211/1000000)⟩, ⟨467, true, (143449/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨267, true, (115737/1000000)⟩, ⟨36, true, (25991/100000)⟩, ⟨237, true, (266037/1000000)⟩, ⟨38, true, (29261/250000)⟩, ⟨578, true, (168951/1000000)⟩, ⟨567, true, (162211/1000000)⟩, ⟨467, true, (143449/1000000)⟩, ⟨78, true, (123093/500000)⟩, ⟨278, false, (71699/250000)⟩, ⟨26, true, (18731/200000)⟩, ⟨34, true, (71417/100000)⟩, ⟨235, false, (189/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 4, 5, 6, 7, 9, 11, 19, 28, 47, 49, 50, 52, 54, 55, 56, 58, 61] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 30, [10, 14, 16, 18, 3, 6, 12], ⟨367, true, (121989/1000000)⟩⟩, ⟨.polynomial 57, [20, 15, 18, 8, 10, 5, 9], ⟨56, true, (5847/31250)⟩⟩, ⟨.polynomial 58, [13, 4, 17], ⟨257, false, (12311/31250)⟩⟩, ⟨.polynomial 36, [20, 0, 3], ⟨567, false, (37043/200000)⟩⟩, ⟨.polynomial 37, [19, 3, 9], ⟨356, true, (943/2500)⟩⟩]
def state11 : List Endpoint := [⟨356, true, (943/2500)⟩, ⟨567, false, (37043/200000)⟩, ⟨257, false, (12311/31250)⟩, ⟨56, true, (5847/31250)⟩, ⟨367, true, (121989/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def zeroSources : List Endpoint := [⟨35, false, (220/251)⟩, ⟨356, true, (943/2500)⟩, ⟨56, true, (5847/31250)⟩, ⟨36, true, (25991/100000)⟩, ⟨67, true, (93/1000)⟩, ⟨367, true, (121989/1000000)⟩, ⟨567, false, (37043/200000)⟩]
def zeroTest : BaryTest := ⟨(0,3,5),6,6,7,true⟩
theorem zeroChecked : zeroTest.upperAt facts (scalarBox zeroSources) = some (-1285662451/13750000000000) := by decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hBFP hCFQ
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
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hzero : ∀ e ∈ zeroSources, e.Holds (areaVars W) := by
    simp only [zeroSources,List.forall_mem_cons]
    exact ⟨hstate11 (⟨35, false, (220/251)⟩) (by decide +kernel), hstate11 (⟨356, true, (943/2500)⟩) (by decide +kernel), hstate11 (⟨56, true, (5847/31250)⟩) (by decide +kernel), hstate11 (⟨36, true, (25991/100000)⟩) (by decide +kernel), hstate11 (⟨67, true, (93/1000)⟩) (by decide +kernel), hstate11 (⟨367, true, (121989/1000000)⟩) (by decide +kernel), hstate11 (⟨567, false, (37043/200000)⟩) (by decide +kernel), List.forall_mem_nil _⟩
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hzero) zeroChecked
  norm_num [zeroTest,BaryTest.target,sgArea,Bracket.eval,sarea_self₁₃] at hh


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  exact Stage0.excluded p hc hbox hAFP hAEP hBFP hCFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmmmp
