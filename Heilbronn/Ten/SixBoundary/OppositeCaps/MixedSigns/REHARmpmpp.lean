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

/-! The scalar contradiction of the HA/RE route Rmpmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpmpp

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (5,7,2) false, Bracket.fact (5,7,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (7,0,4) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,4) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, base_holds p hc⟩⟩⟩⟩⟩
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
  let tb11 := (Bracket.fact (5,7,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (7,0,4) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,4) false) :: (Bracket.fact (2,6,8) false) :: tb3
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 2, false, true⟩, ⟨0, .hull 5, .central true, .hull 4, false, false⟩]) ht3 (by rfl)
  let tb19 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,2) false) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (5,7,2) false) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 4, .central true, .hull 3, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨1, .central false, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨139, false, (69/100)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,4,5) true (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((141208199/251000000))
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
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (283799081883/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-283799081883/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (5180129643639/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-5180129643639/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,2,4,5⟩
def clause : Clause := [[(-1,[23, 345]), (1,[34, 235]), (-1,[35, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(1,[234, 147]), (-1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,0,2,4,6⟩
def clause : Clause := [[(1,[12, 146]), (-1,[14, 126]), (-1,[16, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [[(-1,[45, 126]), (1,[456, 12]), (-1,[56, 124]), (-1,[46, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(-1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (1,[235, 47]), (-1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C12

namespace C13
def terms : SignedPoly := [(1,[(0,5,1)]),(-1,[(0,2,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C13

namespace C14
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C14

namespace C15
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C15

namespace C16
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C16

namespace C17
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨6,0,3,4,5⟩
def clause : Clause := [[(1,[36, 456]), (-1,[46, 356]), (-1,[56, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (1,[136, 25]), (-1,[126, 35]), (-1,[236, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 5 3 4 1 6
def clause : Clause := [[(-1,[134, 56]), (1,[146, 35]), (-1,[136, 45]), (-1,[346, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [[(1,[23]), (1,[13]), (-1,[12]), (-1,[123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,5,8)
def clause : Clause := [[(-1,[45]), (1,[58]), (-1,[48]), (1,[458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def terms : SignedPoly := earSupportTerms (3,2,0,5,4) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [[(1,[23]), (1,[35]), (-1,[25]), (-1,[235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,2,1) 6
def clause : Clause := [[(1,[12]), (-1,[26]), (-1,[126]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [[(1,[45, 16]), (-1,[14, 56]), (-1,[46, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(1,[235, 147]), (-1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [[(1,[12]), (-1,[16]), (-1,[26]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 0 5 2 3 4 1
def clause : Clause := [[(-1,[234, 15]), (-1,[134, 25]), (1,[124, 35]), (-1,[123, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(1,[35, 147]), (-1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 6 0 2 3 1
def clause : Clause := [[(-1,[23, 146]), (-1,[123, 46]), (1,[13, 246]), (-1,[12, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 7 8 2 3 4 6
def clause : Clause := [[(-1,[234, 678]), (1,[346, 278]), (-1,[246, 378]), (-1,[236, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    signed_clause hs C12.terms (by simpa [C12.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C13.terms (by simpa [C13.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.1) (by decide +kernel),
    signed_clause hs C14.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C14.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C15.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C15.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C16.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C16.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    ear_support_clause hs 3 2 0 5 4 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,0,5) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,5) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [7, 35, 34], ⟨456, false, (63/125)⟩⟩, ⟨.polynomial 1, [46, 24, 42, 31, 11], ⟨235, true, (170659/1000000)⟩⟩, ⟨.polynomial 2, [29, 23, 28, 24, 5], ⟨147, true, (127737/1000000)⟩⟩, ⟨.polynomial 3, [39, 27, 36, 30, 14], ⟨146, true, (40131/250000)⟩⟩, ⟨.polynomial 4, [44, 18, 36, 23, 4], ⟨15, true, (1207/12500)⟩⟩, ⟨.polynomial 5, [42, 29, 39, 32, 40, 30, 16], ⟨456, true, (110613/500000)⟩⟩, ⟨.polynomial 6, [47, 30, 25, 48, 1, 35, 14], ⟨256, true, (141601/1000000)⟩⟩, ⟨.polynomial 7, [52, 24, 48, 33, 51, 28, 9], ⟨47, true, (104107/1000000)⟩⟩]
def state0 : List Endpoint := [⟨47, true, (104107/1000000)⟩, ⟨256, true, (141601/1000000)⟩, ⟨456, true, (110613/500000)⟩, ⟨15, true, (1207/12500)⟩, ⟨146, true, (40131/250000)⟩, ⟨147, true, (127737/1000000)⟩, ⟨235, true, (170659/1000000)⟩, ⟨456, false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [50, 42, 1], ⟨25, true, (327601/1000000)⟩⟩, ⟨.polynomial 9, [48, 1, 30], ⟨34, true, (290107/1000000)⟩⟩, ⟨.polynomial 10, [45, 44, 4], ⟨45, true, (203613/500000)⟩⟩, ⟨.polynomial 11, [46, 44, 7], ⟨14, true, (86631/250000)⟩⟩, ⟨.polynomial 12, [42], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 13, [56], ⟨15, true, (279/1000)⟩⟩, ⟨.polynomial 14, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 15, [], ⟨458, false, (249/1000)⟩⟩]
def state1 : List Endpoint := [⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨14, true, (86631/250000)⟩, ⟨45, true, (203613/500000)⟩, ⟨34, true, (290107/1000000)⟩, ⟨25, true, (327601/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [], ⟨459, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [28, 41, 50, 59, 7, 47, 39], ⟨346, true, (19711/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [29, 42, 51, 60, 59, 16, 37], ⟨356, true, (292329/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,1, false⟩, [30, 43, 52, 61, 7, 46], ⟨146, true, (175013/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, true⟩, [31, 44, 53, 62, 12, 46, 17], ⟨467, true, (102837/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [28, 15, 55, 56, 11, 62], ⟨36, true, (102573/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,4, true⟩, [29, 16, 56, 57, 32, 23], ⟨346, false, (687333/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,8, false⟩, [30, 17, 57, 58, 28, 7], ⟨468, false, (58357/100000)⟩⟩]
def state2 : List Endpoint := [⟨468, false, (58357/100000)⟩, ⟨346, false, (687333/1000000)⟩, ⟨36, true, (102573/1000000)⟩, ⟨467, true, (102837/1000000)⟩, ⟨146, true, (175013/1000000)⟩, ⟨356, true, (292329/1000000)⟩, ⟨346, true, (19711/62500)⟩, ⟨459, false, (249/1000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [30, 4, 57, 59, 69, 54, 11], ⟨236, true, (2171/15625)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [1, 38, 40, 4, 15, 3, 63], ⟨37, true, (125937/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [2, 39, 41, 5, 56, 1, 54], ⟨237, true, (129963/1000000)⟩⟩, ⟨.polynomial 17, [5, 61, 8], ⟨35, true, (243951/500000)⟩⟩, ⟨.polynomial 18, [1, 54, 49], ⟨234, true, (315963/1000000)⟩⟩, ⟨.polynomial 1, [74, 52, 1, 0, 39], ⟨235, true, (9893/50000)⟩⟩, ⟨.polynomial 19, [73, 49, 16, 17, 38], ⟨125, true, (151427/500000)⟩⟩, ⟨.polynomial 20, [66, 12, 65, 13, 30], ⟨36, true, (14017/125000)⟩⟩]
def state3 : List Endpoint := [⟨36, true, (14017/125000)⟩, ⟨125, true, (151427/500000)⟩, ⟨235, true, (9893/50000)⟩, ⟨234, true, (315963/1000000)⟩, ⟨35, true, (243951/500000)⟩, ⟨237, true, (129963/1000000)⟩, ⟨37, true, (125937/1000000)⟩, ⟨236, true, (2171/15625)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 21, [19, 66, 56, 4, 7, 18, 44], ⟨136, true, (79773/500000)⟩⟩, ⟨.polynomial 22, [55, 67, 0, 22, 15, 19, 42], ⟨146, true, (110463/500000)⟩⟩, ⟨.polynomial 5, [23, 58, 68, 61, 69, 3, 45], ⟨456, true, (10121/40000)⟩⟩, ⟨.polynomial 6, [7, 59, 54, 77, 21, 10, 43], ⟨256, true, (47281/250000)⟩⟩, ⟨.polynomial 7, [81, 53, 8, 62, 27, 57, 38], ⟨47, true, (112207/1000000)⟩⟩, ⟨.polynomial 23, [22, 80, 45], ⟨123, false, (62999/100000)⟩⟩, ⟨.polynomial 8, [80, 72, 2], ⟨25, true, (93781/250000)⟩⟩, ⟨.polynomial 9, [13, 2, 60], ⟨34, true, (41393/125000)⟩⟩]
def state4 : List Endpoint := [⟨34, true, (41393/125000)⟩, ⟨25, true, (93781/250000)⟩, ⟨123, false, (62999/100000)⟩, ⟨47, true, (112207/1000000)⟩, ⟨256, true, (47281/250000)⟩, ⟨456, true, (10121/40000)⟩, ⟨146, true, (110463/500000)⟩, ⟨136, true, (79773/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨34, true, (41393/125000)⟩, ⟨25, true, (93781/250000)⟩, ⟨123, false, (62999/100000)⟩, ⟨47, true, (112207/1000000)⟩, ⟨456, true, (10121/40000)⟩, ⟨146, true, (110463/500000)⟩, ⟨36, true, (14017/125000)⟩, ⟨235, true, (9893/50000)⟩, ⟨234, true, (315963/1000000)⟩, ⟨237, true, (129963/1000000)⟩, ⟨346, false, (687333/1000000)⟩, ⟨356, true, (292329/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨147, true, (127737/1000000)⟩, ⟨456, false, (63/125)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 5, 6, 8, 10, 11, 13, 17, 21, 23, 24, 25, 26, 37, 39, 41, 42, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 71, 73, 74, 75, 78, 82, 83, 85] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 24, [6, 45, 11], ⟨35, true, (99493/200000)⟩⟩, ⟨.polynomial 10, [47, 46, 5], ⟨45, true, (17561/40000)⟩⟩, ⟨.polynomial 25, [0, 22, 15], ⟨48, false, (68647/100000)⟩⟩, ⟨.polynomial 12, [11], ⟨123, true, (315963/1000000)⟩⟩, ⟨.polynomial 12, [6], ⟨234, false, (62999/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [31, 44, 49, 53, 5, 13, 42], ⟨346, true, (172641/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [32, 45, 50, 54, 5, 13, 40], ⟨356, true, (313553/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, true⟩, [33, 46, 51, 55, 10, 47, 23], ⟨467, true, (4183/40000)⟩⟩]
def state5 : List Endpoint := [⟨467, true, (4183/40000)⟩, ⟨356, true, (313553/1000000)⟩, ⟨346, true, (172641/500000)⟩, ⟨234, false, (62999/100000)⟩, ⟨123, true, (315963/1000000)⟩, ⟨48, false, (68647/100000)⟩, ⟨45, true, (17561/40000)⟩, ⟨35, true, (99493/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 4,8, false⟩, [30, 12, 53, 54, 5, 21], ⟨468, false, (534983/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [30, 14, 53, 55, 59, 17, 5], ⟨236, true, (5923/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,1, false⟩, [5, 46, 50, 19, 51, 47], ⟨147, true, (133819/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [2, 39, 41, 3, 11, 17, 58], ⟨37, true, (34431/250000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [3, 40, 42, 4, 20, 2, 54], ⟨237, true, (141333/1000000)⟩⟩, ⟨.polynomial 26, [21, 31], ⟨235, true, (109929/500000)⟩⟩, ⟨.polynomial 17, [20, 59, 7], ⟨35, true, (518689/1000000)⟩⟩, ⟨.polynomial 18, [2, 55, 51], ⟨234, true, (327333/1000000)⟩⟩]
def state6 : List Endpoint := [⟨234, true, (327333/1000000)⟩, ⟨35, true, (518689/1000000)⟩, ⟨235, true, (109929/500000)⟩, ⟨237, true, (141333/1000000)⟩, ⟨37, true, (34431/250000)⟩, ⟨147, true, (133819/1000000)⟩, ⟨236, true, (5923/40000)⟩, ⟨468, false, (534983/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 19, [65, 50, 31, 12, 39], ⟨125, true, (318479/1000000)⟩⟩, ⟨.polynomial 20, [63, 10, 62, 11, 34], ⟨36, true, (12157/100000)⟩⟩, ⟨.polynomial 21, [14, 63, 57, 3, 8, 33, 45], ⟨136, true, (17237/100000)⟩⟩, ⟨.polynomial 22, [56, 64, 0, 17, 13, 34, 43], ⟨146, true, (242657/1000000)⟩⟩, ⟨.polynomial 5, [18, 59, 65, 61, 66, 3, 46], ⟨456, true, (263201/1000000)⟩⟩, ⟨.polynomial 6, [6, 60, 55, 69, 36, 11, 44], ⟨256, true, (98661/500000)⟩⟩, ⟨.polynomial 7, [72, 54, 7, 62, 23, 58, 41], ⟨47, true, (121879/1000000)⟩⟩, ⟨.polynomial 27, [37, 24, 47], ⟨235, false, (750371/1000000)⟩⟩]
def state7 : List Endpoint := [⟨235, false, (750371/1000000)⟩, ⟨47, true, (121879/1000000)⟩, ⟨256, true, (98661/500000)⟩, ⟨456, true, (263201/1000000)⟩, ⟨146, true, (242657/1000000)⟩, ⟨136, true, (17237/100000)⟩, ⟨36, true, (12157/100000)⟩, ⟨125, true, (318479/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 8, [72, 69, 2], ⟨25, true, (191661/500000)⟩⟩, ⟨.polynomial 9, [13, 2, 61], ⟨34, true, (352603/1000000)⟩⟩, ⟨.polynomial 24, [8, 71, 19], ⟨35, true, (528123/1000000)⟩⟩, ⟨.polynomial 10, [73, 72, 6], ⟨45, true, (449201/1000000)⟩⟩, ⟨.polynomial 25, [0, 48, 41], ⟨48, false, (338147/500000)⟩⟩, ⟨.polynomial 11, [75, 73, 9], ⟨14, true, (428657/1000000)⟩⟩, ⟨.polynomial 12, [14], ⟨123, true, (327333/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [57, 70, 75, 79, 5, 15, 68], ⟨346, true, (356377/1000000)⟩⟩]
def state8 : List Endpoint := [⟨346, true, (356377/1000000)⟩, ⟨123, true, (327333/1000000)⟩, ⟨14, true, (428657/1000000)⟩, ⟨48, false, (338147/500000)⟩, ⟨45, true, (449201/1000000)⟩, ⟨35, true, (528123/1000000)⟩, ⟨34, true, (352603/1000000)⟩, ⟨25, true, (191661/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [58, 71, 76, 80, 5, 18, 66], ⟨356, true, (332689/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, true⟩, [59, 72, 77, 81, 10, 73, 22], ⟨467, true, (21591/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [56, 13, 79, 80, 4, 49], ⟨16, true, (95379/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,8, false⟩, [57, 14, 80, 81, 6, 48], ⟨468, false, (10551/20000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [57, 16, 1, 82, 86, 20, 5], ⟨236, true, (18953/125000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [1, 65, 67, 3, 11, 19, 84], ⟨37, true, (143801/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [2, 66, 68, 4, 22, 1, 80], ⟨237, true, (36161/250000)⟩⟩, ⟨.polynomial 28, [87, 4, 78], ⟨12, true, (281379/1000000)⟩⟩]
def state9 : List Endpoint := [⟨12, true, (281379/1000000)⟩, ⟨237, true, (36161/250000)⟩, ⟨37, true, (143801/1000000)⟩, ⟨236, true, (18953/125000)⟩, ⟨468, false, (10551/20000)⟩, ⟨16, true, (95379/1000000)⟩, ⟨467, true, (21591/200000)⟩, ⟨356, true, (332689/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨12, true, (281379/1000000)⟩, ⟨237, true, (36161/250000)⟩, ⟨37, true, (143801/1000000)⟩, ⟨236, true, (18953/125000)⟩, ⟨16, true, (95379/1000000)⟩, ⟨356, true, (332689/1000000)⟩, ⟨346, true, (356377/1000000)⟩, ⟨123, true, (327333/1000000)⟩, ⟨45, true, (449201/1000000)⟩, ⟨25, true, (191661/500000)⟩, ⟨235, false, (750371/1000000)⟩, ⟨146, true, (242657/1000000)⟩, ⟨36, true, (12157/100000)⟩, ⟨346, false, (687333/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨456, false, (63/125)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 5, 7, 8, 9, 12, 15, 16, 20, 22, 50, 52, 53, 54, 55, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 90] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 17, [12, 43, 5], ⟨35, true, (547259/1000000)⟩⟩, ⟨.polynomial 29, [45, 5, 12], ⟨14, true, (107759/250000)⟩⟩, ⟨.polynomial 18, [3, 41, 37], ⟨234, true, (82661/250000)⟩⟩, ⟨.polynomial 30, [1, 46, 47, 20, 24], ⟨16, true, (957/10000)⟩⟩, ⟨.polynomial 1, [51, 41, 3, 1, 28], ⟨235, true, (229859/1000000)⟩⟩, ⟨.polynomial 19, [5, 38, 22, 12, 27], ⟨125, true, (162431/500000)⟩⟩, ⟨.polynomial 20, [50, 11, 49, 12, 24], ⟨36, true, (127149/1000000)⟩⟩, ⟨.polynomial 21, [14, 50, 45, 6, 10, 24, 33], ⟨136, true, (44797/250000)⟩⟩]
def state10 : List Endpoint := [⟨136, true, (44797/250000)⟩, ⟨36, true, (127149/1000000)⟩, ⟨125, true, (162431/500000)⟩, ⟨235, true, (229859/1000000)⟩, ⟨16, true, (957/10000)⟩, ⟨234, true, (82661/250000)⟩, ⟨14, true, (107759/250000)⟩, ⟨35, true, (547259/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 22, [44, 51, 0, 16, 14, 25, 31], ⟨146, true, (50337/200000)⟩⟩, ⟨.polynomial 5, [17, 47, 52, 49, 53, 3, 34], ⟨456, true, (133377/500000)⟩⟩, ⟨.polynomial 6, [9, 48, 43, 56, 27, 13, 32], ⟨256, true, (6339/31250)⟩⟩, ⟨.polynomial 7, [58, 42, 10, 50, 20, 46, 21], ⟨47, true, (126861/1000000)⟩⟩, ⟨.polynomial 31, [45, 51, 6, 47, 19, 43, 22], ⟨147, true, (27009/200000)⟩⟩, ⟨.polynomial 27, [29, 22, 36], ⟨235, false, (742173/1000000)⟩⟩, ⟨.polynomial 8, [60, 57, 3], ⟨25, true, (24303/62500)⟩⟩, ⟨.polynomial 32, [61, 11, 53], ⟨12, true, (2817/10000)⟩⟩]
def state11 : List Endpoint := [⟨12, true, (2817/10000)⟩, ⟨25, true, (24303/62500)⟩, ⟨235, false, (742173/1000000)⟩, ⟨147, true, (27009/200000)⟩, ⟨47, true, (126861/1000000)⟩, ⟨256, true, (6339/31250)⟩, ⟨456, true, (133377/500000)⟩, ⟨146, true, (50337/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 9, [18, 4, 51], ⟨34, true, (181831/500000)⟩⟩, ⟨.polynomial 24, [10, 60, 22], ⟨35, true, (276419/500000)⟩⟩, ⟨.polynomial 10, [62, 61, 8], ⟨45, true, (226377/500000)⟩⟩, ⟨.polynomial 25, [0, 38, 34], ⟨48, false, (672741/1000000)⟩⟩, ⟨.polynomial 11, [64, 16, 11], ⟨14, true, (88077/200000)⟩⟩, ⟨.polynomial 12, [18], ⟨123, true, (82661/250000)⟩⟩, ⟨.polynomial 13, [6], ⟨15, true, (2817/10000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [48, 61, 19, 69, 6, 20, 59], ⟨346, true, (1127/3125)⟩⟩]
def state12 : List Endpoint := [⟨346, true, (1127/3125)⟩, ⟨15, true, (2817/10000)⟩, ⟨123, true, (82661/250000)⟩, ⟨14, true, (88077/200000)⟩, ⟨48, false, (672741/1000000)⟩, ⟨45, true, (226377/500000)⟩, ⟨35, true, (276419/500000)⟩, ⟨34, true, (181831/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [49, 62, 20, 70, 6, 19, 57], ⟨356, true, (343701/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, true⟩, [50, 63, 21, 71, 13, 64, 12], ⟨467, true, (109287/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [47, 16, 69, 70, 5, 3], ⟨16, true, (24331/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,8, false⟩, [48, 17, 70, 71, 7, 42], ⟨468, false, (104991/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [48, 19, 1, 72, 75, 25, 6], ⟨236, true, (76533/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [1, 56, 58, 3, 12, 22, 74], ⟨37, true, (146999/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [2, 57, 59, 4, 27, 1, 71], ⟨237, true, (145741/1000000)⟩⟩, ⟨.polynomial 28, [77, 4, 69], ⟨12, true, (70831/250000)⟩⟩]
def state13 : List Endpoint := [⟨12, true, (70831/250000)⟩, ⟨237, true, (145741/1000000)⟩, ⟨37, true, (146999/1000000)⟩, ⟨236, true, (76533/500000)⟩, ⟨468, false, (104991/200000)⟩, ⟨16, true, (24331/250000)⟩, ⟨467, true, (109287/1000000)⟩, ⟨356, true, (343701/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨12, true, (70831/250000)⟩, ⟨237, true, (145741/1000000)⟩, ⟨37, true, (146999/1000000)⟩, ⟨236, true, (76533/500000)⟩, ⟨16, true, (24331/250000)⟩, ⟨356, true, (343701/1000000)⟩, ⟨346, true, (1127/3125)⟩, ⟨15, true, (2817/10000)⟩, ⟨123, true, (82661/250000)⟩, ⟨45, true, (226377/500000)⟩, ⟨25, true, (24303/62500)⟩, ⟨235, false, (742173/1000000)⟩, ⟨146, true, (50337/200000)⟩, ⟨136, true, (44797/250000)⟩, ⟨36, true, (127149/1000000)⟩, ⟨346, false, (687333/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨456, false, (63/125)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 5, 7, 8, 9, 10, 13, 17, 18, 23, 24, 25, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 17, [14, 43, 5], ⟨35, true, (11277/20000)⟩⟩, ⟨.polynomial 33, [15, 5, 14], ⟨13, true, (403661/1000000)⟩⟩, ⟨.polynomial 29, [46, 6, 14], ⟨14, true, (442009/1000000)⟩⟩, ⟨.polynomial 18, [4, 43, 39], ⟨234, true, (331741/1000000)⟩⟩, ⟨.polynomial 30, [1, 47, 48, 11, 26], ⟨16, true, (97543/1000000)⟩⟩, ⟨.polynomial 1, [52, 43, 4, 1, 30], ⟨235, true, (237151/1000000)⟩⟩, ⟨.polynomial 19, [6, 40, 13, 14, 29], ⟨125, true, (41113/125000)⟩⟩, ⟨.polynomial 20, [51, 12, 50, 13, 26], ⟨36, true, (129967/1000000)⟩⟩]
def state14 : List Endpoint := [⟨36, true, (129967/1000000)⟩, ⟨125, true, (41113/125000)⟩, ⟨235, true, (237151/1000000)⟩, ⟨16, true, (97543/1000000)⟩, ⟨234, true, (331741/1000000)⟩, ⟨14, true, (442009/1000000)⟩, ⟨13, true, (403661/1000000)⟩, ⟨35, true, (11277/20000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 34, [4, 15, 45, 18, 16, 17, 32], ⟨124, true, (47147/100000)⟩⟩, ⟨.polynomial 21, [17, 52, 48, 8, 12, 16, 36], ⟨136, true, (183053/1000000)⟩⟩, ⟨.polynomial 22, [47, 53, 0, 19, 16, 17, 34], ⟨146, true, (411/1600)⟩⟩, ⟨.polynomial 5, [20, 50, 54, 2, 55, 4, 37], ⟨456, true, (53779/200000)⟩⟩, ⟨.polynomial 6, [11, 51, 46, 58, 19, 15, 35], ⟨256, true, (103211/500000)⟩⟩, ⟨.polynomial 7, [60, 45, 12, 53, 23, 49, 24], ⟨47, true, (65517/500000)⟩⟩, ⟨.polynomial 35, [48, 0, 21, 50, 12, 46, 38], ⟨147, true, (2158/15625)⟩⟩, ⟨.polynomial 27, [33, 25, 39], ⟨235, false, (736647/1000000)⟩⟩]
def state15 : List Endpoint := [⟨235, false, (736647/1000000)⟩, ⟨147, true, (2158/15625)⟩, ⟨47, true, (65517/500000)⟩, ⟨256, true, (103211/500000)⟩, ⟨456, true, (53779/200000)⟩, ⟨146, true, (411/1600)⟩, ⟨136, true, (183053/1000000)⟩, ⟨124, true, (47147/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 8, [62, 59, 3], ⟨25, true, (196211/500000)⟩⟩, ⟨.polynomial 32, [63, 12, 56], ⟨12, true, (283543/1000000)⟩⟩, ⟨.polynomial 9, [20, 4, 54], ⟨34, true, (371033/1000000)⟩⟩, ⟨.polynomial 24, [11, 62, 24], ⟨35, true, (141667/250000)⟩⟩, ⟨.polynomial 10, [64, 63, 8], ⟨45, true, (90979/200000)⟩⟩, ⟨.polynomial 25, [0, 41, 38], ⟨48, false, (3353/5000)⟩⟩, ⟨.polynomial 11, [66, 17, 11], ⟨14, true, (223709/500000)⟩⟩, ⟨.polynomial 12, [19], ⟨123, true, (331741/1000000)⟩⟩]
def state16 : List Endpoint := [⟨123, true, (331741/1000000)⟩, ⟨14, true, (223709/500000)⟩, ⟨48, false, (3353/5000)⟩, ⟨45, true, (90979/200000)⟩, ⟨35, true, (141667/250000)⟩, ⟨34, true, (371033/1000000)⟩, ⟨12, true, (283543/1000000)⟩, ⟨25, true, (196211/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 13, [6], ⟨15, true, (283543/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [51, 64, 20, 71, 6, 21, 62], ⟨346, true, (11339/31250)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [52, 65, 21, 72, 6, 20, 60], ⟨356, true, (350831/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, true⟩, [53, 66, 22, 73, 13, 67, 12], ⟨467, true, (110841/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [50, 16, 71, 72, 5, 3], ⟨16, true, (2463/25000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,8, false⟩, [51, 17, 72, 73, 7, 46], ⟨468, false, (523391/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [51, 19, 1, 74, 77, 26, 6], ⟨236, true, (76861/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [1, 59, 61, 3, 12, 23, 76], ⟨37, true, (148971/1000000)⟩⟩]
def state17 : List Endpoint := [⟨37, true, (148971/1000000)⟩, ⟨236, true, (76861/500000)⟩, ⟨468, false, (523391/1000000)⟩, ⟨16, true, (2463/25000)⟩, ⟨467, true, (110841/1000000)⟩, ⟨356, true, (350831/1000000)⟩, ⟨346, true, (11339/31250)⟩, ⟨15, true, (283543/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [2, 60, 62, 4, 28, 1, 73], ⟨237, true, (14621/100000)⟩⟩, ⟨.polynomial 28, [79, 4, 72], ⟨12, true, (7113/25000)⟩⟩, ⟨.polynomial 17, [26, 77, 7], ⟨35, true, (286899/500000)⟩⟩, ⟨.polynomial 33, [27, 6, 25], ⟨13, true, (20577/50000)⟩⟩, ⟨.polynomial 29, [80, 7, 25], ⟨14, true, (89679/200000)⟩⟩, ⟨.polynomial 18, [4, 77, 73], ⟨234, true, (33221/100000)⟩⟩, ⟨.polynomial 30, [1, 81, 82, 13, 60], ⟨16, true, (24663/250000)⟩⟩, ⟨.polynomial 1, [86, 77, 4, 1, 64], ⟨235, true, (120707/500000)⟩⟩]
def state18 : List Endpoint := [⟨235, true, (120707/500000)⟩, ⟨16, true, (24663/250000)⟩, ⟨234, true, (33221/100000)⟩, ⟨14, true, (89679/200000)⟩, ⟨13, true, (20577/50000)⟩, ⟨35, true, (286899/500000)⟩, ⟨12, true, (7113/25000)⟩, ⟨237, true, (14621/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨235, true, (120707/500000)⟩, ⟨16, true, (24663/250000)⟩, ⟨234, true, (33221/100000)⟩, ⟨13, true, (20577/50000)⟩, ⟨35, true, (286899/500000)⟩, ⟨12, true, (7113/25000)⟩, ⟨37, true, (148971/1000000)⟩, ⟨236, true, (76861/500000)⟩, ⟨356, true, (350831/1000000)⟩, ⟨346, true, (11339/31250)⟩, ⟨15, true, (283543/1000000)⟩, ⟨123, true, (331741/1000000)⟩, ⟨45, true, (90979/200000)⟩, ⟨25, true, (196211/500000)⟩, ⟨235, false, (736647/1000000)⟩, ⟨346, false, (687333/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨456, false, (63/125)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 4, 5, 6, 8, 9, 13, 14, 15, 16, 19, 23, 24, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 19, [5, 34, 10, 11, 23], ⟨125, true, (331091/1000000)⟩⟩, ⟨.polynomial 20, [45, 9, 44, 10, 20], ⟨36, true, (13169/100000)⟩⟩, ⟨.polynomial 34, [4, 12, 39, 15, 13, 14, 26], ⟨124, true, (11887/25000)⟩⟩, ⟨.polynomial 21, [14, 46, 42, 7, 10, 13, 30], ⟨136, true, (9261/50000)⟩⟩, ⟨.polynomial 22, [41, 47, 0, 16, 13, 14, 28], ⟨146, true, (3249/12500)⟩⟩, ⟨.polynomial 5, [17, 44, 48, 2, 49, 4, 31], ⟨456, true, (67671/250000)⟩⟩, ⟨.polynomial 6, [10, 45, 40, 52, 16, 13, 29], ⟨256, true, (208533/1000000)⟩⟩, ⟨.polynomial 7, [54, 39, 11, 47, 20, 43, 21], ⟨47, true, (33431/250000)⟩⟩]
def state19 : List Endpoint := [⟨47, true, (33431/250000)⟩, ⟨256, true, (208533/1000000)⟩, ⟨456, true, (67671/250000)⟩, ⟨146, true, (3249/12500)⟩, ⟨136, true, (9261/50000)⟩, ⟨124, true, (11887/25000)⟩, ⟨36, true, (13169/100000)⟩, ⟨125, true, (331091/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 35, [42, 0, 18, 44, 11, 40, 32], ⟨147, true, (70243/500000)⟩⟩, ⟨.polynomial 27, [27, 22, 33], ⟨235, false, (733073/1000000)⟩⟩, ⟨.polynomial 8, [56, 53, 3], ⟨25, true, (394533/1000000)⟩⟩, ⟨.polynomial 32, [57, 12, 50], ⟨12, true, (71163/250000)⟩⟩, ⟨.polynomial 9, [18, 4, 48], ⟨34, true, (75139/200000)⟩⟩, ⟨.polynomial 24, [11, 56, 21], ⟨35, true, (575521/1000000)⟩⟩, ⟨.polynomial 10, [58, 57, 8], ⟨45, true, (114171/250000)⟩⟩, ⟨.polynomial 25, [0, 35, 32], ⟨48, false, (668811/1000000)⟩⟩]
def state20 : List Endpoint := [⟨48, false, (668811/1000000)⟩, ⟨45, true, (114171/250000)⟩, ⟨35, true, (575521/1000000)⟩, ⟨34, true, (75139/200000)⟩, ⟨12, true, (71163/250000)⟩, ⟨25, true, (394533/1000000)⟩, ⟨235, false, (733073/1000000)⟩, ⟨147, true, (70243/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 11, [60, 17, 11], ⟨14, true, (112893/250000)⟩⟩, ⟨.polynomial 12, [19], ⟨123, true, (33221/100000)⟩⟩, ⟨.polynomial 13, [6], ⟨15, true, (71163/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [45, 58, 20, 65, 6, 21, 56], ⟨346, true, (91029/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [46, 59, 21, 66, 6, 20, 54], ⟨356, true, (88791/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, true⟩, [47, 60, 22, 67, 13, 61, 12], ⟨467, true, (13991/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [44, 16, 65, 66, 5, 3], ⟨16, true, (9923/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,8, false⟩, [45, 17, 66, 67, 7, 40], ⟨468, false, (130521/250000)⟩⟩]
def state21 : List Endpoint := [⟨468, false, (130521/250000)⟩, ⟨16, true, (9923/100000)⟩, ⟨467, true, (13991/125000)⟩, ⟨356, true, (88791/250000)⟩, ⟨346, true, (91029/250000)⟩, ⟨15, true, (71163/250000)⟩, ⟨123, true, (33221/100000)⟩, ⟨14, true, (112893/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [45, 19, 1, 68, 71, 26, 6], ⟨236, true, (154067/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [1, 53, 55, 3, 12, 23, 70], ⟨37, true, (150249/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [2, 54, 56, 4, 28, 1, 67], ⟨237, true, (146489/1000000)⟩⟩, ⟨.polynomial 28, [73, 4, 66], ⟨12, true, (28523/100000)⟩⟩, ⟨.polynomial 17, [26, 71, 7], ⟨35, true, (289927/500000)⟩⟩, ⟨.polynomial 33, [27, 6, 25], ⟨13, true, (20807/50000)⟩⟩, ⟨.polynomial 29, [74, 7, 25], ⟨14, true, (9043/20000)⟩⟩, ⟨.polynomial 18, [4, 71, 67], ⟨234, true, (332489/1000000)⟩⟩]
def state22 : List Endpoint := [⟨234, true, (332489/1000000)⟩, ⟨14, true, (9043/20000)⟩, ⟨13, true, (20807/50000)⟩, ⟨35, true, (289927/500000)⟩, ⟨12, true, (28523/100000)⟩, ⟨237, true, (146489/1000000)⟩, ⟨37, true, (150249/1000000)⟩, ⟨236, true, (154067/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨234, true, (332489/1000000)⟩, ⟨14, true, (9043/20000)⟩, ⟨13, true, (20807/50000)⟩, ⟨35, true, (289927/500000)⟩, ⟨12, true, (28523/100000)⟩, ⟨37, true, (150249/1000000)⟩, ⟨236, true, (154067/1000000)⟩, ⟨356, true, (88791/250000)⟩, ⟨346, true, (91029/250000)⟩, ⟨15, true, (71163/250000)⟩, ⟨123, true, (33221/100000)⟩, ⟨45, true, (114171/250000)⟩, ⟨25, true, (394533/1000000)⟩, ⟨235, false, (733073/1000000)⟩, ⟨346, false, (687333/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨456, false, (63/125)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 6, 7, 11, 12, 13, 14, 17, 21, 22, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 30, [1, 42, 43, 9, 21], ⟨16, true, (24827/250000)⟩⟩, ⟨.polynomial 1, [47, 38, 4, 1, 25], ⟨235, true, (24401/100000)⟩⟩, ⟨.polynomial 19, [6, 35, 11, 12, 24], ⟨125, true, (332321/1000000)⟩⟩, ⟨.polynomial 20, [46, 10, 45, 11, 21], ⟨36, true, (33181/250000)⟩⟩, ⟨.polynomial 34, [4, 13, 40, 16, 14, 15, 27], ⟨124, true, (95593/200000)⟩⟩, ⟨.polynomial 21, [15, 47, 43, 8, 11, 14, 31], ⟨136, true, (186489/1000000)⟩⟩, ⟨.polynomial 22, [42, 48, 0, 17, 14, 15, 29], ⟨146, true, (26183/100000)⟩⟩, ⟨.polynomial 5, [18, 45, 49, 2, 50, 4, 32], ⟨456, true, (54373/200000)⟩⟩]
def state23 : List Endpoint := [⟨456, true, (54373/200000)⟩, ⟨146, true, (26183/100000)⟩, ⟨136, true, (186489/1000000)⟩, ⟨124, true, (95593/200000)⟩, ⟨36, true, (33181/250000)⟩, ⟨125, true, (332321/1000000)⟩, ⟨235, true, (24401/100000)⟩, ⟨16, true, (24827/250000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 6, [11, 46, 41, 53, 17, 14, 30], ⟨256, true, (209793/1000000)⟩⟩, ⟨.polynomial 7, [55, 40, 12, 48, 21, 44, 22], ⟨47, true, (33853/250000)⟩⟩, ⟨.polynomial 35, [43, 0, 19, 45, 12, 41, 33], ⟨147, true, (28387/200000)⟩⟩, ⟨.polynomial 27, [28, 23, 34], ⟨235, false, (365481/500000)⟩⟩, ⟨.polynomial 8, [57, 54, 3], ⟨25, true, (395793/1000000)⟩⟩, ⟨.polynomial 32, [58, 12, 51], ⟨12, true, (71327/250000)⟩⟩, ⟨.polynomial 9, [19, 4, 49], ⟨34, true, (378661/1000000)⟩⟩, ⟨.polynomial 24, [11, 57, 22], ⟨35, true, (72611/125000)⟩⟩]
def state24 : List Endpoint := [⟨35, true, (72611/125000)⟩, ⟨34, true, (378661/1000000)⟩, ⟨12, true, (71327/250000)⟩, ⟨25, true, (395793/1000000)⟩, ⟨235, false, (365481/500000)⟩, ⟨147, true, (28387/200000)⟩, ⟨47, true, (33853/250000)⟩, ⟨256, true, (209793/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 10, [59, 58, 8], ⟨45, true, (91573/200000)⟩⟩, ⟨.polynomial 25, [0, 36, 33], ⟨48, false, (66763/100000)⟩⟩, ⟨.polynomial 11, [61, 17, 11], ⟨14, true, (227069/500000)⟩⟩, ⟨.polynomial 12, [19], ⟨123, true, (332489/1000000)⟩⟩, ⟨.polynomial 13, [6], ⟨15, true, (71327/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [46, 59, 20, 66, 6, 21, 57], ⟨346, true, (22807/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [47, 60, 21, 67, 6, 20, 55], ⟨356, true, (178899/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, true⟩, [48, 61, 22, 68, 13, 62, 12], ⟨467, true, (112601/1000000)⟩⟩]
def state25 : List Endpoint := [⟨467, true, (112601/1000000)⟩, ⟨356, true, (178899/500000)⟩, ⟨346, true, (22807/62500)⟩, ⟨15, true, (71327/250000)⟩, ⟨123, true, (332489/1000000)⟩, ⟨14, true, (227069/500000)⟩, ⟨48, false, (66763/100000)⟩, ⟨45, true, (91573/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [45, 16, 66, 67, 5, 3], ⟨16, true, (6229/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,8, false⟩, [46, 17, 67, 68, 7, 41], ⟨468, false, (260611/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [46, 19, 1, 69, 72, 26, 6], ⟨236, true, (154277/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [1, 54, 56, 3, 12, 23, 71], ⟨37, true, (151057/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [2, 55, 57, 4, 28, 1, 68], ⟨237, true, (18333/125000)⟩⟩, ⟨.polynomial 28, [74, 4, 67], ⟨12, true, (8927/31250)⟩⟩, ⟨.polynomial 17, [26, 72, 7], ⟨35, true, (291761/500000)⟩⟩, ⟨.polynomial 33, [27, 6, 25], ⟨13, true, (418877/1000000)⟩⟩]
def state26 : List Endpoint := [⟨13, true, (418877/1000000)⟩, ⟨35, true, (291761/500000)⟩, ⟨12, true, (8927/31250)⟩, ⟨237, true, (18333/125000)⟩, ⟨37, true, (151057/1000000)⟩, ⟨236, true, (154277/1000000)⟩, ⟨468, false, (260611/500000)⟩, ⟨16, true, (6229/62500)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 29, [75, 7, 25], ⟨14, true, (227247/500000)⟩⟩, ⟨.polynomial 18, [4, 72, 68], ⟨234, true, (41583/125000)⟩⟩, ⟨.polynomial 30, [1, 76, 77, 13, 55], ⟨16, true, (1558/15625)⟩⟩, ⟨.polynomial 1, [81, 72, 4, 1, 59], ⟨235, true, (245589/1000000)⟩⟩, ⟨.polynomial 19, [6, 69, 15, 16, 58], ⟨125, true, (16653/50000)⟩⟩, ⟨.polynomial 20, [80, 14, 79, 15, 55], ⟨36, true, (133357/1000000)⟩⟩, ⟨.polynomial 34, [4, 17, 74, 25, 18, 21, 61], ⟨124, true, (479493/1000000)⟩⟩, ⟨.polynomial 21, [19, 81, 77, 8, 12, 18, 65], ⟨136, true, (93627/500000)⟩⟩]
def state27 : List Endpoint := [⟨136, true, (93627/500000)⟩, ⟨124, true, (479493/1000000)⟩, ⟨36, true, (133357/1000000)⟩, ⟨125, true, (16653/50000)⟩, ⟨235, true, (245589/1000000)⟩, ⟨16, true, (1558/15625)⟩, ⟨234, true, (41583/125000)⟩, ⟨14, true, (227247/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨136, true, (93627/500000)⟩, ⟨124, true, (479493/1000000)⟩, ⟨36, true, (133357/1000000)⟩, ⟨125, true, (16653/50000)⟩, ⟨235, true, (245589/1000000)⟩, ⟨16, true, (1558/15625)⟩, ⟨234, true, (41583/125000)⟩, ⟨13, true, (418877/1000000)⟩, ⟨35, true, (291761/500000)⟩, ⟨37, true, (151057/1000000)⟩, ⟨236, true, (154277/1000000)⟩, ⟨356, true, (178899/500000)⟩, ⟨346, true, (22807/62500)⟩, ⟨15, true, (71327/250000)⟩, ⟨45, true, (91573/200000)⟩, ⟨25, true, (395793/1000000)⟩, ⟨235, false, (365481/500000)⟩, ⟨346, false, (687333/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨456, false, (63/125)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 13, 17, 18, 19, 23, 27, 28, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 22, [39, 45, 0, 14, 12, 13, 26], ⟨146, true, (65753/250000)⟩⟩, ⟨.polynomial 5, [15, 42, 46, 2, 47, 4, 29], ⟨456, true, (54521/200000)⟩⟩, ⟨.polynomial 6, [10, 43, 38, 50, 15, 12, 27], ⟨256, true, (105277/500000)⟩⟩, ⟨.polynomial 7, [52, 37, 11, 45, 18, 41, 19], ⟨47, true, (13643/100000)⟩⟩, ⟨.polynomial 35, [40, 0, 17, 42, 11, 38, 30], ⟨147, true, (142803/1000000)⟩⟩, ⟨.polynomial 27, [25, 20, 31], ⟨235, false, (364851/500000)⟩⟩, ⟨.polynomial 8, [54, 51, 3], ⟨25, true, (198277/500000)⟩⟩, ⟨.polynomial 32, [55, 12, 48], ⟨12, true, (17857/62500)⟩⟩]
def state28 : List Endpoint := [⟨12, true, (17857/62500)⟩, ⟨25, true, (198277/500000)⟩, ⟨235, false, (364851/500000)⟩, ⟨147, true, (142803/1000000)⟩, ⟨47, true, (13643/100000)⟩, ⟨256, true, (105277/500000)⟩, ⟨456, true, (54521/200000)⟩, ⟨146, true, (65753/250000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 9, [17, 4, 46], ⟨34, true, (380487/1000000)⟩⟩, ⟨.polynomial 24, [11, 54, 20], ⟨35, true, (116831/200000)⟩⟩, ⟨.polynomial 10, [56, 55, 8], ⟨45, true, (91721/200000)⟩⟩, ⟨.polynomial 25, [0, 33, 30], ⟨48, false, (66689/100000)⟩⟩, ⟨.polynomial 11, [58, 17, 11], ⟨14, true, (113931/250000)⟩⟩, ⟨.polynomial 12, [19], ⟨123, true, (41583/125000)⟩⟩, ⟨.polynomial 13, [6], ⟨15, true, (17857/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [43, 56, 20, 63, 6, 21, 54], ⟨346, true, (365403/1000000)⟩⟩]
def state29 : List Endpoint := [⟨346, true, (365403/1000000)⟩, ⟨15, true, (17857/62500)⟩, ⟨123, true, (41583/125000)⟩, ⟨14, true, (113931/250000)⟩, ⟨48, false, (66689/100000)⟩, ⟨45, true, (91721/200000)⟩, ⟨35, true, (116831/200000)⟩, ⟨34, true, (380487/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [44, 57, 21, 64, 6, 20, 52], ⟨356, true, (1797/5000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, true⟩, [45, 58, 22, 65, 13, 59, 12], ⟨467, true, (22601/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [42, 16, 63, 64, 5, 3], ⟨16, true, (24983/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,8, false⟩, [43, 17, 64, 65, 7, 38], ⟨468, false, (520681/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [43, 19, 1, 66, 69, 26, 6], ⟨236, true, (154407/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [1, 51, 53, 3, 12, 23, 68], ⟨37, true, (37889/250000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [2, 52, 54, 4, 28, 1, 65], ⟨237, true, (73387/500000)⟩⟩, ⟨.polynomial 28, [71, 4, 64], ⟨12, true, (71483/250000)⟩⟩]
def state30 : List Endpoint := [⟨12, true, (71483/250000)⟩, ⟨237, true, (73387/500000)⟩, ⟨37, true, (37889/250000)⟩, ⟨236, true, (154407/1000000)⟩, ⟨468, false, (520681/1000000)⟩, ⟨16, true, (24983/250000)⟩, ⟨467, true, (22601/200000)⟩, ⟨356, true, (1797/5000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 17, [26, 69, 7], ⟨35, true, (585757/1000000)⟩⟩, ⟨.polynomial 33, [27, 6, 25], ⟨13, true, (420543/1000000)⟩⟩, ⟨.polynomial 29, [72, 7, 25], ⟨14, true, (56993/125000)⟩⟩, ⟨.polynomial 18, [4, 69, 65], ⟨234, true, (166387/500000)⟩⟩, ⟨.polynomial 30, [1, 73, 74, 13, 52], ⟨16, true, (49981/500000)⟩⟩, ⟨.polynomial 1, [78, 69, 4, 1, 56], ⟨235, true, (123277/500000)⟩⟩, ⟨.polynomial 19, [6, 66, 15, 16, 55], ⟨125, true, (333517/1000000)⟩⟩, ⟨.polynomial 20, [77, 14, 76, 15, 52], ⟨36, true, (133743/1000000)⟩⟩]
def state31 : List Endpoint := [⟨36, true, (133743/1000000)⟩, ⟨125, true, (333517/1000000)⟩, ⟨235, true, (123277/500000)⟩, ⟨16, true, (49981/500000)⟩, ⟨234, true, (166387/500000)⟩, ⟨14, true, (56993/125000)⟩, ⟨13, true, (420543/1000000)⟩, ⟨35, true, (585757/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨36, true, (133743/1000000)⟩, ⟨125, true, (333517/1000000)⟩, ⟨235, true, (123277/500000)⟩, ⟨16, true, (49981/500000)⟩, ⟨234, true, (166387/500000)⟩, ⟨13, true, (420543/1000000)⟩, ⟨35, true, (585757/1000000)⟩, ⟨37, true, (37889/250000)⟩, ⟨236, true, (154407/1000000)⟩, ⟨356, true, (1797/5000)⟩, ⟨346, true, (365403/1000000)⟩, ⟨15, true, (17857/62500)⟩, ⟨123, true, (41583/125000)⟩, ⟨45, true, (91721/200000)⟩, ⟨25, true, (198277/500000)⟩, ⟨235, false, (364851/500000)⟩, ⟨346, false, (687333/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨456, false, (63/125)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 6, 7, 10, 11, 15, 16, 17, 18, 21, 25, 26, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 80, 81] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 34, [4, 11, 37, 14, 12, 13, 25], ⟨124, true, (96087/200000)⟩⟩, ⟨.polynomial 21, [13, 43, 39, 7, 9, 12, 28], ⟨136, true, (187723/1000000)⟩⟩, ⟨.polynomial 22, [39, 44, 0, 15, 12, 13, 27], ⟨146, true, (4121/15625)⟩⟩, ⟨.polynomial 5, [16, 41, 45, 2, 46, 4, 29], ⟨456, true, (34133/125000)⟩⟩, ⟨.polynomial 6, [10, 42, 38, 48, 15, 12, 28], ⟨256, true, (10551/50000)⟩⟩, ⟨.polynomial 7, [50, 37, 11, 44, 19, 41, 20], ⟨47, true, (137047/1000000)⟩⟩, ⟨.polynomial 35, [40, 0, 17, 42, 11, 38, 31], ⟨147, true, (14333/100000)⟩⟩, ⟨.polynomial 27, [26, 21, 32], ⟨235, false, (728941/1000000)⟩⟩]
def state32 : List Endpoint := [⟨235, false, (728941/1000000)⟩, ⟨147, true, (14333/100000)⟩, ⟨47, true, (137047/1000000)⟩, ⟨256, true, (10551/50000)⟩, ⟨456, true, (34133/125000)⟩, ⟨146, true, (4121/15625)⟩, ⟨136, true, (187723/1000000)⟩, ⟨124, true, (96087/200000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 8, [52, 50, 3], ⟨25, true, (19851/50000)⟩⟩, ⟨.polynomial 32, [53, 12, 47], ⟨12, true, (142981/500000)⟩⟩, ⟨.polynomial 9, [17, 4, 46], ⟨34, true, (381603/1000000)⟩⟩, ⟨.polynomial 24, [11, 53, 20], ⟨35, true, (586143/1000000)⟩⟩, ⟨.polynomial 10, [55, 54, 8], ⟨45, true, (57383/125000)⟩⟩, ⟨.polynomial 25, [0, 34, 31], ⟨48, false, (666431/1000000)⟩⟩, ⟨.polynomial 11, [57, 17, 11], ⟨14, true, (228353/500000)⟩⟩, ⟨.polynomial 12, [19], ⟨123, true, (166387/500000)⟩⟩]
def state33 : List Endpoint := [⟨123, true, (166387/500000)⟩, ⟨14, true, (228353/500000)⟩, ⟨48, false, (666431/1000000)⟩, ⟨45, true, (57383/125000)⟩, ⟨35, true, (586143/1000000)⟩, ⟨34, true, (381603/1000000)⟩, ⟨12, true, (142981/500000)⟩, ⟨25, true, (19851/50000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 13, [6], ⟨15, true, (142981/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [43, 55, 20, 61, 6, 21, 54], ⟨346, true, (182853/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [44, 56, 21, 62, 6, 20, 52], ⟨356, true, (180189/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, true⟩, [45, 57, 22, 63, 13, 58, 12], ⟨467, true, (113251/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [43, 16, 62, 63, 5, 3], ⟨16, true, (50049/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,8, false⟩, [44, 17, 63, 64, 7, 39], ⟨468, false, (260173/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [44, 19, 1, 65, 67, 26, 6], ⟨236, true, (19311/125000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [1, 51, 53, 3, 27, 0, 63], ⟨237, true, (146843/1000000)⟩⟩]
def state34 : List Endpoint := [⟨237, true, (146843/1000000)⟩, ⟨236, true, (19311/125000)⟩, ⟨468, false, (260173/500000)⟩, ⟨16, true, (50049/500000)⟩, ⟨467, true, (113251/1000000)⟩, ⟨356, true, (180189/500000)⟩, ⟨346, true, (182853/500000)⟩, ⟨15, true, (142981/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 28, [68, 3, 62], ⟨12, true, (143049/500000)⟩⟩, ⟨.polynomial 17, [25, 67, 6], ⟨35, true, (587121/1000000)⟩⟩, ⟨.polynomial 33, [26, 5, 24], ⟨13, true, (105391/250000)⟩⟩, ⟨.polynomial 29, [70, 6, 24], ⟨14, true, (228421/500000)⟩⟩, ⟨.polynomial 18, [4, 67, 64], ⟨234, true, (332843/1000000)⟩⟩, ⟨.polynomial 30, [1, 71, 72, 12, 52], ⟨16, true, (100117/1000000)⟩⟩, ⟨.polynomial 19, [5, 64, 13, 14, 54], ⟨125, true, (1669/5000)⟩⟩, ⟨.polynomial 20, [74, 12, 73, 13, 51], ⟨36, true, (133979/1000000)⟩⟩]
def state35 : List Endpoint := [⟨36, true, (133979/1000000)⟩, ⟨125, true, (1669/5000)⟩, ⟨16, true, (100117/1000000)⟩, ⟨234, true, (332843/1000000)⟩, ⟨14, true, (228421/500000)⟩, ⟨13, true, (105391/250000)⟩, ⟨35, true, (587121/1000000)⟩, ⟨12, true, (143049/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨36, true, (133979/1000000)⟩, ⟨125, true, (1669/5000)⟩, ⟨16, true, (100117/1000000)⟩, ⟨234, true, (332843/1000000)⟩, ⟨13, true, (105391/250000)⟩, ⟨35, true, (587121/1000000)⟩, ⟨12, true, (143049/500000)⟩, ⟨237, true, (146843/1000000)⟩, ⟨236, true, (19311/125000)⟩, ⟨346, true, (182853/500000)⟩, ⟨15, true, (142981/500000)⟩, ⟨123, true, (166387/500000)⟩, ⟨45, true, (57383/125000)⟩, ⟨25, true, (19851/50000)⟩, ⟨235, false, (728941/1000000)⟩, ⟨346, false, (687333/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 5, 6, 7, 8, 9, 14, 15, 16, 19, 23, 24, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 34, [3, 10, 35, 13, 11, 12, 23], ⟨124, true, (60127/125000)⟩⟩, ⟨.polynomial 21, [12, 41, 37, 6, 9, 11, 26], ⟨136, true, (188011/1000000)⟩⟩, ⟨.polynomial 22, [37, 42, 0, 14, 11, 12, 25], ⟨146, true, (66049/250000)⟩⟩, ⟨.polynomial 5, [15, 39, 43, 2, 44, 4, 27], ⟨456, true, (68337/250000)⟩⟩, ⟨.polynomial 36, [47, 1, 15, 45, 10, 13, 26], ⟨246, true, (242649/1000000)⟩⟩, ⟨.polynomial 7, [48, 35, 10, 42, 18, 39, 19], ⟨47, true, (8589/62500)⟩⟩, ⟨.polynomial 35, [38, 0, 16, 40, 10, 36, 29], ⟨147, true, (143653/1000000)⟩⟩, ⟨.polynomial 37, [10, 33, 2, 38, 15, 35, 22], ⟨278, true, (9877/100000)⟩⟩]
def state36 : List Endpoint := [⟨278, true, (9877/100000)⟩, ⟨147, true, (143653/1000000)⟩, ⟨47, true, (8589/62500)⟩, ⟨246, true, (242649/1000000)⟩, ⟨456, true, (68337/250000)⟩, ⟨146, true, (66049/250000)⟩, ⟨136, true, (188011/1000000)⟩, ⟨124, true, (60127/125000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 23, [26, 14, 30], ⟨123, false, (155723/250000)⟩⟩, ⟨.polynomial 32, [51, 11, 45], ⟨12, true, (286117/1000000)⟩⟩, ⟨.polynomial 38, [10, 12, 8], ⟨13, true, (422107/1000000)⟩⟩, ⟨.polynomial 10, [52, 51, 7], ⟨45, true, (114837/250000)⟩⟩, ⟨.polynomial 25, [0, 31, 29], ⟨48, false, (666147/1000000)⟩⟩, ⟨.polynomial 11, [54, 15, 10], ⟨14, true, (457313/1000000)⟩⟩, ⟨.polynomial 39, [8, 53, 42], ⟨48, true, (10107/31250)⟩⟩, ⟨.polynomial 40, [52, 7, 43], ⟨248, true, (28477/100000)⟩⟩]
def state37 : List Endpoint := [⟨248, true, (28477/100000)⟩, ⟨48, true, (10107/31250)⟩, ⟨14, true, (457313/1000000)⟩, ⟨48, false, (666147/1000000)⟩, ⟨45, true, (114837/250000)⟩, ⟨13, true, (422107/1000000)⟩, ⟨12, true, (286117/1000000)⟩, ⟨123, false, (155723/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 12, [19], ⟨123, true, (332843/1000000)⟩⟩, ⟨.polynomial 12, [8], ⟨234, false, (155723/250000)⟩⟩, ⟨.polynomial 13, [8], ⟨15, true, (286117/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, true⟩, [43, 55, 21, 61, 13, 56, 12], ⟨467, true, (113401/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [41, 16, 60, 61, 6, 1], ⟨16, true, (100201/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,8, false⟩, [42, 17, 61, 62, 8, 38], ⟨468, false, (260069/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [42, 19, 1, 63, 65, 25, 5], ⟨236, true, (77269/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,1, true⟩, [5, 57, 60, 30, 13, 12, 9], ⟨17, true, (346779/1000000)⟩⟩]
def state38 : List Endpoint := [⟨17, true, (346779/1000000)⟩, ⟨236, true, (77269/500000)⟩, ⟨468, false, (260069/500000)⟩, ⟨16, true, (100201/1000000)⟩, ⟨467, true, (113401/1000000)⟩, ⟨15, true, (286117/1000000)⟩, ⟨234, false, (155723/250000)⟩, ⟨123, true, (332843/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨17, true, (346779/1000000)⟩, ⟨236, true, (77269/500000)⟩, ⟨468, false, (260069/500000)⟩, ⟨16, true, (100201/1000000)⟩, ⟨467, true, (113401/1000000)⟩, ⟨123, true, (332843/1000000)⟩, ⟨248, true, (28477/100000)⟩, ⟨48, true, (10107/31250)⟩, ⟨45, true, (114837/250000)⟩, ⟨13, true, (422107/1000000)⟩, ⟨12, true, (286117/1000000)⟩, ⟨147, true, (143653/1000000)⟩, ⟨136, true, (188011/1000000)⟩, ⟨234, true, (332843/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 7, 8, 9, 12, 13, 14, 17, 22, 27, 40, 50, 51, 52, 53, 57, 60, 61, 62, 67] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [2, 15, 17, 4, 13, 1, 22], ⟨237, true, (73443/500000)⟩⟩]
def state39 : List Endpoint := [⟨237, true, (73443/500000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-286117/1000000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-422107/1000000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-10107/31250),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-332843/1000000),[])]
def factor5 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-332843/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-28477/100000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-77269/500000),[])]
def factor11 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-100201/1000000),[])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-188011/1000000),[])]
def factor13 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-73443/500000),[])]
def factor14 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-346779/1000000),[])]
def factor16 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-143653/1000000),[])]
def factor17 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-113401/1000000),[])]
def factor19 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[2]),(-1,[4])]
def factor22 : Polynomial := [(1,[13]), ((-211/250),[])]
def factor23 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]), (-1,[1]), ((-21/250),[])]
def factor31 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation32
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation32
def factor32 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation33
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation33
def factor33 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor34 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor35 : Polynomial := [((135163/250000),[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state39, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨12, true, (286117/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((286117/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (422107/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((422107/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (10107/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((10107/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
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
  · have he := hb (⟨234, true, (332843/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((332843/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (332843/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((332843/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (28477/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((28477/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨236, true, (77269/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((77269/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (100201/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((100201/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (188011/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((188011/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (73443/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((73443/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (346779/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((346779/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (143653/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((143653/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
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
  · have he := hb (⟨467, true, (113401/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((113401/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.radial_depth.2
    have hu := hb (⟨459, false, (249/1000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (4,5,9)) ≤ (((249/1000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,9,1)) at hl
    rw [← signed_areaVars_index (5,9,1) true hs (by decide) (by decide +kernel)] at hl
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := p.projected_budgets.2.t2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_bounds.overlap_rational.2.2.1
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have hr := signed_clause hs CoordinateRelation33.terms (by simpa [CoordinateRelation33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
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
  · have he := hb (⟨45, true, (114837/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change (((114837/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,5)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((192063/1000000),(119531/500000)), ((419293/1000000),(450309/1000000)), ((379859/500000),(864189/1000000)), ((383079/500000),(864189/1000000)), ((41897/62500),(864189/1000000)), ((413721/500000),(874441/1000000)), ((133071/1000000),(210093/1000000)), ((318579/1000000),(5681/12500)), ((708649/1000000),(865059/1000000)), ((62927/200000),(267871/500000)), ((464833/500000),1), ((191719/1000000),(417207/1000000)), ((136219/1000000),(563349/1000000)), ((211/250),1)]

def box0 : Box := [((31/251),(379403/1000000)), ((15199/40000),(496751/1000000)), ((22423/40000),(220/251)), ((446929/1000000),(220/251)), ((23343/55000),(220/251)), ((620597/1000000),(220/251)), ((31/251),(110777/200000)), ((43301/200000),(161721/250000)), ((370523/1000000),(220/251)), ((147967/1000000),(184509/250000)), ((702049/1000000),1), ((23413/125000),(553071/1000000)), ((31/251),(31657/55000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(379403/1000000)⟩, ⟨0,1,true,(15199/40000)⟩, ⟨0,5,true,(620597/1000000)⟩, ⟨1,2,true,(22423/40000)⟩, ⟨2,3,true,(446929/1000000)⟩, ⟨2,11,false,(553071/1000000)⟩, ⟨3,11,true,(23413/125000)⟩, ⟨4,1,false,(496751/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsR.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(379403/1000000)), ((15199/40000),(496751/1000000)), ((379859/500000),(865059/1000000)), ((41897/62500),(220/251)), ((23343/55000),(220/251)), ((41897/62500),(220/251)), ((31/251),(110777/200000)), ((43301/200000),(161721/250000)), ((370523/1000000),(220/251)), ((147967/1000000),(184509/250000)), ((91717/100000),1), ((23413/125000),(417207/1000000)), ((31/251),(31657/55000)), ((95419/125000),1)]
def cutGroup1 : List Cut := [⟨4,2,true,(379859/500000)⟩, ⟨4,3,true,(41897/62500)⟩, ⟨5,5,true,(41897/62500)⟩, ⟨6,10,true,(837369/1000000)⟩, ⟨6,11,false,(417207/1000000)⟩, ⟨7,2,false,(865059/1000000)⟩, ⟨7,10,true,(91717/100000)⟩, ⟨8,13,true,(95419/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(379403/1000000)), ((15199/40000),(496751/1000000)), ((379859/500000),(865059/1000000)), ((41897/62500),(220/251)), ((23343/55000),(220/251)), ((41897/62500),(220/251)), ((133071/1000000),(336133/1000000)), ((318579/1000000),(262163/500000)), ((460537/1000000),(865059/1000000)), ((60561/200000),(184509/250000)), ((91717/100000),1), ((23413/125000),(417207/1000000)), ((31/251),(31657/55000)), ((411453/500000),1)]
def cutGroup2 : List Cut := [⟨9,13,true,(411453/500000)⟩, ⟨10,7,true,(318579/1000000)⟩, ⟨11,6,true,(133071/1000000)⟩, ⟨12,6,false,(336133/1000000)⟩, ⟨12,7,false,(262163/500000)⟩, ⟨13,9,true,(60561/200000)⟩, ⟨14,8,false,(865059/1000000)⟩, ⟨15,8,true,(460537/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(379403/1000000)), ((15199/40000),(496751/1000000)), ((379859/500000),(865059/1000000)), ((41897/62500),(220/251)), ((23343/55000),(220/251)), ((345433/500000),(220/251)), ((133071/1000000),(210093/1000000)), ((318579/1000000),(5681/12500)), ((708649/1000000),(865059/1000000)), ((62927/200000),(267871/500000)), ((91717/100000),1), ((23413/125000),(417207/1000000)), ((31/251),(31657/55000)), ((411453/500000),1)]
def cutGroup3 : List Cut := [⟨16,9,false,(366421/500000)⟩, ⟨17,9,true,(62927/200000)⟩, ⟨18,9,false,(69087/100000)⟩, ⟨19,8,true,(708649/1000000)⟩, ⟨19,9,false,(267871/500000)⟩, ⟨20,5,true,(345433/500000)⟩, ⟨20,6,false,(210093/1000000)⟩, ⟨20,7,false,(5681/12500)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((191719/1000000),(379403/1000000)), ((15199/40000),(496751/1000000)), ((379859/500000),(864189/1000000)), ((41897/62500),(874441/1000000)), ((23343/55000),(864189/1000000)), ((345433/500000),(874441/1000000)), ((133071/1000000),(210093/1000000)), ((318579/1000000),(5681/12500)), ((708649/1000000),(865059/1000000)), ((62927/200000),(267871/500000)), ((91717/100000),1), ((191719/1000000),(417207/1000000)), ((31/251),(31657/55000)), ((211/250),1)]
def cutGroup4 : List Cut := [⟨21,4,false,(865059/1000000)⟩, ⟨22,13,true,(211/250)⟩, ⟨23,0,true,(191719/1000000)⟩, ⟨24,11,true,(191719/1000000)⟩, ⟨25,2,false,(864189/1000000)⟩, ⟨26,4,false,(864189/1000000)⟩, ⟨27,3,false,(874441/1000000)⟩, ⟨28,5,false,(874441/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((191719/1000000),(379403/1000000)), ((15199/40000),(450309/1000000)), ((379859/500000),(864189/1000000)), ((383079/500000),(864189/1000000)), ((41897/62500),(864189/1000000)), ((345433/500000),(874441/1000000)), ((133071/1000000),(210093/1000000)), ((318579/1000000),(5681/12500)), ((708649/1000000),(865059/1000000)), ((62927/200000),(267871/500000)), ((464833/500000),1), ((191719/1000000),(417207/1000000)), ((136219/1000000),(563349/1000000)), ((211/250),1)]
def cutGroup5 : List Cut := [⟨28,12,false,(563349/1000000)⟩, ⟨29,12,true,(136219/1000000)⟩, ⟨30,4,true,(18559/40000)⟩, ⟨31,3,false,(864189/1000000)⟩, ⟨31,4,true,(41897/62500)⟩, ⟨32,1,false,(450309/1000000)⟩, ⟨32,3,true,(383079/500000)⟩, ⟨32,10,true,(464833/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨33,5,true,(383079/500000)⟩, ⟨34,0,true,(192063/1000000)⟩, ⟨0,0,false,(119531/500000)⟩, ⟨0,1,true,(419293/1000000)⟩, ⟨0,5,true,(413721/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state39, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state39, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor35.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor35 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP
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
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  exact coordinate_false p hbox hs hstate39


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  exact Stage0.excluded p hc hbox hAFP hAEP hBEQ hBFP hBHP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpmpp
