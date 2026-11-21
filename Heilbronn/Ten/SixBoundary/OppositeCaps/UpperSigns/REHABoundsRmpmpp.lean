module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the RE/HA route BoundsRmpmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmpmpp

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

open UpperSigns.RE_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (9,2,6) true, Bracket.fact (8,9,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,0) true, Bracket.fact (7,4,2) false, Bracket.fact (7,4,0) false, Bracket.fact (7,2,1) false, Bracket.fact (3,7,5) false, Bracket.fact (6,2,1) false, Bracket.fact (7,8,5) true, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (2,7,5) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (3,7,5) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,8) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨5, .hull 6, .central true, .hull 3, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩]) ht0 (by rfl)
  let tb14 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,4,2) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,2,1) false) :: tb8
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central true, .hull 3, .hull 4, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
  have hf14 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    apply Bracket.fact_intro (8,9,7) true
    exact p.entry_cap_outside (k := 3) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb15 := (Bracket.fact (8,9,7) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (9,2,6) true) := by
    apply Bracket.fact_intro (9,2,6) true
    exact p.exit_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb16 := (Bracket.fact (9,2,6) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  exact ht16

def seeds : List Endpoint := [⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (5983173/13805000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [[(-1,[45, 16]), (1,[14, 56]), (-1,[46, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (1,[126, 147]), (-1,[127, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 2 3 4 1 6
def clause : Clause := [[(1,[134, 26]), (-1,[146, 23]), (-1,[136, 24]), (-1,[346, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (-1,[16, 234]), (1,[36, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.supportPent (9,5,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C17

namespace C18
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C18

namespace C19
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C19

namespace C20
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [[(-1,[126, 47]), (-1,[167, 24]), (1,[267, 14]), (-1,[127, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 2 4 0 3 1 7
def clause : Clause := [[(-1,[13, 247]), (-1,[137, 24]), (-1,[17, 234]), (1,[37, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(-1,[34, 678]), (1,[347, 68]), (-1,[47, 368]), (-1,[37, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 3 1 0 4 7 8
def clause : Clause := [[(-1,[47, 138]), (-1,[478, 13]), (1,[78, 134]), (-1,[48, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,3,2,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C17.terms (by simpa [C17.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C18.terms (by simpa [C18.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C19.terms (by
      have h := p.upper_area.1
      norm_num [C19.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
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
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 32, 19], ⟨126, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [47, 41, 45, 44, 10], ⟨56, true, (9399/100000)⟩⟩, ⟨.polynomial 2, [53, 35, 51, 38, 15], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [0, 30, 38, 32, 4], ⟨234, true, (21567/200000)⟩⟩, ⟨.polynomial 4, [49, 36, 48, 37, 17], ⟨146, true, (131143/1000000)⟩⟩, ⟨.polynomial 5, [54, 34, 50, 2, 11], ⟨13, true, (107401/1000000)⟩⟩, ⟨.polynomial 6, [39, 21, 36, 1, 5], ⟨147, true, (22227/200000)⟩⟩, ⟨.polynomial 7, [2, 58, 32, 57, 35, 56, 11], ⟨26, true, (7037/62500)⟩⟩]
def state0 : List Endpoint := [⟨26, true, (7037/62500)⟩, ⟨147, true, (22227/200000)⟩, ⟨13, true, (107401/1000000)⟩, ⟨146, true, (131143/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨56, true, (9399/100000)⟩, ⟨126, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [33, 50, 23, 55, 32, 6, 16], ⟨367, true, (112363/1000000)⟩⟩, ⟨.polynomial 9, [43, 48, 32, 57, 42, 51, 14], ⟨47, true, (3387/31250)⟩⟩, ⟨.polynomial 10, [4, 42, 35, 60, 50, 6, 16], ⟨36, true, (13453/100000)⟩⟩, ⟨.polynomial 11, [57, 36, 33, 5, 55, 37, 15], ⟨56, true, (26893/250000)⟩⟩, ⟨.polynomial 12, [62, 29, 45, 54, 61, 33, 21], ⟨257, true, (131659/1000000)⟩⟩, ⟨.polynomial 13, [5, 57, 45], ⟨24, true, (9331/31250)⟩⟩, ⟨.polynomial 14, [4, 53, 7], ⟨14, true, (312519/1000000)⟩⟩, ⟨.polynomial 15, [39, 6, 30], ⟨136, true, (298363/1000000)⟩⟩]
def state1 : List Endpoint := [⟨136, true, (298363/1000000)⟩, ⟨14, true, (312519/1000000)⟩, ⟨24, true, (9331/31250)⟩, ⟨257, true, (131659/1000000)⟩, ⟨56, true, (26893/250000)⟩, ⟨36, true, (13453/100000)⟩, ⟨47, true, (3387/31250)⟩, ⟨367, true, (112363/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [57, 27], ⟨259, true, (122023/1000000)⟩⟩, ⟨.polynomial 17, [13], ⟨123, true, (21567/200000)⟩⟩, ⟨.polynomial 18, [61], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 19, [48], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, false⟩, [33, 52, 64, 12, 32, 29], ⟨16, false, (24337/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [34, 53, 65, 13, 70, 27], ⟨126, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [35, 54, 66, 14, 3, 4, 26], ⟨136, false, (147021/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [36, 55, 67, 15, 8, 56], ⟨146, true, (135661/1000000)⟩⟩]
def state2 : List Endpoint := [⟨146, true, (135661/1000000)⟩, ⟨136, false, (147021/250000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (21567/200000)⟩, ⟨259, true, (122023/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [37, 56, 68, 16, 65, 7, 44], ⟨569, true, (121981/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [35, 53, 69, 14, 68, 51, 48], ⟨156, true, (174077/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [5, 41, 64, 65, 72, 49, 48], ⟨457, true, (54003/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [6, 42, 65, 66, 68, 43, 2], ⟨579, true, (6293/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [32, 4, 12, 56, 79, 14, 77], ⟨26, true, (20373/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [6, 44, 20, 53, 58, 5], ⟨147, true, (131203/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [7, 45, 21, 54, 56, 4], ⟨157, true, (47323/500000)⟩⟩, ⟨.polynomial 20, [2, 75, 63], ⟨24, true, (43623/125000)⟩⟩]
def state3 : List Endpoint := [⟨24, true, (43623/125000)⟩, ⟨157, true, (47323/500000)⟩, ⟨147, true, (131203/1000000)⟩, ⟨26, true, (20373/125000)⟩, ⟨579, true, (6293/50000)⟩, ⟨457, true, (54003/500000)⟩, ⟨156, true, (174077/1000000)⟩, ⟨569, true, (121981/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 21, [22, 71, 2], ⟨14, true, (332587/1000000)⟩⟩, ⟨.polynomial 22, [75, 72, 2], ⟨15, true, (140323/500000)⟩⟩, ⟨.polynomial 23, [76, 71, 6], ⟨59, true, (15593/50000)⟩⟩, ⟨.polynomial 24, [22, 65, 4], ⟨125, true, (63861/200000)⟩⟩, ⟨.polynomial 25, [87, 65, 17, 32, 46], ⟨123, true, (56371/500000)⟩⟩, ⟨.polynomial 3, [0, 64, 72, 66, 38], ⟨234, true, (54367/500000)⟩⟩, ⟨.polynomial 4, [5, 70, 82, 71, 51], ⟨146, true, (69183/500000)⟩⟩, ⟨.polynomial 26, [73, 55, 3, 59, 19], ⟨259, true, (72937/500000)⟩⟩]
def state4 : List Endpoint := [⟨259, true, (72937/500000)⟩, ⟨146, true, (69183/500000)⟩, ⟨234, true, (54367/500000)⟩, ⟨123, true, (56371/500000)⟩, ⟨125, true, (63861/200000)⟩, ⟨59, true, (15593/50000)⟩, ⟨15, true, (140323/500000)⟩, ⟨14, true, (332587/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨259, true, (72937/500000)⟩, ⟨146, true, (69183/500000)⟩, ⟨234, true, (54367/500000)⟩, ⟨123, true, (56371/500000)⟩, ⟨59, true, (15593/50000)⟩, ⟨15, true, (140323/500000)⟩, ⟨24, true, (43623/125000)⟩, ⟨157, true, (47323/500000)⟩, ⟨26, true, (20373/125000)⟩, ⟨457, true, (54003/500000)⟩, ⟨136, false, (147021/250000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨136, true, (298363/1000000)⟩, ⟨56, true, (26893/250000)⟩, ⟨47, true, (3387/31250)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (5983173/13805000)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 5, 6, 8, 9, 11, 13, 17, 18, 19, 20, 21, 24, 28, 30, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 53, 54, 55, 56, 58, 60, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 82, 84, 86, 87, 89, 91] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 27, [40, 30, 36, 1, 10], ⟨147, true, (13163/100000)⟩⟩, ⟨.polynomial 28, [43, 18, 31, 7, 42, 53, 27], ⟨267, true, (94747/1000000)⟩⟩, ⟨.polynomial 8, [17, 53, 32, 56, 38, 18, 27], ⟨367, true, (58503/500000)⟩⟩, ⟨.polynomial 10, [17, 46, 18, 9, 53, 5, 26], ⟨36, true, (18301/100000)⟩⟩, ⟨.polynomial 11, [57, 19, 38, 18, 56, 41, 26], ⟨56, true, (8083/62500)⟩⟩, ⟨.polynomial 29, [58, 41, 14, 19, 56, 45, 25], ⟨47, true, (15633/125000)⟩⟩, ⟨.polynomial 12, [12, 13, 50, 57, 61, 15, 32], ⟨257, true, (142919/1000000)⟩⟩, ⟨.polynomial 14, [1, 56, 6], ⟨14, true, (174847/500000)⟩⟩]
def state5 : List Endpoint := [⟨14, true, (174847/500000)⟩, ⟨257, true, (142919/1000000)⟩, ⟨47, true, (15633/125000)⟩, ⟨56, true, (8083/62500)⟩, ⟨36, true, (18301/100000)⟩, ⟨367, true, (58503/500000)⟩, ⟨267, true, (94747/1000000)⟩, ⟨147, true, (13163/100000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 30, [49, 6, 38], ⟨126, true, (280747/1000000)⟩⟩, ⟨.polynomial 15, [45, 6, 39], ⟨136, true, (151503/500000)⟩⟩, ⟨.polynomial 18, [15], ⟨13, true, (140323/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [39, 54, 63, 19, 0, 14, 33], ⟨136, false, (367/625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [40, 55, 64, 20, 4, 56], ⟨146, true, (140671/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [41, 56, 65, 21, 17, 13, 46], ⟨569, true, (1037/8000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [41, 53, 66, 10, 19, 51, 49], ⟨156, true, (174259/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [27, 45, 63, 64, 19, 46, 1], ⟨579, true, (132051/1000000)⟩⟩]
def state6 : List Endpoint := [⟨579, true, (132051/1000000)⟩, ⟨156, true, (174259/1000000)⟩, ⟨569, true, (1037/8000)⟩, ⟨146, true, (140671/1000000)⟩, ⟨136, false, (367/625)⟩, ⟨13, true, (140323/500000)⟩, ⟨136, true, (151503/500000)⟩, ⟨126, true, (280747/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [38, 3, 6, 55, 72, 22, 71], ⟨26, true, (90747/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [5, 47, 14, 53, 57, 4], ⟨147, true, (66097/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [6, 48, 15, 54, 55, 3], ⟨157, true, (94817/1000000)⟩⟩, ⟨.polynomial 20, [2, 71, 62], ⟨24, true, (183747/500000)⟩⟩, ⟨.polynomial 21, [14, 69, 2], ⟨14, true, (175129/500000)⟩⟩, ⟨.polynomial 22, [72, 70, 2], ⟨15, true, (280817/1000000)⟩⟩, ⟨.polynomial 23, [73, 69, 6], ⟨59, true, (318051/1000000)⟩⟩, ⟨.polynomial 24, [16, 64, 4], ⟨125, true, (20671/62500)⟩⟩]
def state7 : List Endpoint := [⟨125, true, (20671/62500)⟩, ⟨59, true, (318051/1000000)⟩, ⟨15, true, (280817/1000000)⟩, ⟨14, true, (175129/500000)⟩, ⟨24, true, (183747/500000)⟩, ⟨157, true, (94817/1000000)⟩, ⟨147, true, (66097/500000)⟩, ⟨26, true, (90747/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 25, [80, 64, 13, 26, 51], ⟨123, true, (56627/500000)⟩⟩, ⟨.polynomial 3, [0, 63, 71, 65, 44], ⟨234, true, (108803/1000000)⟩⟩, ⟨.polynomial 4, [5, 69, 78, 70, 54], ⟨146, true, (140747/1000000)⟩⟩, ⟨.polynomial 26, [72, 58, 3, 60, 40], ⟨259, true, (149349/1000000)⟩⟩, ⟨.polynomial 27, [68, 58, 64, 1, 16], ⟨147, true, (66103/500000)⟩⟩, ⟨.polynomial 28, [20, 23, 59, 9, 70, 81, 55], ⟨267, true, (6469/62500)⟩⟩, ⟨.polynomial 8, [20, 81, 60, 84, 66, 25, 55], ⟨367, true, (60363/500000)⟩⟩, ⟨.polynomial 10, [20, 74, 21, 11, 81, 5, 54], ⟨36, true, (95727/500000)⟩⟩]
def state8 : List Endpoint := [⟨36, true, (95727/500000)⟩, ⟨367, true, (60363/500000)⟩, ⟨267, true, (6469/62500)⟩, ⟨147, true, (66103/500000)⟩, ⟨259, true, (149349/1000000)⟩, ⟨146, true, (140747/1000000)⟩, ⟨234, true, (108803/1000000)⟩, ⟨123, true, (56627/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨36, true, (95727/500000)⟩, ⟨367, true, (60363/500000)⟩, ⟨267, true, (6469/62500)⟩, ⟨147, true, (66103/500000)⟩, ⟨259, true, (149349/1000000)⟩, ⟨234, true, (108803/1000000)⟩, ⟨123, true, (56627/500000)⟩, ⟨59, true, (318051/1000000)⟩, ⟨15, true, (280817/1000000)⟩, ⟨24, true, (183747/500000)⟩, ⟨157, true, (94817/1000000)⟩, ⟨26, true, (90747/500000)⟩, ⟨13, true, (140323/500000)⟩, ⟨136, true, (151503/500000)⟩, ⟨457, true, (54003/500000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨145, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (5983173/13805000)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨127, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 21, 22, 41, 43, 44, 45, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 11, [52, 13, 34, 12, 51, 37, 22], ⟨56, true, (65177/500000)⟩⟩, ⟨.polynomial 29, [53, 37, 15, 13, 51, 41, 21], ⟨47, true, (125267/1000000)⟩⟩, ⟨.polynomial 12, [11, 12, 45, 52, 56, 16, 28], ⟨257, true, (145329/1000000)⟩⟩, ⟨.polynomial 14, [1, 51, 6], ⟨14, true, (350473/1000000)⟩⟩, ⟨.polynomial 30, [45, 6, 34], ⟨126, true, (9047/31250)⟩⟩, ⟨.polynomial 15, [41, 6, 35], ⟨136, true, (153363/500000)⟩⟩, ⟨.polynomial 18, [14], ⟨13, true, (280817/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [35, 49, 58, 18, 0, 13, 29], ⟨136, false, (146777/250000)⟩⟩]
def state9 : List Endpoint := [⟨136, false, (146777/250000)⟩, ⟨13, true, (280817/1000000)⟩, ⟨136, true, (153363/500000)⟩, ⟨126, true, (9047/31250)⟩, ⟨14, true, (350473/1000000)⟩, ⟨257, true, (145329/1000000)⟩, ⟨47, true, (125267/1000000)⟩, ⟨56, true, (65177/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [36, 50, 59, 19, 4, 51], ⟨146, true, (17597/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [37, 51, 60, 20, 16, 13, 42], ⟨569, true, (130927/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [37, 49, 61, 10, 18, 47, 45], ⟨156, true, (87139/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [36, 21, 59, 61, 62, 45, 2], ⟨467, true, (24933/250000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [28, 42, 59, 60, 19, 43, 2], ⟨579, true, (133197/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [28, 43, 15, 54, 57, 48, 47], ⟨457, true, (13507/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [36, 5, 8, 53, 69, 23, 68], ⟨26, true, (94529/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [7, 45, 16, 51, 55, 6], ⟨147, true, (132231/1000000)⟩⟩]
def state10 : List Endpoint := [⟨147, true, (132231/1000000)⟩, ⟨26, true, (94529/500000)⟩, ⟨457, true, (13507/125000)⟩, ⟨579, true, (133197/1000000)⟩, ⟨467, true, (24933/250000)⟩, ⟨156, true, (87139/500000)⟩, ⟨569, true, (130927/1000000)⟩, ⟨146, true, (17597/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [8, 46, 17, 52, 53, 5], ⟨157, true, (18967/200000)⟩⟩, ⟨.polynomial 20, [2, 68, 59], ⟨24, true, (187529/500000)⟩⟩, ⟨.polynomial 21, [16, 66, 2], ⟨14, true, (175249/500000)⟩⟩, ⟨.polynomial 22, [69, 67, 2], ⟨15, true, (56167/200000)⟩⟩, ⟨.polynomial 23, [70, 66, 7], ⟨59, true, (319197/1000000)⟩⟩, ⟨.polynomial 24, [18, 62, 4], ⟨125, true, (83291/250000)⟩⟩, ⟨.polynomial 25, [77, 62, 15, 27, 49], ⟨123, true, (113299/1000000)⟩⟩, ⟨.polynomial 3, [0, 61, 68, 63, 42], ⟨234, true, (108809/1000000)⟩⟩]
def state11 : List Endpoint := [⟨234, true, (108809/1000000)⟩, ⟨123, true, (113299/1000000)⟩, ⟨125, true, (83291/250000)⟩, ⟨59, true, (319197/1000000)⟩, ⟨15, true, (56167/200000)⟩, ⟨14, true, (175249/500000)⟩, ⟨24, true, (187529/500000)⟩, ⟨157, true, (18967/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 3, [1, 62, 69, 64, 48], ⟨138, true, (113757/1000000)⟩⟩, ⟨.polynomial 4, [6, 67, 76, 68, 53], ⟨146, true, (7039/50000)⟩⟩, ⟨.polynomial 26, [70, 57, 4, 59, 43], ⟨259, true, (75043/500000)⟩⟩, ⟨.polynomial 27, [67, 57, 63, 1, 19], ⟨147, true, (16529/125000)⟩⟩, ⟨.polynomial 28, [23, 26, 58, 10, 69, 79, 54], ⟨267, true, (10597/100000)⟩⟩, ⟨.polynomial 8, [23, 79, 59, 82, 65, 28, 54], ⟨367, true, (60697/500000)⟩⟩, ⟨.polynomial 10, [23, 72, 24, 12, 79, 6, 53], ⟨36, true, (195681/1000000)⟩⟩, ⟨.polynomial 11, [83, 25, 65, 24, 82, 68, 53], ⟨56, true, (65527/500000)⟩⟩]
def state12 : List Endpoint := [⟨56, true, (65527/500000)⟩, ⟨36, true, (195681/1000000)⟩, ⟨367, true, (60697/500000)⟩, ⟨267, true, (10597/100000)⟩, ⟨147, true, (16529/125000)⟩, ⟨259, true, (75043/500000)⟩, ⟨146, true, (7039/50000)⟩, ⟨138, true, (113757/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 29, [84, 68, 18, 25, 82, 72, 52], ⟨47, true, (15663/125000)⟩⟩, ⟨.polynomial 12, [15, 16, 76, 83, 87, 19, 59], ⟨257, true, (18287/125000)⟩⟩, ⟨.polynomial 14, [1, 82, 6], ⟨14, true, (43817/125000)⟩⟩, ⟨.polynomial 30, [76, 6, 65], ⟨126, true, (29197/100000)⟩⟩, ⟨.polynomial 31, [75, 6, 24], ⟨347, true, (157063/500000)⟩⟩, ⟨.polynomial 15, [73, 7, 67], ⟨136, true, (153697/500000)⟩⟩, ⟨.polynomial 18, [18], ⟨13, true, (56167/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [67, 81, 90, 24, 0, 16, 61], ⟨136, false, (5871/10000)⟩⟩]
def state13 : List Endpoint := [⟨136, false, (5871/10000)⟩, ⟨13, true, (56167/200000)⟩, ⟨136, true, (153697/500000)⟩, ⟨347, true, (157063/500000)⟩, ⟨126, true, (29197/100000)⟩, ⟨14, true, (43817/125000)⟩, ⟨257, true, (18287/125000)⟩, ⟨47, true, (15663/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨136, false, (5871/10000)⟩, ⟨13, true, (56167/200000)⟩, ⟨136, true, (153697/500000)⟩, ⟨347, true, (157063/500000)⟩, ⟨126, true, (29197/100000)⟩, ⟨14, true, (43817/125000)⟩, ⟨257, true, (18287/125000)⟩, ⟨47, true, (15663/125000)⟩, ⟨56, true, (65527/500000)⟩, ⟨36, true, (195681/1000000)⟩, ⟨367, true, (60697/500000)⟩, ⟨267, true, (10597/100000)⟩, ⟨147, true, (16529/125000)⟩, ⟨259, true, (75043/500000)⟩, ⟨138, true, (113757/1000000)⟩, ⟨234, true, (108809/1000000)⟩, ⟨123, true, (113299/1000000)⟩, ⟨59, true, (319197/1000000)⟩, ⟨15, true, (56167/200000)⟩, ⟨24, true, (187529/500000)⟩, ⟨157, true, (18967/200000)⟩, ⟨26, true, (94529/500000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨145, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (5983173/13805000)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨127, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 22, 23, 25, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [35, 49, 58, 21, 5, 50], ⟨146, true, (28157/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [36, 50, 59, 22, 18, 14, 41], ⟨569, true, (131181/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [36, 48, 60, 11, 20, 46, 44], ⟨156, true, (4357/25000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [36, 15, 58, 10, 65, 18, 19], ⟨237, true, (9833/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [36, 24, 59, 61, 62, 45, 3], ⟨467, true, (99733/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [28, 42, 59, 60, 22, 43, 3], ⟨579, true, (133411/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [36, 5, 10, 55, 58, 51, 20], ⟨368, true, (47601/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [29, 44, 18, 55, 58, 49, 48], ⟨457, true, (6761/62500)⟩⟩]
def state14 : List Endpoint := [⟨457, true, (6761/62500)⟩, ⟨368, true, (47601/500000)⟩, ⟨579, true, (133411/1000000)⟩, ⟨467, true, (99733/1000000)⟩, ⟨237, true, (9833/100000)⟩, ⟨156, true, (4357/25000)⟩, ⟨569, true, (131181/1000000)⟩, ⟨146, true, (28157/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [37, 7, 10, 54, 70, 27, 69], ⟨26, true, (2399/12500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, false⟩, [38, 21, 52, 12, 37, 34], ⟨478, false, (624879/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [10, 47, 20, 53, 57, 9], ⟨147, true, (66117/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [11, 48, 21, 54, 55, 8], ⟨157, true, (94837/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [2, 48, 51, 7, 27, 8, 64], ⟨236, true, (48073/500000)⟩⟩, ⟨.polynomial 20, [4, 71, 62], ⟨24, true, (1181/3125)⟩⟩, ⟨.polynomial 22, [71, 69, 2], ⟨15, true, (280837/1000000)⟩⟩, ⟨.polynomial 23, [72, 68, 9], ⟨59, true, (319411/1000000)⟩⟩]
def state15 : List Endpoint := [⟨59, true, (319411/1000000)⟩, ⟨15, true, (280837/1000000)⟩, ⟨24, true, (1181/3125)⟩, ⟨236, true, (48073/500000)⟩, ⟨157, true, (94837/1000000)⟩, ⟨147, true, (66117/500000)⟩, ⟨478, false, (624879/1000000)⟩, ⟨26, true, (2399/12500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 24, [22, 64, 4], ⟨125, true, (334133/1000000)⟩⟩, ⟨.polynomial 25, [79, 64, 18, 32, 51], ⟨123, true, (113303/1000000)⟩⟩, ⟨.polynomial 3, [0, 63, 70, 65, 44], ⟨234, true, (10881/100000)⟩⟩, ⟨.polynomial 3, [1, 64, 71, 66, 50], ⟨138, true, (56879/500000)⟩⟩, ⟨.polynomial 26, [71, 58, 3, 60, 44], ⟨259, true, (150381/1000000)⟩⟩, ⟨.polynomial 28, [25, 28, 58, 7, 69, 79, 54], ⟨267, true, (26687/250000)⟩⟩, ⟨.polynomial 8, [24, 79, 59, 82, 65, 30, 54], ⟨367, true, (121587/1000000)⟩⟩, ⟨.polynomial 11, [82, 25, 64, 24, 81, 67, 52], ⟨56, true, (131179/1000000)⟩⟩]
def state16 : List Endpoint := [⟨56, true, (131179/1000000)⟩, ⟨367, true, (121587/1000000)⟩, ⟨267, true, (26687/250000)⟩, ⟨259, true, (150381/1000000)⟩, ⟨138, true, (56879/500000)⟩, ⟨234, true, (10881/100000)⟩, ⟨123, true, (113303/1000000)⟩, ⟨125, true, (334133/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨56, true, (131179/1000000)⟩, ⟨367, true, (121587/1000000)⟩, ⟨267, true, (26687/250000)⟩, ⟨259, true, (150381/1000000)⟩, ⟨138, true, (56879/500000)⟩, ⟨234, true, (10881/100000)⟩, ⟨123, true, (113303/1000000)⟩, ⟨59, true, (319411/1000000)⟩, ⟨15, true, (280837/1000000)⟩, ⟨24, true, (1181/3125)⟩, ⟨236, true, (48073/500000)⟩, ⟨157, true, (94837/1000000)⟩, ⟨147, true, (66117/500000)⟩, ⟨26, true, (2399/12500)⟩, ⟨457, true, (6761/62500)⟩, ⟨368, true, (47601/500000)⟩, ⟨13, true, (56167/200000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨127, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 25, 46, 47, 48, 51, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 29, [49, 34, 14, 16, 47, 38, 20], ⟨47, true, (3917/31250)⟩⟩, ⟨.polynomial 12, [10, 12, 42, 48, 52, 15, 25], ⟨257, true, (146673/1000000)⟩⟩, ⟨.polynomial 14, [1, 47, 14], ⟨14, true, (175289/500000)⟩⟩, ⟨.polynomial 32, [1, 42, 14], ⟨125, true, (33451/100000)⟩⟩, ⟨.polynomial 30, [43, 6, 32], ⟨126, true, (73187/250000)⟩⟩, ⟨.polynomial 15, [39, 6, 33], ⟨136, true, (307587/1000000)⟩⟩, ⟨.polynomial 18, [14], ⟨13, true, (280837/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [33, 47, 55, 20, 0, 13, 28], ⟨136, false, (587099/1000000)⟩⟩]
def state17 : List Endpoint := [⟨136, false, (587099/1000000)⟩, ⟨13, true, (280837/1000000)⟩, ⟨136, true, (307587/1000000)⟩, ⟨126, true, (73187/250000)⟩, ⟨125, true, (33451/100000)⟩, ⟨14, true, (175289/500000)⟩, ⟨257, true, (146673/1000000)⟩, ⟨47, true, (3917/31250)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [34, 48, 56, 21, 5, 49], ⟨146, true, (14079/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [35, 49, 57, 22, 16, 12, 40], ⟨569, true, (21/160)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [33, 21, 55, 57, 58, 42, 1], ⟨467, true, (49867/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [29, 39, 55, 56, 18, 40, 1], ⟨579, true, (66727/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [29, 40, 14, 51, 54, 45, 44], ⟨457, true, (54107/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [34, 4, 7, 50, 65, 22, 64], ⟨26, true, (96493/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [6, 42, 15, 48, 52, 5], ⟨147, true, (26447/200000)⟩⟩, ⟨.polynomial 20, [1, 63, 55], ⟨24, true, (189493/500000)⟩⟩]
def state18 : List Endpoint := [⟨24, true, (189493/500000)⟩, ⟨147, true, (26447/200000)⟩, ⟨26, true, (96493/500000)⟩, ⟨457, true, (54107/500000)⟩, ⟨579, true, (66727/500000)⟩, ⟨467, true, (49867/500000)⟩, ⟨569, true, (21/160)⟩, ⟨146, true, (14079/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 23, [63, 59, 4], ⟨59, true, (159727/500000)⟩⟩, ⟨.polynomial 33, [6, 47, 44], ⟨478, true, (142867/500000)⟩⟩, ⟨.polynomial 25, [70, 56, 11, 23, 43], ⟨123, true, (14163/125000)⟩⟩, ⟨.polynomial 26, [61, 48, 15, 50, 38], ⟨259, true, (4703/31250)⟩⟩, ⟨.polynomial 28, [15, 19, 48, 4, 59, 68, 44], ⟨267, true, (4281/40000)⟩⟩, ⟨.polynomial 8, [15, 68, 49, 71, 55, 21, 44], ⟨367, true, (3801/31250)⟩⟩, ⟨.polynomial 11, [71, 16, 54, 15, 70, 57, 43], ⟨56, true, (65607/500000)⟩⟩, ⟨.polynomial 29, [72, 57, 10, 16, 70, 61, 43], ⟨47, true, (125357/1000000)⟩⟩]
def state19 : List Endpoint := [⟨47, true, (125357/1000000)⟩, ⟨56, true, (65607/500000)⟩, ⟨367, true, (3801/31250)⟩, ⟨267, true, (4281/40000)⟩, ⟨259, true, (4703/31250)⟩, ⟨123, true, (14163/125000)⟩, ⟨478, true, (142867/500000)⟩, ⟨59, true, (159727/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 12, [8, 35, 65, 71, 75, 11, 48], ⟨257, true, (36703/250000)⟩⟩, ⟨.polynomial 14, [1, 70, 10], ⟨14, true, (5478/15625)⟩⟩, ⟨.polynomial 32, [1, 65, 37], ⟨125, true, (334649/1000000)⟩⟩, ⟨.polynomial 30, [66, 6, 55], ⟨126, true, (11721/40000)⟩⟩, ⟨.polynomial 15, [62, 6, 56], ⟨136, true, (19227/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [55, 69, 77, 15, 3, 70], ⟨146, true, (17599/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [56, 70, 78, 16, 13, 10, 61], ⟨569, true, (131271/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [49, 59, 75, 76, 14, 60, 0], ⟨579, true, (16683/125000)⟩⟩]
def state20 : List Endpoint := [⟨579, true, (16683/125000)⟩, ⟨569, true, (131271/1000000)⟩, ⟨146, true, (17599/125000)⟩, ⟨136, true, (19227/62500)⟩, ⟨126, true, (11721/40000)⟩, ⟨125, true, (334649/1000000)⟩, ⟨14, true, (5478/15625)⟩, ⟨257, true, (36703/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [49, 60, 11, 71, 74, 65, 64], ⟨457, true, (108227/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [54, 3, 4, 70, 85, 17, 84], ⟨26, true, (1547/8000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [26, 62, 12, 68, 72, 4], ⟨147, true, (33059/250000)⟩⟩, ⟨.polynomial 20, [1, 83, 75], ⟨24, true, (607/1600)⟩⟩, ⟨.polynomial 23, [83, 79, 4], ⟨59, true, (39933/125000)⟩⟩, ⟨.polynomial 34, [58, 71, 2], ⟨347, false, (651259/1000000)⟩⟩, ⟨.polynomial 26, [80, 67, 11, 69, 57], ⟨259, true, (75269/500000)⟩⟩, ⟨.polynomial 28, [11, 15, 67, 3, 78, 87, 63], ⟨267, true, (26781/250000)⟩⟩]
def state21 : List Endpoint := [⟨267, true, (26781/250000)⟩, ⟨259, true, (75269/500000)⟩, ⟨347, false, (651259/1000000)⟩, ⟨59, true, (39933/125000)⟩, ⟨24, true, (607/1600)⟩, ⟨147, true, (33059/250000)⟩, ⟨26, true, (1547/8000)⟩, ⟨457, true, (108227/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨267, true, (26781/250000)⟩, ⟨259, true, (75269/500000)⟩, ⟨347, false, (651259/1000000)⟩, ⟨59, true, (39933/125000)⟩, ⟨24, true, (607/1600)⟩, ⟨147, true, (33059/250000)⟩, ⟨26, true, (1547/8000)⟩, ⟨457, true, (108227/1000000)⟩, ⟨136, true, (19227/62500)⟩, ⟨56, true, (65607/500000)⟩, ⟨123, true, (14163/125000)⟩, ⟨478, true, (142867/500000)⟩, ⟨467, true, (49867/500000)⟩, ⟨13, true, (280837/1000000)⟩, ⟨138, true, (56879/500000)⟩, ⟨234, true, (10881/100000)⟩, ⟨236, true, (48073/500000)⟩, ⟨157, true, (94837/1000000)⟩, ⟨368, true, (47601/500000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨127, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 11, 17, 21, 22, 29, 33, 44, 45, 50, 51, 55, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 8, [8, 48, 29, 51, 35, 9, 25], ⟨367, true, (121643/1000000)⟩⟩, ⟨.polynomial 11, [51, 9, 34, 14, 50, 37, 24], ⟨56, true, (65611/500000)⟩⟩, ⟨.polynomial 29, [52, 37, 9, 15, 50, 41, 24], ⟨47, true, (125361/1000000)⟩⟩, ⟨.polynomial 12, [7, 20, 45, 51, 55, 10, 29], ⟨257, true, (73431/500000)⟩⟩, ⟨.polynomial 14, [1, 50, 9], ⟨14, true, (350597/1000000)⟩⟩, ⟨.polynomial 32, [1, 45, 22], ⟨125, true, (334699/1000000)⟩⟩, ⟨.polynomial 30, [46, 6, 35], ⟨126, true, (73281/250000)⟩⟩, ⟨.polynomial 15, [42, 6, 36], ⟨136, true, (307643/1000000)⟩⟩]
def state22 : List Endpoint := [⟨136, true, (307643/1000000)⟩, ⟨126, true, (73281/250000)⟩, ⟨125, true, (334699/1000000)⟩, ⟨14, true, (350597/1000000)⟩, ⟨257, true, (73431/500000)⟩, ⟨47, true, (125361/1000000)⟩, ⟨56, true, (65611/500000)⟩, ⟨367, true, (121643/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [35, 49, 57, 14, 3, 50], ⟨146, true, (140793/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [36, 50, 58, 15, 12, 10, 41], ⟨569, true, (65639/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [30, 39, 55, 56, 13, 40, 0], ⟨579, true, (66733/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [30, 40, 11, 51, 54, 45, 44], ⟨457, true, (13529/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [35, 3, 4, 50, 65, 16, 64], ⟨26, true, (38703/200000)⟩⟩, ⟨.polynomial 20, [0, 62, 54], ⟨24, true, (75903/200000)⟩⟩, ⟨.polynomial 23, [62, 58, 3], ⟨59, true, (159733/500000)⟩⟩, ⟨.polynomial 26, [58, 45, 9, 47, 36], ⟨259, true, (150553/1000000)⟩⟩]
def state23 : List Endpoint := [⟨259, true, (150553/1000000)⟩, ⟨59, true, (159733/500000)⟩, ⟨24, true, (75903/200000)⟩, ⟨26, true, (38703/200000)⟩, ⟨457, true, (13529/125000)⟩, ⟨579, true, (66733/500000)⟩, ⟨569, true, (65639/500000)⟩, ⟨146, true, (140793/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 28, [9, 13, 45, 2, 56, 65, 42], ⟨267, true, (2679/25000)⟩⟩, ⟨.polynomial 8, [9, 65, 46, 68, 52, 15, 42], ⟨367, true, (60823/500000)⟩⟩, ⟨.polynomial 10, [31, 59, 10, 4, 65, 33, 42], ⟨36, true, (4941/25000)⟩⟩, ⟨.polynomial 11, [69, 11, 52, 32, 68, 55, 42], ⟨56, true, (16403/125000)⟩⟩, ⟨.polynomial 29, [70, 55, 8, 33, 68, 59, 42], ⟨47, true, (62681/500000)⟩⟩, ⟨.polynomial 35, [2, 70, 59], ⟨34, true, (9591/25000)⟩⟩, ⟨.polynomial 36, [63, 5, 34], ⟨247, true, (149947/500000)⟩⟩, ⟨.polynomial 30, [63, 6, 52], ⟨126, true, (7329/25000)⟩⟩]
def state24 : List Endpoint := [⟨126, true, (7329/25000)⟩, ⟨247, true, (149947/500000)⟩, ⟨34, true, (9591/25000)⟩, ⟨47, true, (62681/500000)⟩, ⟨56, true, (16403/125000)⟩, ⟨36, true, (4941/25000)⟩, ⟨367, true, (60823/500000)⟩, ⟨267, true, (2679/25000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 15, [59, 6, 53], ⟨136, true, (153823/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [52, 66, 74, 12, 10, 9, 57], ⟨569, true, (1641/12500)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [46, 55, 71, 72, 11, 56, 0], ⟨579, true, (133467/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [46, 56, 10, 67, 70, 61, 60], ⟨457, true, (54117/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [51, 19, 3, 66, 81, 14, 80], ⟨26, true, (38713/200000)⟩⟩, ⟨.polynomial 20, [0, 78, 70], ⟨24, true, (75913/200000)⟩⟩, ⟨.polynomial 23, [78, 74, 3], ⟨59, true, (319467/1000000)⟩⟩, ⟨.polynomial 28, [7, 10, 60, 1, 71, 80, 57], ⟨267, true, (26793/250000)⟩⟩]
def state25 : List Endpoint := [⟨267, true, (26793/250000)⟩, ⟨59, true, (319467/1000000)⟩, ⟨24, true, (75913/200000)⟩, ⟨26, true, (38713/200000)⟩, ⟨457, true, (54117/500000)⟩, ⟨579, true, (133467/1000000)⟩, ⟨569, true, (1641/12500)⟩, ⟨136, true, (153823/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨267, true, (26793/250000)⟩, ⟨59, true, (319467/1000000)⟩, ⟨24, true, (75913/200000)⟩, ⟨457, true, (54117/500000)⟩, ⟨579, true, (133467/1000000)⟩, ⟨136, true, (153823/500000)⟩, ⟨247, true, (149947/500000)⟩, ⟨34, true, (9591/25000)⟩, ⟨56, true, (16403/125000)⟩, ⟨146, true, (140793/1000000)⟩, ⟨347, false, (651259/1000000)⟩, ⟨147, true, (33059/250000)⟩, ⟨123, true, (14163/125000)⟩, ⟨478, true, (142867/500000)⟩, ⟨467, true, (49867/500000)⟩, ⟨13, true, (280837/1000000)⟩, ⟨138, true, (56879/500000)⟩, ⟨234, true, (10881/100000)⟩, ⟨236, true, (48073/500000)⟩, ⟨368, true, (47601/500000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 4, 5, 7, 9, 10, 12, 23, 34, 37, 42, 43, 44, 45, 46, 47, 48, 50, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 67, 69, 70, 71, 73, 78, 79, 80, 81, 82, 83, 84, 85] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 8, [5, 37, 27, 40, 30, 8, 24], ⟨367, true, (121647/1000000)⟩⟩, ⟨.polynomial 10, [16, 35, 6, 3, 37, 18, 24], ⟨36, true, (197659/1000000)⟩⟩, ⟨.polynomial 37, [17, 8, 32, 4, 37, 19, 25], ⟨37, true, (147907/1000000)⟩⟩, ⟨.polynomial 29, [42, 33, 6, 18, 40, 36, 24], ⟨47, true, (125363/1000000)⟩⟩, ⟨.polynomial 38, [11, 30, 0, 23, 1, 33, 14], ⟨68, true, (9423/100000)⟩⟩, ⟨.polynomial 35, [3, 43, 37], ⟨34, true, (383659/1000000)⟩⟩, ⟨.polynomial 14, [2, 41, 17], ⟨14, true, (350599/1000000)⟩⟩, ⟨.polynomial 39, [45, 2, 36], ⟨48, true, (28023/100000)⟩⟩]
def state26 : List Endpoint := [⟨48, true, (28023/100000)⟩, ⟨14, true, (350599/1000000)⟩, ⟨34, true, (383659/1000000)⟩, ⟨68, true, (9423/100000)⟩, ⟨47, true, (125363/1000000)⟩, ⟨37, true, (147907/1000000)⟩, ⟨36, true, (197659/1000000)⟩, ⟨367, true, (121647/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 36, [42, 8, 22], ⟨247, true, (149953/500000)⟩⟩, ⟨.polynomial 15, [39, 8, 36], ⟨136, true, (307647/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [35, 21, 45, 6, 52, 27, 22], ⟨237, true, (98333/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [33, 20, 1, 43, 53, 13, 52], ⟨26, true, (193583/1000000)⟩⟩, ⟨.polynomial 20, [0, 50, 46], ⟨24, true, (379583/1000000)⟩⟩, ⟨.polynomial 37, [28, 4, 43, 0, 48, 30, 36], ⟨37, true, (147913/1000000)⟩⟩, ⟨.polynomial 40, [10, 30, 27, 29, 6, 44, 36], ⟨78, true, (34389/250000)⟩⟩, ⟨.polynomial 38, [9, 41, 11, 34, 1, 44, 25], ⟨68, true, (47117/500000)⟩⟩]
def state27 : List Endpoint := [⟨68, true, (47117/500000)⟩, ⟨78, true, (34389/250000)⟩, ⟨37, true, (147913/1000000)⟩, ⟨24, true, (379583/1000000)⟩, ⟨26, true, (193583/1000000)⟩, ⟨237, true, (98333/1000000)⟩, ⟨136, true, (307647/1000000)⟩, ⟨247, true, (149953/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-280837/1000000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-350599/1000000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-319467/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor5 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-48073/500000),[])]
def factor8 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-279/1000),[])]
def factor9 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-98333/1000000),[])]
def factor10 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-142867/500000),[])]
def factor11 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-133467/1000000),[])]
def factor12 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-49867/500000),[])]
def factor13 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-140793/1000000),[])]
def factor15 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-33059/250000),[])]
def factor16 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-34389/250000),[])]
def factor17 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[5]),(-1,[3])]
def factor19 : Polynomial := [(1,[2]),(-1,[4])]
def factor20 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation21
def factor21 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation22
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation22
def factor22 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor23 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-47117/500000),[])]
def factor24 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state27, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (280837/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((280837/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (350599/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((350599/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (319467/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((319467/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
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
  · have he := hb (⟨236, true, (48073/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((48073/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (98333/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((98333/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (142867/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((142867/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (133467/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((133467/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (49867/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((49867/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (140793/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((140793/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (33059/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((33059/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (34389/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((34389/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation21.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation21.rel.index facts true).getD [] = (CoordinateRelation21.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.rel.terms) hs (by decide +kernel) hr
    unfold factor21
    norm_num [CoordinateRelation21.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation22.terms (by simpa [CoordinateRelation22.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨68, true, (47117/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((47117/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(470329/1000000)), ((31/251),(31657/55000)), ((133357/250000),(220/251)), ((133357/250000),(220/251)), ((133357/250000),(220/251)), ((133357/250000),(220/251)), ((370523/1000000),(220/251)), ((34477/200000),(733331/1000000)), ((31/251),(514649/1000000)), ((88279/250000),(744259/1000000)), ((704007/1000000),1), ((31/251),(275249/500000)), ((31/251),(128003/250000)), ((704007/1000000),1)]

def box0 : Box := [((31/251),(65737/125000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((121997/250000),(220/251)), ((59263/125000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((611627/1000000),1), ((31/251),(31657/55000)), ((31/251),(128003/250000)), ((305747/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(111217/200000)⟩, ⟨0,5,true,(88783/200000)⟩, ⟨1,0,false,(65737/125000)⟩, ⟨1,5,true,(59263/125000)⟩, ⟨2,4,true,(121997/250000)⟩, ⟨2,12,false,(128003/250000)⟩, ⟨2,13,true,(305747/500000)⟩, ⟨3,10,true,(611627/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(65737/125000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((502521/1000000),(220/251)), ((121997/250000),(220/251)), ((59263/125000),(220/251)), ((370523/1000000),(220/251)), ((25537/200000),(220/251)), ((31/251),(629321/1000000)), ((13059/100000),(220/251)), ((611627/1000000),1), ((31/251),(275249/500000)), ((31/251),(128003/250000)), ((81789/125000),1)]
def cutGroup1 : List Cut := [⟨4,3,true,(446507/1000000)⟩, ⟨5,3,true,(502521/1000000)⟩, ⟨6,13,true,(81789/125000)⟩, ⟨7,7,true,(25537/200000)⟩, ⟨8,6,true,(370523/1000000)⟩, ⟨9,9,true,(13059/100000)⟩, ⟨10,8,false,(629321/1000000)⟩, ⟨10,11,false,(275249/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(65737/125000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((502521/1000000),(220/251)), ((121997/250000),(220/251)), ((59263/125000),(220/251)), ((370523/1000000),(220/251)), ((25537/200000),(367851/500000)), ((31/251),(514649/1000000)), ((88279/250000),(744259/1000000)), ((611627/1000000),1), ((31/251),(275249/500000)), ((31/251),(128003/250000)), ((81789/125000),1)]
def cutGroup2 : List Cut := [⟨11,9,false,(822751/1000000)⟩, ⟨12,7,false,(77727/100000)⟩, ⟨13,9,false,(94551/125000)⟩, ⟨14,7,false,(367851/500000)⟩, ⟨15,9,false,(744259/1000000)⟩, ⟨16,9,true,(261061/1000000)⟩, ⟨17,8,false,(514649/1000000)⟩, ⟨17,9,true,(88279/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(470329/1000000)), ((31/251),(31657/55000)), ((529671/1000000),(220/251)), ((531951/1000000),(220/251)), ((529671/1000000),(220/251)), ((502521/1000000),(220/251)), ((370523/1000000),(220/251)), ((25537/200000),(367851/500000)), ((31/251),(514649/1000000)), ((88279/250000),(744259/1000000)), ((702049/1000000),1), ((31/251),(275249/500000)), ((31/251),(128003/250000)), ((81789/125000),1)]
def cutGroup3 : List Cut := [⟨18,5,true,(502521/1000000)⟩, ⟨19,2,true,(121997/250000)⟩, ⟨20,4,true,(502521/1000000)⟩, ⟨21,0,false,(470329/1000000)⟩, ⟨21,4,true,(529671/1000000)⟩, ⟨22,2,true,(529671/1000000)⟩, ⟨3,10,true,(702049/1000000)⟩, ⟨4,3,true,(531951/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(470329/1000000)), ((31/251),(31657/55000)), ((531951/1000000),(220/251)), ((133357/250000),(220/251)), ((531951/1000000),(220/251)), ((531951/1000000),(220/251)), ((370523/1000000),(220/251)), ((85777/500000),(733331/1000000)), ((31/251),(514649/1000000)), ((88279/250000),(744259/1000000)), ((704007/1000000),1), ((31/251),(275249/500000)), ((31/251),(128003/250000)), ((169681/250000),1)]
def cutGroup4 : List Cut := [⟨6,13,true,(169681/250000)⟩, ⟨23,7,true,(85777/500000)⟩, ⟨24,7,false,(733331/1000000)⟩, ⟨18,5,true,(531951/1000000)⟩, ⟨20,4,true,(531951/1000000)⟩, ⟨22,2,true,(531951/1000000)⟩, ⟨3,10,true,(704007/1000000)⟩, ⟨4,3,true,(133357/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨6,13,true,(704007/1000000)⟩, ⟨23,7,true,(34477/200000)⟩, ⟨18,5,true,(133357/250000)⟩, ⟨20,4,true,(133357/250000)⟩, ⟨22,2,true,(133357/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state27, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hAFP hAFQ hAEP hAQS hBEP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hs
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
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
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
  exact coordinate_bounds p hs hstate27


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,2,6) true, Bracket.fact (8,9,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,0) true, Bracket.fact (7,4,0) false, Bracket.fact (7,2,1) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((21806484271183/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((11206661/251000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((104992613/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((222291304361/2761000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,6) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((259515245689/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-18779/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-1281881245689/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,7,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  let tb14 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb7
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht7 (by rfl)
  have hf14 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    apply Bracket.fact_intro (8,9,7) true
    exact p.entry_cap_outside (k := 3) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb15 := (Bracket.fact (8,9,7) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (9,2,6) true) := by
    apply Bracket.fact_intro (9,2,6) true
    exact p.exit_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb16 := (Bracket.fact (9,2,6) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  exact ht16

def seeds : List Endpoint := [⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (35625093/62750000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨135, true, (133357/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨125, true, (5367789701699/15687500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (133357/250000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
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
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (35625093/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((35625093/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (133357/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-133357/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (5367789701699/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-5367789701699/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (133357/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-133357/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [[(-1,[45, 16]), (1,[14, 56]), (-1,[46, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (1,[126, 147]), (-1,[127, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 2 3 4 1 6
def clause : Clause := [[(1,[134, 26]), (-1,[146, 23]), (-1,[136, 24]), (-1,[346, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (-1,[16, 234]), (1,[36, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.supportPent (9,5,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C16

namespace C17
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C17

namespace C18
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C18

namespace C19
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [[(-1,[126, 47]), (-1,[167, 24]), (1,[267, 14]), (-1,[127, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(-1,[34, 678]), (1,[347, 68]), (-1,[47, 368]), (-1,[37, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,3,2,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C16.terms (by simpa [C16.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C17.terms (by simpa [C17.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C18.terms (by
      have h := p.upper_area.1
      norm_num [C18.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 30, 17], ⟨126, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [50, 42, 48, 46, 12], ⟨13, true, (109501/1000000)⟩⟩, ⟨.polynomial 2, [46, 40, 44, 43, 9], ⟨56, true, (98807/1000000)⟩⟩, ⟨.polynomial 3, [52, 34, 50, 37, 15], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [0, 28, 37, 30, 4], ⟨234, true, (21567/200000)⟩⟩, ⟨.polynomial 5, [48, 35, 47, 36, 17], ⟨146, true, (131143/1000000)⟩⟩, ⟨.polynomial 6, [37, 20, 33, 0, 5], ⟨147, true, (22227/200000)⟩⟩, ⟨.polynomial 7, [1, 56, 29, 55, 32, 54, 9], ⟨26, true, (7037/62500)⟩⟩]
def state0 : List Endpoint := [⟨26, true, (7037/62500)⟩, ⟨147, true, (22227/200000)⟩, ⟨146, true, (131143/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨56, true, (98807/1000000)⟩, ⟨13, true, (109501/1000000)⟩, ⟨126, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [30, 48, 22, 53, 29, 5, 14], ⟨367, true, (128403/1000000)⟩⟩, ⟨.polynomial 9, [41, 46, 29, 55, 40, 49, 12], ⟨47, true, (3387/31250)⟩⟩, ⟨.polynomial 10, [8, 40, 32, 58, 48, 5, 14], ⟨36, true, (134753/1000000)⟩⟩, ⟨.polynomial 11, [55, 33, 30, 9, 53, 34, 13], ⟨56, true, (123499/1000000)⟩⟩, ⟨.polynomial 12, [4, 54, 42], ⟨24, true, (9331/31250)⟩⟩, ⟨.polynomial 13, [3, 50, 6], ⟨14, true, (312519/1000000)⟩⟩, ⟨.polynomial 14, [35, 5, 28], ⟨136, true, (314403/1000000)⟩⟩, ⟨.polynomial 15, [54, 24], ⟨259, true, (31041/250000)⟩⟩]
def state1 : List Endpoint := [⟨259, true, (31041/250000)⟩, ⟨136, true, (314403/1000000)⟩, ⟨14, true, (312519/1000000)⟩, ⟨24, true, (9331/31250)⟩, ⟨56, true, (123499/1000000)⟩, ⟨36, true, (134753/1000000)⟩, ⟨47, true, (3387/31250)⟩, ⟨367, true, (128403/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [11], ⟨123, true, (21567/200000)⟩⟩, ⟨.polynomial 17, [58], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 18, [44], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, false⟩, [31, 49, 61, 11, 29, 26], ⟨16, false, (24337/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [32, 50, 62, 12, 2, 3, 22], ⟨136, false, (147021/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [33, 51, 63, 13, 7, 52], ⟨146, true, (135661/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [34, 52, 64, 14, 61, 6, 40], ⟨569, true, (122269/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [31, 48, 65, 12, 64, 46, 43], ⟨156, true, (187141/1000000)⟩⟩]
def state2 : List Endpoint := [⟨156, true, (187141/1000000)⟩, ⟨569, true, (122269/1000000)⟩, ⟨146, true, (135661/1000000)⟩, ⟨136, false, (147021/250000)⟩, ⟨16, false, (24337/40000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (21567/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [4, 38, 60, 61, 68, 44, 43], ⟨457, true, (109993/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [5, 39, 61, 62, 64, 40, 2], ⟨579, true, (7869/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [28, 4, 11, 51, 75, 13, 73], ⟨26, true, (83373/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [6, 41, 18, 48, 53, 5], ⟨147, true, (131203/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [7, 42, 19, 49, 51, 4], ⟨157, true, (113951/1000000)⟩⟩, ⟨.polynomial 19, [2, 71, 59], ⟨24, true, (176373/500000)⟩⟩, ⟨.polynomial 20, [20, 67, 2], ⟨14, true, (332587/1000000)⟩⟩, ⟨.polynomial 21, [71, 68, 2], ⟨15, true, (299951/1000000)⟩⟩]
def state3 : List Endpoint := [⟨15, true, (299951/1000000)⟩, ⟨14, true, (332587/1000000)⟩, ⟨24, true, (176373/500000)⟩, ⟨157, true, (113951/1000000)⟩, ⟨147, true, (131203/1000000)⟩, ⟨26, true, (83373/500000)⟩, ⟨579, true, (7869/62500)⟩, ⟨457, true, (109993/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 22, [72, 67, 6], ⟨59, true, (9747/31250)⟩⟩, ⟨.polynomial 23, [82, 59, 15, 28, 41], ⟨123, true, (22903/200000)⟩⟩, ⟨.polynomial 4, [0, 58, 67, 60, 34], ⟨234, true, (108973/1000000)⟩⟩, ⟨.polynomial 5, [4, 65, 77, 66, 47], ⟨146, true, (69183/500000)⟩⟩, ⟨.polynomial 24, [68, 51, 65, 54, 17], ⟨259, true, (19103/125000)⟩⟩, ⟨.polynomial 25, [63, 51, 58, 1, 16], ⟨147, true, (13163/100000)⟩⟩, ⟨.polynomial 26, [66, 28, 52, 8, 65, 80, 45], ⟨267, true, (23803/250000)⟩⟩, ⟨.polynomial 8, [24, 79, 53, 84, 60, 27, 45], ⟨367, true, (136871/1000000)⟩⟩]
def state4 : List Endpoint := [⟨367, true, (136871/1000000)⟩, ⟨267, true, (23803/250000)⟩, ⟨147, true, (13163/100000)⟩, ⟨259, true, (19103/125000)⟩, ⟨146, true, (69183/500000)⟩, ⟨234, true, (108973/1000000)⟩, ⟨123, true, (22903/200000)⟩, ⟨59, true, (9747/31250)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨367, true, (136871/1000000)⟩, ⟨267, true, (23803/250000)⟩, ⟨147, true, (13163/100000)⟩, ⟨259, true, (19103/125000)⟩, ⟨234, true, (108973/1000000)⟩, ⟨123, true, (22903/200000)⟩, ⟨59, true, (9747/31250)⟩, ⟨15, true, (299951/1000000)⟩, ⟨24, true, (176373/500000)⟩, ⟨157, true, (113951/1000000)⟩, ⟨457, true, (109993/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨136, true, (314403/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (133357/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨127, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (133357/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 15, 20, 21, 22, 25, 40, 41, 42, 44, 45, 46, 47, 48, 52, 53, 54, 55, 56, 58, 59, 60, 61, 63, 64, 65, 66, 67, 70, 71, 72, 73, 75, 76, 77, 78, 80, 82, 84, 85, 87, 89] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 10, [13, 37, 14, 8, 44, 4, 18], ⟨36, true, (95411/500000)⟩⟩, ⟨.polynomial 27, [9, 15, 38, 14, 47, 6, 18], ⟨26, true, (33657/200000)⟩⟩, ⟨.polynomial 11, [49, 16, 31, 15, 48, 34, 19], ⟨56, true, (74249/500000)⟩⟩, ⟨.polynomial 28, [50, 34, 13, 16, 48, 38, 19], ⟨47, true, (5083/40000)⟩⟩, ⟨.polynomial 29, [12, 13, 42, 49, 53, 14, 25], ⟨257, true, (152681/1000000)⟩⟩, ⟨.polynomial 12, [3, 51, 42], ⟨24, true, (70857/200000)⟩⟩, ⟨.polynomial 13, [2, 49, 8], ⟨14, true, (70341/200000)⟩⟩, ⟨.polynomial 30, [43, 8, 32], ⟨126, true, (70303/250000)⟩⟩]
def state5 : List Endpoint := [⟨126, true, (70303/250000)⟩, ⟨14, true, (70341/200000)⟩, ⟨24, true, (70857/200000)⟩, ⟨257, true, (152681/1000000)⟩, ⟨47, true, (5083/40000)⟩, ⟨56, true, (74249/500000)⟩, ⟨26, true, (33657/200000)⟩, ⟨36, true, (95411/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 14, [39, 8, 33], ⟨136, true, (322871/1000000)⟩⟩, ⟨.polynomial 17, [16], ⟨13, true, (299951/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [33, 47, 56, 8, 0, 15, 27], ⟨136, false, (584359/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [34, 48, 57, 9, 4, 49], ⟨146, true, (70471/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [35, 49, 58, 10, 18, 15, 40], ⟨569, true, (130567/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [35, 47, 59, 12, 20, 45, 43], ⟨156, true, (189499/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [25, 39, 56, 57, 20, 40, 1], ⟨579, true, (66101/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [32, 3, 6, 49, 65, 9, 64], ⟨26, true, (2957/15625)⟩⟩]
def state6 : List Endpoint := [⟨26, true, (2957/15625)⟩, ⟨579, true, (66101/500000)⟩, ⟨156, true, (189499/1000000)⟩, ⟨569, true, (130567/1000000)⟩, ⟨146, true, (70471/500000)⟩, ⟨136, false, (584359/1000000)⟩, ⟨13, true, (299951/1000000)⟩, ⟨136, true, (322871/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [5, 41, 16, 47, 51, 4], ⟨147, true, (132879/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [6, 42, 17, 48, 49, 3], ⟨157, true, (28763/250000)⟩⟩, ⟨.polynomial 19, [2, 64, 55], ⟨24, true, (23453/62500)⟩⟩, ⟨.polynomial 20, [15, 62, 2], ⟨14, true, (176477/500000)⟩⟩, ⟨.polynomial 21, [65, 63, 2], ⟨15, true, (75263/250000)⟩⟩, ⟨.polynomial 22, [66, 62, 6], ⟨59, true, (159101/500000)⟩⟩, ⟨.polynomial 31, [17, 58, 4], ⟨125, true, (360733/1000000)⟩⟩, ⟨.polynomial 23, [73, 58, 13, 27, 45], ⟨123, true, (117663/1000000)⟩⟩]
def state7 : List Endpoint := [⟨123, true, (117663/1000000)⟩, ⟨125, true, (360733/1000000)⟩, ⟨59, true, (159101/500000)⟩, ⟨15, true, (75263/250000)⟩, ⟨14, true, (176477/500000)⟩, ⟨24, true, (23453/62500)⟩, ⟨157, true, (28763/250000)⟩, ⟨147, true, (132879/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 4, [0, 57, 64, 59, 39], ⟨234, true, (54699/500000)⟩⟩, ⟨.polynomial 5, [5, 62, 71, 63, 48], ⟨146, true, (141111/1000000)⟩⟩, ⟨.polynomial 24, [65, 52, 3, 54, 38], ⟨259, true, (31693/200000)⟩⟩, ⟨.polynomial 25, [62, 52, 58, 1, 16], ⟨147, true, (66453/500000)⟩⟩, ⟨.polynomial 26, [20, 24, 53, 9, 64, 74, 49], ⟨267, true, (105289/1000000)⟩⟩, ⟨.polynomial 8, [20, 74, 54, 77, 60, 26, 49], ⟨367, true, (141587/1000000)⟩⟩, ⟨.polynomial 10, [20, 67, 21, 11, 74, 5, 48], ⟨36, true, (204877/1000000)⟩⟩, ⟨.polynomial 11, [78, 22, 60, 21, 77, 63, 48], ⟨56, true, (152399/1000000)⟩⟩]
def state8 : List Endpoint := [⟨56, true, (152399/1000000)⟩, ⟨36, true, (204877/1000000)⟩, ⟨367, true, (141587/1000000)⟩, ⟨267, true, (105289/1000000)⟩, ⟨147, true, (66453/500000)⟩, ⟨259, true, (31693/200000)⟩, ⟨146, true, (141111/1000000)⟩, ⟨234, true, (54699/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 28, [79, 63, 42, 22, 77, 67, 48], ⟨47, true, (25941/200000)⟩⟩, ⟨.polynomial 29, [14, 15, 71, 78, 82, 43, 54], ⟨257, true, (31327/200000)⟩⟩, ⟨.polynomial 13, [1, 77, 6], ⟨14, true, (355611/1000000)⟩⟩, ⟨.polynomial 30, [71, 6, 60], ⟨126, true, (291289/1000000)⟩⟩, ⟨.polynomial 14, [67, 6, 61], ⟨136, true, (327587/1000000)⟩⟩, ⟨.polynomial 17, [16], ⟨13, true, (75263/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [61, 75, 84, 22, 0, 14, 55], ⟨136, false, (583787/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [62, 76, 85, 23, 4, 77], ⟨146, true, (141469/1000000)⟩⟩]
def state9 : List Endpoint := [⟨146, true, (141469/1000000)⟩, ⟨136, false, (583787/1000000)⟩, ⟨13, true, (75263/250000)⟩, ⟨136, true, (327587/1000000)⟩, ⟨126, true, (291289/1000000)⟩, ⟨14, true, (355611/1000000)⟩, ⟨257, true, (31327/200000)⟩, ⟨47, true, (25941/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨146, true, (141469/1000000)⟩, ⟨136, false, (583787/1000000)⟩, ⟨13, true, (75263/250000)⟩, ⟨136, true, (327587/1000000)⟩, ⟨126, true, (291289/1000000)⟩, ⟨257, true, (31327/200000)⟩, ⟨47, true, (25941/200000)⟩, ⟨56, true, (152399/1000000)⟩, ⟨36, true, (204877/1000000)⟩, ⟨367, true, (141587/1000000)⟩, ⟨259, true, (31693/200000)⟩, ⟨234, true, (54699/500000)⟩, ⟨59, true, (159101/500000)⟩, ⟨15, true, (75263/250000)⟩, ⟨24, true, (23453/62500)⟩, ⟨26, true, (2957/15625)⟩, ⟨457, true, (109993/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (133357/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨127, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (133357/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 13, 15, 18, 19, 21, 24, 50, 51, 52, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [27, 41, 50, 15, 12, 10, 32], ⟨569, true, (8261/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [27, 39, 51, 9, 14, 37, 35], ⟨156, true, (189623/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [19, 31, 48, 49, 14, 32, 1], ⟨579, true, (133411/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [24, 3, 6, 41, 57, 17, 56], ⟨26, true, (198489/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [5, 33, 13, 39, 43, 4], ⟨147, true, (66547/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [6, 34, 14, 40, 41, 3], ⟨157, true, (23037/200000)⟩⟩, ⟨.polynomial 19, [2, 56, 47], ⟨24, true, (384489/1000000)⟩⟩, ⟨.polynomial 20, [13, 54, 2], ⟨14, true, (355799/1000000)⟩⟩]
def state10 : List Endpoint := [⟨14, true, (355799/1000000)⟩, ⟨24, true, (384489/1000000)⟩, ⟨157, true, (23037/200000)⟩, ⟨147, true, (66547/500000)⟩, ⟨26, true, (198489/1000000)⟩, ⟨579, true, (133411/1000000)⟩, ⟨156, true, (189623/1000000)⟩, ⟨569, true, (8261/62500)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 21, [57, 55, 2], ⟨15, true, (60237/200000)⟩⟩, ⟨.polynomial 22, [58, 54, 6], ⟨59, true, (319411/1000000)⟩⟩, ⟨.polynomial 31, [15, 50, 4], ⟨125, true, (18241/50000)⟩⟩, ⟨.polynomial 23, [65, 50, 13, 22, 37], ⟨123, true, (117963/1000000)⟩⟩, ⟨.polynomial 4, [0, 49, 56, 51, 31], ⟨234, true, (54719/500000)⟩⟩, ⟨.polynomial 4, [1, 50, 57, 52, 36], ⟨138, true, (57207/500000)⟩⟩, ⟨.polynomial 5, [6, 55, 64, 56, 41], ⟨146, true, (70747/500000)⟩⟩, ⟨.polynomial 24, [58, 45, 4, 47, 33], ⟨259, true, (159707/1000000)⟩⟩]
def state11 : List Endpoint := [⟨259, true, (159707/1000000)⟩, ⟨146, true, (70747/500000)⟩, ⟨138, true, (57207/500000)⟩, ⟨234, true, (54719/500000)⟩, ⟨123, true, (117963/1000000)⟩, ⟨125, true, (18241/50000)⟩, ⟨59, true, (319411/1000000)⟩, ⟨15, true, (60237/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 25, [55, 45, 51, 1, 17], ⟨147, true, (66549/500000)⟩⟩, ⟨.polynomial 26, [21, 23, 46, 10, 57, 67, 42], ⟨267, true, (109149/1000000)⟩⟩, ⟨.polynomial 8, [21, 67, 47, 70, 53, 25, 42], ⟨367, true, (142801/1000000)⟩⟩, ⟨.polynomial 10, [21, 60, 22, 12, 67, 6, 41], ⟨36, true, (2631/12500)⟩⟩, ⟨.polynomial 11, [71, 23, 53, 22, 70, 56, 41], ⟨56, true, (3069/20000)⟩⟩, ⟨.polynomial 28, [72, 56, 37, 23, 70, 60, 41], ⟨47, true, (129843/1000000)⟩⟩, ⟨.polynomial 29, [15, 16, 64, 71, 75, 38, 47], ⟨257, true, (31623/200000)⟩⟩, ⟨.polynomial 13, [1, 70, 6], ⟨14, true, (355941/1000000)⟩⟩]
def state12 : List Endpoint := [⟨14, true, (355941/1000000)⟩, ⟨257, true, (31623/200000)⟩, ⟨47, true, (129843/1000000)⟩, ⟨56, true, (3069/20000)⟩, ⟨36, true, (2631/12500)⟩, ⟨367, true, (142801/1000000)⟩, ⟨267, true, (109149/1000000)⟩, ⟨147, true, (66549/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 30, [64, 6, 53], ⟨126, true, (295149/1000000)⟩⟩, ⟨.polynomial 14, [60, 6, 54], ⟨136, true, (328801/1000000)⟩⟩, ⟨.polynomial 17, [17], ⟨13, true, (60237/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [54, 68, 77, 23, 0, 15, 48], ⟨136, false, (36483/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [55, 69, 78, 24, 4, 70], ⟨146, true, (141513/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [56, 70, 79, 25, 19, 13, 61], ⟨569, true, (132507/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [56, 68, 80, 10, 21, 66, 64], ⟨156, true, (94819/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [55, 25, 78, 80, 81, 64, 2], ⟨467, true, (24959/250000)⟩⟩]
def state13 : List Endpoint := [⟨467, true, (24959/250000)⟩, ⟨156, true, (94819/500000)⟩, ⟨569, true, (132507/1000000)⟩, ⟨146, true, (141513/1000000)⟩, ⟨136, false, (36483/62500)⟩, ⟨13, true, (60237/200000)⟩, ⟨136, true, (328801/1000000)⟩, ⟨126, true, (295149/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨467, true, (24959/250000)⟩, ⟨156, true, (94819/500000)⟩, ⟨569, true, (132507/1000000)⟩, ⟨146, true, (141513/1000000)⟩, ⟨136, false, (36483/62500)⟩, ⟨13, true, (60237/200000)⟩, ⟨136, true, (328801/1000000)⟩, ⟨126, true, (295149/1000000)⟩, ⟨257, true, (31623/200000)⟩, ⟨56, true, (3069/20000)⟩, ⟨367, true, (142801/1000000)⟩, ⟨138, true, (57207/500000)⟩, ⟨234, true, (54719/500000)⟩, ⟨59, true, (319411/1000000)⟩, ⟨24, true, (384489/1000000)⟩, ⟨457, true, (109993/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (133357/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨127, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (133357/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 18, 19, 22, 25, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [16, 27, 44, 45, 13, 28, 2], ⟨579, true, (66823/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [22, 4, 8, 40, 43, 36, 12], ⟨368, true, (11909/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [22, 5, 8, 38, 54, 16, 53], ⟨26, true, (101173/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [7, 30, 13, 36, 40, 6], ⟨147, true, (66557/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [8, 31, 14, 37, 38, 5], ⟨157, true, (115199/1000000)⟩⟩, ⟨.polynomial 19, [2, 53, 44], ⟨24, true, (194173/500000)⟩⟩, ⟨.polynomial 21, [53, 51, 1], ⟨15, true, (301199/1000000)⟩⟩, ⟨.polynomial 22, [54, 50, 6], ⟨59, true, (159823/500000)⟩⟩]
def state14 : List Endpoint := [⟨59, true, (159823/500000)⟩, ⟨15, true, (301199/1000000)⟩, ⟨24, true, (194173/500000)⟩, ⟨157, true, (115199/1000000)⟩, ⟨147, true, (66557/500000)⟩, ⟨26, true, (101173/500000)⟩, ⟨368, true, (11909/125000)⟩, ⟨579, true, (66823/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 31, [16, 46, 3], ⟨125, true, (183157/500000)⟩⟩, ⟨.polynomial 32, [9, 38, 35], ⟨478, true, (71459/250000)⟩⟩, ⟨.polynomial 23, [62, 47, 15, 22, 34], ⟨123, true, (23599/200000)⟩⟩, ⟨.polynomial 4, [0, 46, 53, 48, 29], ⟨234, true, (54721/500000)⟩⟩, ⟨.polynomial 24, [53, 40, 3, 42, 29], ⟨259, true, (160161/1000000)⟩⟩, ⟨.polynomial 8, [19, 60, 40, 63, 46, 22, 35], ⟨367, true, (1789/12500)⟩⟩, ⟨.polynomial 10, [19, 53, 20, 8, 60, 2, 35], ⟨36, true, (8499/40000)⟩⟩, ⟨.polynomial 11, [64, 21, 46, 20, 63, 49, 35], ⟨56, true, (30741/200000)⟩⟩]
def state15 : List Endpoint := [⟨56, true, (30741/200000)⟩, ⟨36, true, (8499/40000)⟩, ⟨367, true, (1789/12500)⟩, ⟨259, true, (160161/1000000)⟩, ⟨234, true, (54721/500000)⟩, ⟨123, true, (23599/200000)⟩, ⟨478, true, (71459/250000)⟩, ⟨125, true, (183157/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 28, [65, 49, 31, 21, 63, 53, 35], ⟨47, true, (6493/50000)⟩⟩, ⟨.polynomial 29, [11, 12, 57, 64, 68, 32, 40], ⟨257, true, (19839/125000)⟩⟩, ⟨.polynomial 13, [1, 63, 14], ⟨14, true, (177987/500000)⟩⟩, ⟨.polynomial 14, [52, 5, 46], ⟨136, true, (2057/6250)⟩⟩, ⟨.polynomial 17, [13], ⟨13, true, (301199/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [46, 60, 69, 18, 0, 10, 41], ⟨136, false, (291861/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [47, 61, 70, 19, 3, 62], ⟨146, true, (70759/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [48, 62, 71, 20, 15, 10, 53], ⟨569, true, (663/5000)⟩⟩]
def state16 : List Endpoint := [⟨569, true, (663/5000)⟩, ⟨146, true, (70759/500000)⟩, ⟨136, false, (291861/500000)⟩, ⟨13, true, (301199/1000000)⟩, ⟨136, true, (2057/6250)⟩, ⟨14, true, (177987/500000)⟩, ⟨257, true, (19839/125000)⟩, ⟨47, true, (6493/50000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [48, 60, 72, 9, 17, 58, 56], ⟨156, true, (189639/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [41, 52, 69, 70, 17, 53, 1], ⟨579, true, (2089/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [46, 3, 6, 62, 78, 20, 77], ⟨26, true, (203901/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [5, 54, 13, 60, 64, 4], ⟨147, true, (33279/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [6, 55, 14, 61, 62, 3], ⟨157, true, (72/625)⟩⟩, ⟨.polynomial 19, [2, 77, 68], ⟨24, true, (389901/1000000)⟩⟩, ⟨.polynomial 21, [77, 75, 1], ⟨15, true, (753/2500)⟩⟩, ⟨.polynomial 22, [78, 74, 5], ⟨59, true, (19981/62500)⟩⟩]
def state17 : List Endpoint := [⟨59, true, (19981/62500)⟩, ⟨15, true, (753/2500)⟩, ⟨24, true, (389901/1000000)⟩, ⟨157, true, (72/625)⟩, ⟨147, true, (33279/250000)⟩, ⟨26, true, (203901/1000000)⟩, ⟨579, true, (2089/15625)⟩, ⟨156, true, (189639/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨59, true, (19981/62500)⟩, ⟨15, true, (753/2500)⟩, ⟨24, true, (389901/1000000)⟩, ⟨157, true, (72/625)⟩, ⟨147, true, (33279/250000)⟩, ⟨26, true, (203901/1000000)⟩, ⟨146, true, (70759/500000)⟩, ⟨13, true, (301199/1000000)⟩, ⟨136, true, (2057/6250)⟩, ⟨257, true, (19839/125000)⟩, ⟨56, true, (30741/200000)⟩, ⟨234, true, (54721/500000)⟩, ⟨478, true, (71459/250000)⟩, ⟨368, true, (11909/125000)⟩, ⟨467, true, (24959/250000)⟩, ⟨457, true, (109993/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (133357/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨127, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (133357/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 9, 11, 12, 14, 16, 20, 22, 30, 32, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 31, [9, 37, 3], ⟨125, true, (5733/15625)⟩⟩, ⟨.polynomial 33, [21, 33, 5], ⟨347, false, (650379/1000000)⟩⟩, ⟨.polynomial 23, [53, 38, 9, 13, 26], ⟨123, true, (58999/500000)⟩⟩, ⟨.polynomial 4, [0, 37, 44, 39, 21], ⟨234, true, (109443/1000000)⟩⟩, ⟨.polynomial 24, [44, 32, 3, 34, 21], ⟨259, true, (160343/1000000)⟩⟩, ⟨.polynomial 8, [13, 51, 32, 54, 37, 15, 27], ⟨367, true, (143201/1000000)⟩⟩, ⟨.polynomial 11, [54, 14, 37, 13, 53, 39, 26], ⟨56, true, (15377/100000)⟩⟩, ⟨.polynomial 28, [55, 39, 22, 14, 53, 43, 26], ⟨47, true, (129861/1000000)⟩⟩]
def state18 : List Endpoint := [⟨47, true, (129861/1000000)⟩, ⟨56, true, (15377/100000)⟩, ⟨367, true, (143201/1000000)⟩, ⟨259, true, (160343/1000000)⟩, ⟨234, true, (109443/1000000)⟩, ⟨123, true, (58999/500000)⟩, ⟨347, false, (650379/1000000)⟩, ⟨125, true, (5733/15625)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 29, [10, 11, 47, 54, 58, 23, 31], ⟨257, true, (3179/20000)⟩⟩, ⟨.polynomial 34, [0, 46, 12], ⟨125, true, (7343/20000)⟩⟩, ⟨.polynomial 14, [42, 4, 37], ⟨136, true, (329201/1000000)⟩⟩, ⟨.polynomial 17, [12], ⟨13, true, (753/2500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [37, 50, 59, 17, 12, 7, 42], ⟨569, true, (132631/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [29, 40, 56, 57, 13, 41, 0], ⟨579, true, (133709/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [34, 20, 3, 49, 65, 16, 64], ⟨26, true, (6391/31250)⟩⟩, ⟨.polynomial 19, [0, 62, 53], ⟨24, true, (24407/62500)⟩⟩]
def state19 : List Endpoint := [⟨24, true, (24407/62500)⟩, ⟨26, true, (6391/31250)⟩, ⟨579, true, (133709/1000000)⟩, ⟨569, true, (132631/1000000)⟩, ⟨13, true, (753/2500)⟩, ⟨136, true, (329201/1000000)⟩, ⟨125, true, (7343/20000)⟩, ⟨257, true, (3179/20000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 22, [62, 58, 2], ⟨59, true, (319709/1000000)⟩⟩, ⟨.polynomial 24, [57, 45, 7, 47, 34], ⟨259, true, (5013/31250)⟩⟩, ⟨.polynomial 8, [7, 64, 45, 67, 50, 11, 40], ⟨367, true, (71611/500000)⟩⟩, ⟨.polynomial 11, [67, 8, 50, 7, 66, 52, 39], ⟨56, true, (76893/500000)⟩⟩, ⟨.polynomial 29, [4, 23, 59, 66, 70, 35, 43], ⟨257, true, (39761/250000)⟩⟩, ⟨.polynomial 34, [0, 58, 24], ⟨125, true, (91811/250000)⟩⟩, ⟨.polynomial 14, [54, 3, 49], ⟨136, true, (164611/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [48, 61, 70, 8, 6, 5, 53], ⟨569, true, (66321/500000)⟩⟩]
def state20 : List Endpoint := [⟨569, true, (66321/500000)⟩, ⟨136, true, (164611/500000)⟩, ⟨125, true, (91811/250000)⟩, ⟨257, true, (39761/250000)⟩, ⟨56, true, (76893/500000)⟩, ⟨367, true, (71611/500000)⟩, ⟨259, true, (5013/31250)⟩, ⟨59, true, (319709/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [40, 51, 67, 68, 7, 52, 0], ⟨579, true, (8357/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [45, 31, 2, 60, 76, 9, 75], ⟨26, true, (204749/1000000)⟩⟩, ⟨.polynomial 19, [0, 73, 64], ⟨24, true, (390749/1000000)⟩⟩, ⟨.polynomial 22, [73, 69, 2], ⟨59, true, (9991/31250)⟩⟩, ⟨.polynomial 24, [68, 56, 6, 58, 45], ⟨259, true, (40111/250000)⟩⟩, ⟨.polynomial 8, [6, 75, 56, 78, 61, 9, 51], ⟨367, true, (143227/1000000)⟩⟩, ⟨.polynomial 11, [78, 7, 61, 18, 77, 63, 50], ⟨56, true, (15379/100000)⟩⟩, ⟨.polynomial 29, [4, 34, 70, 77, 81, 46, 54], ⟨257, true, (3977/25000)⟩⟩]
def state21 : List Endpoint := [⟨257, true, (3977/25000)⟩, ⟨56, true, (15379/100000)⟩, ⟨367, true, (143227/1000000)⟩, ⟨259, true, (40111/250000)⟩, ⟨59, true, (9991/31250)⟩, ⟨24, true, (390749/1000000)⟩, ⟨26, true, (204749/1000000)⟩, ⟨579, true, (8357/62500)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨257, true, (3977/25000)⟩, ⟨56, true, (15379/100000)⟩, ⟨367, true, (143227/1000000)⟩, ⟨259, true, (40111/250000)⟩, ⟨59, true, (9991/31250)⟩, ⟨24, true, (390749/1000000)⟩, ⟨26, true, (204749/1000000)⟩, ⟨13, true, (753/2500)⟩, ⟨47, true, (129861/1000000)⟩, ⟨234, true, (109443/1000000)⟩, ⟨347, false, (650379/1000000)⟩, ⟨157, true, (72/625)⟩, ⟨147, true, (33279/250000)⟩, ⟨146, true, (70759/500000)⟩, ⟨478, true, (71459/250000)⟩, ⟨368, true, (11909/125000)⟩, ⟨467, true, (24959/250000)⟩, ⟨16, false, (24337/40000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨127, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (133357/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 20, 24, 28, 30, 35, 36, 38, 44, 45, 46, 48, 49, 52, 53, 54, 57, 58, 59, 60, 61, 62, 64, 66, 67, 68, 69, 70, 72, 74, 75, 76, 77, 78, 79, 81, 82, 83] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 34, [0, 32, 11], ⟨125, true, (4591/12500)⟩⟩, ⟨.polynomial 14, [29, 3, 25], ⟨136, true, (329227/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [24, 35, 42, 8, 6, 5, 29], ⟨569, true, (132647/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [20, 27, 39, 40, 7, 28, 0], ⟨579, true, (133713/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [23, 17, 2, 34, 47, 9, 46], ⟨26, true, (204839/1000000)⟩⟩, ⟨.polynomial 19, [0, 45, 38], ⟨24, true, (390839/1000000)⟩⟩, ⟨.polynomial 22, [45, 41, 2], ⟨59, true, (319713/1000000)⟩⟩, ⟨.polynomial 24, [41, 32, 6, 34, 25], ⟨259, true, (32091/200000)⟩⟩]
def state22 : List Endpoint := [⟨259, true, (32091/200000)⟩, ⟨59, true, (319713/1000000)⟩, ⟨24, true, (390839/1000000)⟩, ⟨26, true, (204839/1000000)⟩, ⟨579, true, (133713/1000000)⟩, ⟨569, true, (132647/1000000)⟩, ⟨136, true, (329227/1000000)⟩, ⟨125, true, (4591/12500)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 8, [6, 47, 32, 49, 36, 9, 29], ⟨367, true, (35807/250000)⟩⟩, ⟨.polynomial 10, [16, 42, 7, 3, 47, 18, 29], ⟨36, true, (106801/500000)⟩⟩, ⟨.polynomial 35, [0, 50, 40], ⟨34, true, (199801/500000)⟩⟩, ⟨.polynomial 36, [41, 2, 27], ⟨347, true, (5251/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [34, 45, 52, 7, 5, 4, 39], ⟨569, true, (16581/125000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [30, 37, 49, 50, 6, 38, 0], ⟨579, true, (66857/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,3, false⟩, [33, 26, 42, 2, 3, 21], ⟨37, true, (31577/200000)⟩⟩, ⟨.polynomial 22, [54, 50, 1], ⟨59, true, (159857/500000)⟩⟩]
def state23 : List Endpoint := [⟨59, true, (159857/500000)⟩, ⟨37, true, (31577/200000)⟩, ⟨579, true, (66857/500000)⟩, ⟨569, true, (16581/125000)⟩, ⟨347, true, (5251/15625)⟩, ⟨34, true, (199801/500000)⟩, ⟨36, true, (106801/500000)⟩, ⟨367, true, (35807/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨59, true, (159857/500000)⟩, ⟨37, true, (31577/200000)⟩, ⟨34, true, (199801/500000)⟩, ⟨47, true, (129861/1000000)⟩, ⟨347, false, (650379/1000000)⟩, ⟨147, true, (33279/250000)⟩, ⟨478, true, (71459/250000)⟩, ⟨368, true, (11909/125000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 5, 24, 26, 28, 30, 31, 39, 41, 42, 45, 47, 55] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 37, [2, 8, 3, 7, 1, 10, 4], ⟨68, true, (98739/1000000)⟩⟩]
def state24 : List Endpoint := [⟨68, true, (98739/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def factor0 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-159857/500000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-71459/250000),[])]
def factor5 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-33279/250000),[])]
def factor6 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-98739/1000000),[])]
def factor7 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[5]),(-1,[3])]
def factor9 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation10
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation10
def factor10 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state24, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨59, true, (159857/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((159857/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (71459/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((71459/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (33279/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((33279/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (98739/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((98739/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation10.terms (by simpa [CoordinateRelation10.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation10.terms) hs (by decide +kernel) hr
    unfold factor10
    norm_num [CoordinateRelation10.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((31/251),(470329/1000000)), ((31/251),(31657/55000)), ((267687/500000),(220/251)), ((267687/500000),(220/251)), ((267687/500000),(220/251)), ((267687/500000),(220/251)), ((370523/1000000),(220/251)), ((8993/50000),(733331/1000000)), ((31/251),(513769/1000000)), ((88279/250000),(743379/1000000)), ((141323/200000),1), ((31/251),(275191/500000)), ((31/251),(51173/100000)), ((141323/200000),1)]

def box0 : Box := [((31/251),(470329/1000000)), ((31/251),(31657/55000)), ((133357/250000),(220/251)), ((267189/500000),(220/251)), ((133357/250000),(220/251)), ((133357/250000),(220/251)), ((370523/1000000),(220/251)), ((179309/1000000),(733331/1000000)), ((31/251),(513769/1000000)), ((88279/250000),(743379/1000000)), ((176319/250000),1), ((31/251),(275191/500000)), ((31/251),(51173/100000)), ((176319/250000),1)]
def cutGroup0 : List Cut := [⟨0,12,false,(51173/100000)⟩, ⟨1,10,true,(176319/250000)⟩, ⟨2,3,true,(267189/500000)⟩, ⟨3,13,true,(176319/250000)⟩, ⟨4,11,false,(275191/500000)⟩, ⟨5,9,false,(743379/1000000)⟩, ⟨6,7,true,(179309/1000000)⟩, ⟨7,8,false,(513769/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(470329/1000000)), ((31/251),(31657/55000)), ((267189/500000),(220/251)), ((267493/500000),(220/251)), ((267189/500000),(220/251)), ((267493/500000),(220/251)), ((370523/1000000),(220/251)), ((35929/200000),(733331/1000000)), ((31/251),(513769/1000000)), ((88279/250000),(743379/1000000)), ((176523/250000),1), ((31/251),(275191/500000)), ((31/251),(51173/100000)), ((176523/250000),1)]
def cutGroup1 : List Cut := [⟨8,5,true,(267189/500000)⟩, ⟨9,4,true,(267189/500000)⟩, ⟨10,2,true,(267189/500000)⟩, ⟨1,10,true,(176523/250000)⟩, ⟨2,3,true,(267493/500000)⟩, ⟨3,13,true,(176523/250000)⟩, ⟨6,7,true,(35929/200000)⟩, ⟨8,5,true,(267493/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(470329/1000000)), ((31/251),(31657/55000)), ((267493/500000),(220/251)), ((267687/500000),(220/251)), ((267687/500000),(220/251)), ((267687/500000),(220/251)), ((370523/1000000),(220/251)), ((8993/50000),(733331/1000000)), ((31/251),(513769/1000000)), ((88279/250000),(743379/1000000)), ((141323/200000),1), ((31/251),(275191/500000)), ((31/251),(51173/100000)), ((141323/200000),1)]
def cutGroup2 : List Cut := [⟨9,4,true,(267493/500000)⟩, ⟨10,2,true,(267493/500000)⟩, ⟨1,10,true,(141323/200000)⟩, ⟨2,3,true,(267687/500000)⟩, ⟨3,13,true,(141323/200000)⟩, ⟨6,7,true,(8993/50000)⟩, ⟨8,5,true,(267687/500000)⟩, ⟨9,4,true,(267687/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨10,2,true,(267687/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state24, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAQS hBEP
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
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  exact coordinate_bounds p hbox hs hstate24


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hAFP hAFQ hAEP hAQS hBEP
  exact Stage1.phaseOne_box p hc hbox hAFP hAFQ hAEP hAQS hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmpmpp
