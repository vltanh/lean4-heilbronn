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

/-! The scalar contradiction of the RE/HA route BoundsRmpmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmpmpm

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

def facts : List SFact := [Bracket.fact (8,9,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,4,2) false, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (7,2,1) false, Bracket.fact (3,7,5) false, Bracket.fact (6,2,1) false, Bracket.fact (7,8,5) true, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (2,7,5) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (3,7,5) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,8) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨5, .hull 6, .central true, .hull 3, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,4,2) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,2,1) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central true, .hull 3, .hull 4, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    apply Bracket.fact_intro (8,9,7) true
    exact p.entry_cap_outside (k := 3) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb17 := (Bracket.fact (8,9,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨16, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨125, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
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
    cap_seed hs (0,1,6) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((41580/63001))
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
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 5 2 4 1 6
def clause : Clause := [[(1,[124, 56]), (-1,[146, 25]), (-1,[126, 45]), (-1,[246, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 7 2 3 4 1
def clause : Clause := [[(-1,[234, 17]), (-1,[134, 27]), (1,[124, 37]), (-1,[123, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.supportPent (6,3,2,0,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C15

namespace C16
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C16

namespace C17
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨3,2,4,1,6⟩
def clause : Clause := [[(-1,[234, 136]), (-1,[123, 346]), (1,[236, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨1,2,3,6,7⟩
def clause : Clause := [[(-1,[123, 167]), (-1,[126, 137]), (1,[127, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 6 0 2 5 7
def clause : Clause := [[(-1,[25, 167]), (1,[257, 16]), (-1,[57, 126]), (-1,[27, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨1,0,3,6,7⟩
def clause : Clause := [[(-1,[13, 167]), (-1,[16, 137]), (1,[17, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 8 2 3 4 7
def clause : Clause := [[(-1,[234, 678]), (1,[347, 268]), (-1,[247, 368]), (-1,[237, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,3,2,0,1) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C15.terms (by simpa [C15.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C16.terms (by simpa [C16.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [1, 28, 19], ⟨136, false, (138099/200000)⟩⟩, ⟨.polynomial 0, [2, 29, 26], ⟨146, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [57, 47, 54, 51, 13], ⟨13, true, (11851/125000)⟩⟩, ⟨.polynomial 2, [58, 32, 0, 41, 13], ⟨123, true, (27103/250000)⟩⟩, ⟨.polynomial 3, [39, 32, 38, 33, 8], ⟨146, true, (157597/1000000)⟩⟩, ⟨.polynomial 4, [34, 18, 29, 0, 4], ⟨147, true, (57349/500000)⟩⟩, ⟨.polynomial 5, [40, 31, 38, 34, 4], ⟨236, true, (102863/1000000)⟩⟩, ⟨.polynomial 6, [2, 60, 39, 55, 41, 52, 9], ⟨56, true, (21927/200000)⟩⟩]
def state0 : List Endpoint := [⟨56, true, (21927/200000)⟩, ⟨236, true, (102863/1000000)⟩, ⟨147, true, (57349/500000)⟩, ⟨146, true, (157597/1000000)⟩, ⟨123, true, (27103/250000)⟩, ⟨13, true, (11851/125000)⟩, ⟨146, false, (100899/200000)⟩, ⟨136, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [33, 52, 21, 57, 32, 0, 14], ⟨367, true, (14321/125000)⟩⟩, ⟨.polynomial 8, [47, 51, 38, 59, 5, 55, 11], ⟨37, true, (57371/500000)⟩⟩, ⟨.polynomial 9, [40, 52, 32, 0, 39, 54, 10], ⟨47, true, (102909/1000000)⟩⟩, ⟨.polynomial 10, [47, 36, 32, 7, 45, 37, 12], ⟨256, true, (107679/1000000)⟩⟩, ⟨.polynomial 11, [5, 46, 40], ⟨234, true, (288863/1000000)⟩⟩, ⟨.polynomial 12, [41, 4, 31], ⟨347, true, (37571/125000)⟩⟩, ⟨.polynomial 13, [38, 5, 27], ⟨136, true, (37571/125000)⟩⟩, ⟨.polynomial 14, [0, 20], ⟨36, true, (3333/31250)⟩⟩]
def state1 : List Endpoint := [⟨36, true, (3333/31250)⟩, ⟨136, true, (37571/125000)⟩, ⟨347, true, (37571/125000)⟩, ⟨234, true, (288863/1000000)⟩, ⟨256, true, (107679/1000000)⟩, ⟨47, true, (102909/1000000)⟩, ⟨37, true, (57371/500000)⟩, ⟨367, true, (14321/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [3], ⟨123, true, (288863/1000000)⟩⟩, ⟨.polynomial 16, [62], ⟨13, true, (279/1000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,1, false⟩, [28, 46, 65, 2, 27, 26], ⟨16, false, (659251/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [26, 36, 59, 66, 74, 6, 56], ⟨236, true, (11719/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,9, false⟩, [27, 37, 60, 67, 63, 40, 34], ⟨569, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [27, 37, 63, 65, 75, 57, 56], ⟨247, true, (39567/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [28, 38, 64, 66, 73, 10, 54], ⟨267, true, (121277/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [4, 36, 64, 65, 71, 45, 44], ⟨457, true, (106849/1000000)⟩⟩]
def state2 : List Endpoint := [⟨457, true, (106849/1000000)⟩, ⟨267, true, (121277/1000000)⟩, ⟨247, true, (39567/200000)⟩, ⟨569, true, (28993/250000)⟩, ⟨236, true, (11719/100000)⟩, ⟨16, false, (659251/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (288863/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [5, 37, 65, 66, 67, 39, 3], ⟨579, true, (122479/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [29, 53, 59, 5, 78, 74, 73], ⟨56, true, (39567/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, false⟩, [30, 54, 60, 6, 29, 28], ⟨126, false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [31, 55, 61, 7, 10, 28], ⟨136, false, (23551/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [32, 56, 62, 8, 61, 54, 50], ⟨156, true, (93909/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [30, 24, 14, 57, 84, 83, 81], ⟨26, true, (23241/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [31, 25, 15, 58, 17, 13], ⟨236, true, (64853/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [32, 25, 55, 17, 86, 85, 83], ⟨27, true, (5009/50000)⟩⟩]
def state3 : List Endpoint := [⟨27, true, (5009/50000)⟩, ⟨236, true, (64853/500000)⟩, ⟨26, true, (23241/200000)⟩, ⟨156, true, (93909/500000)⟩, ⟨136, false, (23551/40000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨56, true, (39567/200000)⟩, ⟨579, true, (122479/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨27, true, (5009/50000)⟩, ⟨236, true, (64853/500000)⟩, ⟨26, true, (23241/200000)⟩, ⟨156, true, (93909/500000)⟩, ⟨136, false, (23551/40000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨56, true, (39567/200000)⟩, ⟨579, true, (122479/1000000)⟩, ⟨457, true, (106849/1000000)⟩, ⟨267, true, (121277/1000000)⟩, ⟨247, true, (39567/200000)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (288863/1000000)⟩, ⟨136, true, (37571/125000)⟩, ⟨47, true, (102909/1000000)⟩, ⟨367, true, (14321/125000)⟩, ⟨146, true, (157597/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨127, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 17, 21, 23, 27, 32, 33, 34, 36, 38, 40, 41, 44, 45, 47, 49, 52, 53, 54, 55, 56, 58, 59, 60, 61, 63, 66, 68, 71, 74, 76, 79, 80, 81, 84, 85, 86, 87] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [4, 25, 15, 32, 36, 16], ⟨147, true, (67257/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [5, 26, 16, 33, 34, 4], ⟨157, true, (19341/200000)⟩⟩, ⟨.polynomial 17, [44, 43, 0], ⟨15, true, (56541/200000)⟩⟩, ⟨.polynomial 18, [45, 43, 10], ⟨59, true, (308479/1000000)⟩⟩, ⟨.polynomial 19, [5, 42, 39], ⟨234, true, (157853/500000)⟩⟩, ⟨.polynomial 20, [15, 42, 4], ⟨124, true, (425349/1000000)⟩⟩, ⟨.polynomial 21, [43, 15, 31], ⟨126, true, (307277/1000000)⟩⟩, ⟨.polynomial 22, [2, 20, 19, 42, 25], ⟨236, true, (138911/1000000)⟩⟩]
def state4 : List Endpoint := [⟨236, true, (138911/1000000)⟩, ⟨126, true, (307277/1000000)⟩, ⟨124, true, (425349/1000000)⟩, ⟨234, true, (157853/500000)⟩, ⟨59, true, (308479/1000000)⟩, ⟨15, true, (56541/200000)⟩, ⟨157, true, (19341/200000)⟩, ⟨147, true, (67257/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 3, [2, 43, 46, 44, 28], ⟨146, true, (4929/31250)⟩⟩, ⟨.polynomial 23, [21, 34, 2, 41, 13], ⟨127, true, (94163/1000000)⟩⟩, ⟨.polynomial 4, [46, 35, 42, 1, 14], ⟨147, true, (67267/500000)⟩⟩, ⟨.polynomial 7, [24, 53, 36, 56, 43, 17, 32], ⟨367, true, (26007/200000)⟩⟩, ⟨.polynomial 8, [7, 53, 48, 12, 24, 26, 31], ⟨37, true, (73367/500000)⟩⟩, ⟨.polynomial 24, [57, 45, 21, 24, 55, 49, 30], ⟨47, true, (24939/200000)⟩⟩, ⟨.polynomial 10, [53, 27, 43, 26, 52, 47, 32], ⟨256, true, (130779/1000000)⟩⟩, ⟨.polynomial 25, [62, 4, 57, 9, 15, 45, 37], ⟨257, true, (12209/125000)⟩⟩]
def state5 : List Endpoint := [⟨257, true, (12209/125000)⟩, ⟨256, true, (130779/1000000)⟩, ⟨47, true, (24939/200000)⟩, ⟨37, true, (73367/500000)⟩, ⟨367, true, (26007/200000)⟩, ⟨147, true, (67267/500000)⟩, ⟨127, true, (94163/1000000)⟩, ⟨146, true, (4929/31250)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 11, [8, 54, 51], ⟨234, true, (324911/1000000)⟩⟩, ⟨.polynomial 26, [27, 7, 6], ⟨124, true, (106633/250000)⟩⟩, ⟨.polynomial 27, [2, 8, 16], ⟨125, true, (14427/50000)⟩⟩, ⟨.polynomial 28, [9, 28, 44], ⟨126, true, (7711/25000)⟩⟩, ⟨.polynomial 13, [52, 8, 45], ⟨136, true, (63207/200000)⟩⟩, ⟨.polynomial 15, [4], ⟨123, true, (324911/1000000)⟩⟩, ⟨.polynomial 16, [19], ⟨13, true, (56541/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [45, 12, 64, 9, 19, 51, 49], ⟨579, true, (65749/500000)⟩⟩]
def state6 : List Endpoint := [⟨579, true, (65749/500000)⟩, ⟨13, true, (56541/200000)⟩, ⟨123, true, (324911/1000000)⟩, ⟨136, true, (63207/200000)⟩, ⟨126, true, (7711/25000)⟩, ⟨125, true, (14427/50000)⟩, ⟨124, true, (106633/250000)⟩, ⟨234, true, (324911/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [45, 22, 65, 66, 72, 63, 6], ⟨247, true, (198133/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [46, 23, 66, 67, 27, 10, 5], ⟨267, true, (72673/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [46, 61, 64, 18, 26, 13, 12], ⟨67, true, (111899/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [47, 62, 65, 19, 5, 45], ⟨136, false, (116739/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [48, 63, 66, 20, 10, 64], ⟨146, true, (31579/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [49, 64, 67, 21, 10, 62, 59], ⟨156, true, (189163/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [35, 55, 4, 20, 69, 60, 59], ⟨457, true, (107847/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [49, 2, 10, 66, 80, 79, 77], ⟨26, true, (117399/1000000)⟩⟩]
def state7 : List Endpoint := [⟨26, true, (117399/1000000)⟩, ⟨457, true, (107847/1000000)⟩, ⟨156, true, (189163/1000000)⟩, ⟨146, true, (31579/200000)⟩, ⟨136, false, (116739/200000)⟩, ⟨67, true, (111899/1000000)⟩, ⟨267, true, (72673/500000)⟩, ⟨247, true, (198133/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,1, false⟩, [50, 3, 11, 67, 55, 54], ⟨16, false, (32817/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [51, 4, 12, 68, 16, 11], ⟨236, true, (75813/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [6, 59, 22, 66, 12, 14], ⟨127, true, (100911/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [7, 60, 23, 67, 71, 6], ⟨147, true, (33933/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [8, 61, 24, 68, 69, 6], ⟨157, true, (97761/1000000)⟩⟩, ⟨.polynomial 17, [79, 78, 0], ⟨15, true, (283761/1000000)⟩⟩, ⟨.polynomial 18, [80, 78, 14], ⟨59, true, (158749/500000)⟩⟩, ⟨.polynomial 29, [80, 12, 64], ⟨16, true, (297899/1000000)⟩⟩]
def state8 : List Endpoint := [⟨16, true, (297899/1000000)⟩, ⟨59, true, (158749/500000)⟩, ⟨15, true, (283761/1000000)⟩, ⟨157, true, (97761/1000000)⟩, ⟨147, true, (33933/250000)⟩, ⟨127, true, (100911/1000000)⟩, ⟨236, true, (75813/500000)⟩, ⟨16, false, (32817/50000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨16, true, (297899/1000000)⟩, ⟨59, true, (158749/500000)⟩, ⟨15, true, (283761/1000000)⟩, ⟨157, true, (97761/1000000)⟩, ⟨147, true, (33933/250000)⟩, ⟨127, true, (100911/1000000)⟩, ⟨236, true, (75813/500000)⟩, ⟨16, false, (32817/50000)⟩, ⟨26, true, (117399/1000000)⟩, ⟨457, true, (107847/1000000)⟩, ⟨156, true, (189163/1000000)⟩, ⟨136, false, (116739/200000)⟩, ⟨267, true, (72673/500000)⟩, ⟨247, true, (198133/1000000)⟩, ⟨13, true, (56541/200000)⟩, ⟨123, true, (324911/1000000)⟩, ⟨136, true, (63207/200000)⟩, ⟨47, true, (24939/200000)⟩, ⟨27, true, (5009/50000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨56, true, (39567/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 17, 18, 19, 26, 40, 45, 46, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 19, [6, 41, 39], ⟨234, true, (168813/500000)⟩⟩, ⟨.polynomial 20, [14, 6, 5], ⟨124, true, (54347/125000)⟩⟩, ⟨.polynomial 21, [7, 14, 31], ⟨126, true, (339257/1000000)⟩⟩, ⟨.polynomial 22, [2, 19, 18, 42, 25], ⟨236, true, (156211/1000000)⟩⟩, ⟨.polynomial 3, [2, 43, 45, 44, 28], ⟨146, true, (159057/1000000)⟩⟩, ⟨.polynomial 23, [20, 34, 2, 41, 16], ⟨127, true, (105821/1000000)⟩⟩, ⟨.polynomial 4, [46, 35, 42, 1, 17], ⟨147, true, (135917/1000000)⟩⟩, ⟨.polynomial 7, [23, 52, 36, 55, 43, 27, 32], ⟨367, true, (26443/200000)⟩⟩]
def state9 : List Endpoint := [⟨367, true, (26443/200000)⟩, ⟨147, true, (135917/1000000)⟩, ⟨127, true, (105821/1000000)⟩, ⟨146, true, (159057/1000000)⟩, ⟨236, true, (156211/1000000)⟩, ⟨126, true, (339257/1000000)⟩, ⟨124, true, (54347/125000)⟩, ⟨234, true, (168813/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 8, [7, 52, 48, 26, 23, 25, 31], ⟨37, true, (20171/125000)⟩⟩, ⟨.polynomial 24, [56, 45, 18, 23, 54, 49, 30], ⟨47, true, (125469/1000000)⟩⟩, ⟨.polynomial 10, [52, 26, 43, 25, 51, 47, 32], ⟨256, true, (137439/1000000)⟩⟩, ⟨.polynomial 30, [61, 40, 56, 8, 29, 21, 18], ⟨257, true, (99709/1000000)⟩⟩, ⟨.polynomial 11, [8, 53, 51], ⟨234, true, (342211/1000000)⟩⟩, ⟨.polynomial 26, [26, 7, 6], ⟨124, true, (439871/1000000)⟩⟩, ⟨.polynomial 27, [2, 8, 17], ⟨125, true, (303291/1000000)⟩⟩, ⟨.polynomial 28, [9, 27, 44], ⟨126, true, (344167/1000000)⟩⟩]
def state10 : List Endpoint := [⟨126, true, (344167/1000000)⟩, ⟨125, true, (303291/1000000)⟩, ⟨124, true, (439871/1000000)⟩, ⟨234, true, (342211/1000000)⟩, ⟨257, true, (99709/1000000)⟩, ⟨256, true, (137439/1000000)⟩, ⟨47, true, (125469/1000000)⟩, ⟨37, true, (20171/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 13, [52, 8, 45], ⟨136, true, (63643/200000)⟩⟩, ⟨.polynomial 15, [4], ⟨123, true, (342211/1000000)⟩⟩, ⟨.polynomial 16, [20], ⟨13, true, (283761/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [45, 12, 63, 9, 20, 51, 49], ⟨579, true, (66761/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [45, 23, 64, 65, 71, 62, 6], ⟨247, true, (50003/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [46, 24, 65, 66, 29, 10, 5], ⟨267, true, (152177/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [46, 61, 63, 18, 40, 13, 12], ⟨67, true, (114787/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [47, 62, 64, 19, 5, 45], ⟨136, false, (581257/1000000)⟩⟩]
def state11 : List Endpoint := [⟨136, false, (581257/1000000)⟩, ⟨67, true, (114787/1000000)⟩, ⟨267, true, (152177/1000000)⟩, ⟨247, true, (50003/250000)⟩, ⟨579, true, (66761/500000)⟩, ⟨13, true, (283761/1000000)⟩, ⟨123, true, (342211/1000000)⟩, ⟨136, true, (63643/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [48, 63, 65, 20, 10, 64], ⟨146, true, (6391/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [49, 64, 66, 21, 10, 62, 59], ⟨156, true, (191241/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [45, 55, 4, 20, 68, 60, 59], ⟨457, true, (13517/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [49, 2, 10, 66, 79, 78, 76], ⟨26, true, (1837/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,1, false⟩, [50, 3, 11, 67, 55, 54], ⟨16, false, (656141/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [51, 4, 12, 68, 16, 11], ⟨236, true, (160551/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [6, 59, 22, 66, 11, 30], ⟨17, true, (11633/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [7, 60, 23, 67, 13, 15], ⟨127, true, (109819/1000000)⟩⟩]
def state12 : List Endpoint := [⟨127, true, (109819/1000000)⟩, ⟨17, true, (11633/125000)⟩, ⟨236, true, (160551/1000000)⟩, ⟨16, false, (656141/1000000)⟩, ⟨26, true, (1837/15625)⟩, ⟨457, true, (13517/125000)⟩, ⟨156, true, (191241/1000000)⟩, ⟨146, true, (6391/40000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨127, true, (109819/1000000)⟩, ⟨17, true, (11633/125000)⟩, ⟨236, true, (160551/1000000)⟩, ⟨16, false, (656141/1000000)⟩, ⟨26, true, (1837/15625)⟩, ⟨457, true, (13517/125000)⟩, ⟨156, true, (191241/1000000)⟩, ⟨146, true, (6391/40000)⟩, ⟨136, false, (581257/1000000)⟩, ⟨67, true, (114787/1000000)⟩, ⟨267, true, (152177/1000000)⟩, ⟨247, true, (50003/250000)⟩, ⟨579, true, (66761/500000)⟩, ⟨13, true, (283761/1000000)⟩, ⟨123, true, (342211/1000000)⟩, ⟨136, true, (63643/200000)⟩, ⟨47, true, (125469/1000000)⟩, ⟨367, true, (26443/200000)⟩, ⟨27, true, (5009/50000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨56, true, (39567/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 22, 24, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [8, 29, 17, 36, 40, 7], ⟨147, true, (68301/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [9, 30, 18, 37, 38, 7], ⟨157, true, (12313/125000)⟩⟩, ⟨.polynomial 18, [46, 45, 14], ⟨59, true, (159761/500000)⟩⟩, ⟨.polynomial 29, [4, 12, 32], ⟨16, true, (300851/1000000)⟩⟩, ⟨.polynomial 19, [6, 45, 43], ⟨234, true, (346551/1000000)⟩⟩, ⟨.polynomial 20, [16, 5, 4], ⟨124, true, (446433/1000000)⟩⟩, ⟨.polynomial 21, [6, 16, 35], ⟨126, true, (88749/250000)⟩⟩, ⟨.polynomial 22, [2, 22, 21, 46, 29], ⟨236, true, (162127/1000000)⟩⟩]
def state13 : List Endpoint := [⟨236, true, (162127/1000000)⟩, ⟨126, true, (88749/250000)⟩, ⟨124, true, (446433/1000000)⟩, ⟨234, true, (346551/1000000)⟩, ⟨16, true, (300851/1000000)⟩, ⟨59, true, (159761/500000)⟩, ⟨157, true, (12313/125000)⟩, ⟨147, true, (68301/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 3, [2, 47, 49, 48, 32], ⟨146, true, (160699/1000000)⟩⟩, ⟨.polynomial 31, [22, 38, 5, 45, 17], ⟨17, true, (2923/31250)⟩⟩, ⟨.polynomial 23, [24, 39, 3, 46, 18], ⟨127, true, (111551/1000000)⟩⟩, ⟨.polynomial 4, [51, 40, 47, 2, 19], ⟨147, true, (547/4000)⟩⟩, ⟨.polynomial 7, [27, 56, 41, 59, 48, 32, 37], ⟨367, true, (66261/500000)⟩⟩, ⟨.polynomial 8, [8, 3, 53, 31, 27, 29, 36], ⟨37, true, (165291/1000000)⟩⟩, ⟨.polynomial 24, [60, 50, 19, 27, 58, 54, 35], ⟨47, true, (31423/250000)⟩⟩, ⟨.polynomial 10, [57, 30, 48, 29, 56, 52, 37], ⟨256, true, (69837/500000)⟩⟩]
def state14 : List Endpoint := [⟨256, true, (69837/500000)⟩, ⟨47, true, (31423/250000)⟩, ⟨37, true, (165291/1000000)⟩, ⟨367, true, (66261/500000)⟩, ⟨147, true, (547/4000)⟩, ⟨127, true, (111551/1000000)⟩, ⟨17, true, (2923/31250)⟩, ⟨146, true, (160699/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 30, [65, 45, 60, 9, 34, 22, 19], ⟨257, true, (6393/62500)⟩⟩, ⟨.polynomial 32, [61, 7, 15], ⟨15, true, (3563/12500)⟩⟩, ⟨.polynomial 33, [8, 27, 47], ⟨16, true, (301323/1000000)⟩⟩, ⟨.polynomial 11, [11, 60, 58], ⟨234, true, (348127/1000000)⟩⟩, ⟨.polynomial 26, [31, 9, 8], ⟨124, true, (448313/1000000)⟩⟩, ⟨.polynomial 27, [4, 10, 19], ⟨125, true, (312343/1000000)⟩⟩, ⟨.polynomial 28, [11, 32, 51], ⟨126, true, (44591/125000)⟩⟩, ⟨.polynomial 13, [59, 10, 52], ⟨136, true, (159261/500000)⟩⟩]
def state15 : List Endpoint := [⟨136, true, (159261/500000)⟩, ⟨126, true, (44591/125000)⟩, ⟨125, true, (312343/1000000)⟩, ⟨124, true, (448313/1000000)⟩, ⟨234, true, (348127/1000000)⟩, ⟨16, true, (301323/1000000)⟩, ⟨15, true, (3563/12500)⟩, ⟨257, true, (6393/62500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 15, [4], ⟨123, true, (348127/1000000)⟩⟩, ⟨.polynomial 16, [7], ⟨13, true, (3563/12500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [52, 14, 16, 11, 23, 58, 56], ⟨579, true, (67069/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [52, 25, 17, 71, 77, 69, 6], ⟨247, true, (100601/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [53, 26, 18, 72, 32, 12, 5], ⟨267, true, (154401/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [53, 68, 70, 21, 47, 15, 14], ⟨67, true, (115621/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [54, 69, 71, 22, 5, 52], ⟨136, false, (72553/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [55, 70, 72, 23, 10, 71], ⟨146, true, (40241/250000)⟩⟩]
def state16 : List Endpoint := [⟨146, true, (40241/250000)⟩, ⟨136, false, (72553/125000)⟩, ⟨67, true, (115621/1000000)⟩, ⟨267, true, (154401/1000000)⟩, ⟨247, true, (100601/500000)⟩, ⟨579, true, (67069/500000)⟩, ⟨13, true, (3563/12500)⟩, ⟨123, true, (348127/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨146, true, (40241/250000)⟩, ⟨136, false, (72553/125000)⟩, ⟨67, true, (115621/1000000)⟩, ⟨267, true, (154401/1000000)⟩, ⟨247, true, (100601/500000)⟩, ⟨579, true, (67069/500000)⟩, ⟨13, true, (3563/12500)⟩, ⟨123, true, (348127/1000000)⟩, ⟨136, true, (159261/500000)⟩, ⟨126, true, (44591/125000)⟩, ⟨125, true, (312343/1000000)⟩, ⟨234, true, (348127/1000000)⟩, ⟨16, true, (301323/1000000)⟩, ⟨47, true, (31423/250000)⟩, ⟨367, true, (66261/500000)⟩, ⟨127, true, (111551/1000000)⟩, ⟨236, true, (162127/1000000)⟩, ⟨27, true, (5009/50000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨56, true, (39567/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 17, 19, 21, 24, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [23, 38, 40, 16, 10, 36, 33], ⟨156, true, (192517/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [19, 29, 4, 16, 42, 34, 33], ⟨457, true, (10823/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [23, 2, 10, 40, 52, 51, 49], ⟨26, true, (117591/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,1, false⟩, [24, 3, 11, 41, 29, 28], ⟨16, false, (328007/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [25, 4, 12, 42, 15, 11], ⟨236, true, (20431/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [6, 33, 19, 40, 11, 17], ⟨17, true, (93951/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [7, 34, 20, 41, 13, 15], ⟨127, true, (112937/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [8, 35, 21, 42, 46, 7], ⟨147, true, (34247/250000)⟩⟩]
def state17 : List Endpoint := [⟨147, true, (34247/250000)⟩, ⟨127, true, (112937/1000000)⟩, ⟨17, true, (93951/1000000)⟩, ⟨236, true, (20431/125000)⟩, ⟨16, false, (328007/500000)⟩, ⟨26, true, (117591/1000000)⟩, ⟨457, true, (10823/100000)⟩, ⟨156, true, (192517/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [9, 36, 22, 43, 44, 7], ⟨157, true, (1977/20000)⟩⟩, ⟨.polynomial 18, [52, 51, 14], ⟨59, true, (160069/500000)⟩⟩, ⟨.polynomial 29, [4, 12, 38], ⟨16, true, (75643/250000)⟩⟩, ⟨.polynomial 19, [6, 51, 49], ⟨234, true, (43681/125000)⟩⟩, ⟨.polynomial 20, [16, 5, 4], ⟨124, true, (451127/1000000)⟩⟩, ⟨.polynomial 21, [6, 16, 41], ⟨126, true, (180169/500000)⟩⟩, ⟨.polynomial 22, [2, 22, 21, 52, 35], ⟨236, true, (20491/125000)⟩⟩, ⟨.polynomial 3, [2, 53, 55, 54, 38], ⟨146, true, (161361/1000000)⟩⟩]
def state18 : List Endpoint := [⟨146, true, (161361/1000000)⟩, ⟨236, true, (20491/125000)⟩, ⟨126, true, (180169/500000)⟩, ⟨124, true, (451127/1000000)⟩, ⟨234, true, (43681/125000)⟩, ⟨16, true, (75643/250000)⟩, ⟨59, true, (160069/500000)⟩, ⟨157, true, (1977/20000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 31, [22, 44, 5, 51, 17], ⟨17, true, (94151/1000000)⟩⟩, ⟨.polynomial 23, [24, 45, 3, 52, 18], ⟨127, true, (22703/200000)⟩⟩, ⟨.polynomial 4, [57, 46, 53, 2, 19], ⟨147, true, (34263/250000)⟩⟩, ⟨.polynomial 7, [27, 62, 47, 65, 54, 38, 43], ⟨367, true, (26513/200000)⟩⟩, ⟨.polynomial 8, [8, 3, 59, 37, 27, 33, 42], ⟨37, true, (166781/1000000)⟩⟩, ⟨.polynomial 24, [66, 56, 19, 27, 64, 60, 41], ⟨47, true, (125881/1000000)⟩⟩, ⟨.polynomial 10, [63, 30, 54, 29, 62, 58, 43], ⟨256, true, (70179/500000)⟩⟩, ⟨.polynomial 30, [71, 51, 66, 9, 40, 22, 19], ⟨257, true, (5163/50000)⟩⟩]
def state19 : List Endpoint := [⟨257, true, (5163/50000)⟩, ⟨256, true, (70179/500000)⟩, ⟨47, true, (125881/1000000)⟩, ⟨37, true, (166781/1000000)⟩, ⟨367, true, (26513/200000)⟩, ⟨147, true, (34263/250000)⟩, ⟨127, true, (22703/200000)⟩, ⟨17, true, (94151/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 32, [67, 7, 15], ⟨15, true, (286001/1000000)⟩⟩, ⟨.polynomial 33, [8, 27, 53], ⟨16, true, (75693/250000)⟩⟩, ⟨.polynomial 11, [11, 66, 64], ⟨234, true, (43741/125000)⟩⟩, ⟨.polynomial 26, [31, 9, 8], ⟨124, true, (451769/1000000)⟩⟩, ⟨.polynomial 27, [4, 10, 19], ⟨125, true, (101/320)⟩⟩, ⟨.polynomial 28, [11, 32, 57], ⟨126, true, (90229/250000)⟩⟩, ⟨.polynomial 13, [65, 10, 58], ⟨136, true, (63713/200000)⟩⟩, ⟨.polynomial 15, [4], ⟨123, true, (43741/125000)⟩⟩]
def state20 : List Endpoint := [⟨123, true, (43741/125000)⟩, ⟨136, true, (63713/200000)⟩, ⟨126, true, (90229/250000)⟩, ⟨125, true, (101/320)⟩, ⟨124, true, (451769/1000000)⟩, ⟨234, true, (43741/125000)⟩, ⟨16, true, (75693/250000)⟩, ⟨15, true, (286001/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 16, [7], ⟨13, true, (286001/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [58, 14, 16, 11, 23, 64, 62], ⟨579, true, (134341/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [58, 25, 17, 77, 83, 75, 6], ⟨247, true, (201689/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [59, 26, 18, 78, 32, 12, 5], ⟨267, true, (77563/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [59, 74, 76, 21, 53, 15, 14], ⟨67, true, (28987/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [60, 75, 77, 22, 5, 58], ⟨136, false, (58017/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [61, 76, 78, 23, 10, 77], ⟨146, true, (161451/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [62, 77, 79, 24, 10, 75, 72], ⟨156, true, (192979/1000000)⟩⟩]
def state21 : List Endpoint := [⟨156, true, (192979/1000000)⟩, ⟨146, true, (161451/1000000)⟩, ⟨136, false, (58017/100000)⟩, ⟨67, true, (28987/250000)⟩, ⟨267, true, (77563/500000)⟩, ⟨247, true, (201689/1000000)⟩, ⟨579, true, (134341/1000000)⟩, ⟨13, true, (286001/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨156, true, (192979/1000000)⟩, ⟨146, true, (161451/1000000)⟩, ⟨136, false, (58017/100000)⟩, ⟨67, true, (28987/250000)⟩, ⟨267, true, (77563/500000)⟩, ⟨247, true, (201689/1000000)⟩, ⟨579, true, (134341/1000000)⟩, ⟨13, true, (286001/1000000)⟩, ⟨123, true, (43741/125000)⟩, ⟨136, true, (63713/200000)⟩, ⟨126, true, (90229/250000)⟩, ⟨234, true, (43741/125000)⟩, ⟨16, true, (75693/250000)⟩, ⟨47, true, (125881/1000000)⟩, ⟨367, true, (26513/200000)⟩, ⟨127, true, (22703/200000)⟩, ⟨27, true, (5009/50000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨56, true, (39567/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 18, 20, 22, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [17, 27, 4, 15, 40, 32, 31], ⟨457, true, (5413/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [21, 2, 10, 38, 50, 49, 47], ⟨26, true, (23519/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,1, false⟩, [22, 3, 11, 39, 27, 26], ⟨16, false, (655963/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [23, 4, 12, 40, 14, 11], ⟨236, true, (164311/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [6, 31, 18, 38, 11, 16], ⟨17, true, (94379/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [7, 32, 19, 39, 13, 15], ⟨127, true, (56973/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [8, 33, 20, 40, 44, 7], ⟨147, true, (68563/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [9, 34, 21, 41, 42, 7], ⟨157, true, (98967/1000000)⟩⟩]
def state22 : List Endpoint := [⟨157, true, (98967/1000000)⟩, ⟨147, true, (68563/500000)⟩, ⟨127, true, (56973/500000)⟩, ⟨17, true, (94379/1000000)⟩, ⟨236, true, (164311/1000000)⟩, ⟨16, false, (655963/1000000)⟩, ⟨26, true, (23519/200000)⟩, ⟨457, true, (5413/50000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 18, [50, 49, 14], ⟨59, true, (320341/1000000)⟩⟩, ⟨.polynomial 29, [4, 12, 36], ⟨16, true, (303327/1000000)⟩⟩, ⟨.polynomial 19, [6, 49, 47], ⟨234, true, (350311/1000000)⟩⟩, ⟨.polynomial 20, [16, 5, 4], ⟨124, true, (452761/1000000)⟩⟩, ⟨.polynomial 21, [6, 16, 39], ⟨126, true, (45259/125000)⟩⟩, ⟨.polynomial 22, [2, 22, 21, 50, 33], ⟨236, true, (3289/20000)⟩⟩, ⟨.polynomial 3, [2, 51, 53, 52, 36], ⟨146, true, (161591/1000000)⟩⟩, ⟨.polynomial 31, [22, 42, 5, 49, 17], ⟨17, true, (23617/250000)⟩⟩]
def state23 : List Endpoint := [⟨17, true, (23617/250000)⟩, ⟨146, true, (161591/1000000)⟩, ⟨236, true, (3289/20000)⟩, ⟨126, true, (45259/125000)⟩, ⟨124, true, (452761/1000000)⟩, ⟨234, true, (350311/1000000)⟩, ⟨16, true, (303327/1000000)⟩, ⟨59, true, (320341/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 23, [24, 43, 3, 50, 18], ⟨127, true, (28533/250000)⟩⟩, ⟨.polynomial 4, [55, 44, 51, 2, 19], ⟨147, true, (137149/1000000)⟩⟩, ⟨.polynomial 7, [27, 60, 45, 63, 52, 36, 41], ⟨367, true, (132571/1000000)⟩⟩, ⟨.polynomial 8, [8, 3, 57, 35, 27, 32, 40], ⟨37, true, (83667/500000)⟩⟩, ⟨.polynomial 24, [64, 54, 19, 27, 62, 58, 39], ⟨47, true, (126009/1000000)⟩⟩, ⟨.polynomial 10, [61, 30, 52, 29, 60, 56, 41], ⟨256, true, (140557/1000000)⟩⟩, ⟨.polynomial 30, [69, 49, 64, 9, 38, 22, 19], ⟨257, true, (3237/31250)⟩⟩, ⟨.polynomial 32, [65, 7, 15], ⟨15, true, (57287/200000)⟩⟩]
def state24 : List Endpoint := [⟨15, true, (57287/200000)⟩, ⟨257, true, (3237/31250)⟩, ⟨256, true, (140557/1000000)⟩, ⟨47, true, (126009/1000000)⟩, ⟨37, true, (83667/500000)⟩, ⟨367, true, (132571/1000000)⟩, ⟨147, true, (137149/1000000)⟩, ⟨127, true, (28533/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 33, [8, 27, 51], ⟨16, true, (37927/125000)⟩⟩, ⟨.polynomial 11, [11, 64, 62], ⟨234, true, (7009/20000)⟩⟩, ⟨.polynomial 26, [31, 9, 8], ⟨124, true, (45297/100000)⟩⟩, ⟨.polynomial 27, [4, 10, 19], ⟨125, true, (316683/1000000)⟩⟩, ⟨.polynomial 28, [11, 32, 55], ⟨126, true, (181129/500000)⟩⟩, ⟨.polynomial 13, [63, 10, 56], ⟨136, true, (318571/1000000)⟩⟩, ⟨.polynomial 15, [4], ⟨123, true, (7009/20000)⟩⟩, ⟨.polynomial 16, [7], ⟨13, true, (57287/200000)⟩⟩]
def state25 : List Endpoint := [⟨13, true, (57287/200000)⟩, ⟨123, true, (7009/20000)⟩, ⟨136, true, (318571/1000000)⟩, ⟨126, true, (181129/500000)⟩, ⟨125, true, (316683/1000000)⟩, ⟨124, true, (45297/100000)⟩, ⟨234, true, (7009/20000)⟩, ⟨16, true, (37927/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [56, 14, 16, 11, 23, 62, 60], ⟨579, true, (134407/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [56, 25, 17, 75, 81, 73, 6], ⟨247, true, (100929/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [57, 26, 18, 76, 32, 12, 5], ⟨267, true, (155357/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [57, 72, 74, 21, 51, 15, 14], ⟨67, true, (58039/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [58, 73, 75, 22, 5, 56], ⟨136, false, (9064/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [59, 74, 76, 23, 10, 75], ⟨146, true, (161621/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [60, 75, 77, 24, 10, 73, 70], ⟨156, true, (24141/125000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [56, 66, 4, 22, 79, 71, 70], ⟨457, true, (10827/100000)⟩⟩]
def state26 : List Endpoint := [⟨457, true, (10827/100000)⟩, ⟨156, true, (24141/125000)⟩, ⟨146, true, (161621/1000000)⟩, ⟨136, false, (9064/15625)⟩, ⟨67, true, (58039/500000)⟩, ⟨267, true, (155357/1000000)⟩, ⟨247, true, (100929/500000)⟩, ⟨579, true, (134407/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨457, true, (10827/100000)⟩, ⟨156, true, (24141/125000)⟩, ⟨146, true, (161621/1000000)⟩, ⟨136, false, (9064/15625)⟩, ⟨67, true, (58039/500000)⟩, ⟨267, true, (155357/1000000)⟩, ⟨247, true, (100929/500000)⟩, ⟨579, true, (134407/1000000)⟩, ⟨13, true, (57287/200000)⟩, ⟨123, true, (7009/20000)⟩, ⟨136, true, (318571/1000000)⟩, ⟨126, true, (181129/500000)⟩, ⟨234, true, (7009/20000)⟩, ⟨16, true, (37927/125000)⟩, ⟨47, true, (126009/1000000)⟩, ⟨367, true, (132571/1000000)⟩, ⟨26, true, (23519/200000)⟩, ⟨27, true, (5009/50000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨56, true, (39567/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 19, 21, 38, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,1, false⟩, [21, 2, 10, 38, 26, 25], ⟨16, false, (131189/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [22, 3, 11, 39, 13, 10], ⟨236, true, (164559/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [5, 30, 17, 37, 10, 15], ⟨17, true, (94563/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [6, 31, 18, 38, 12, 14], ⟨127, true, (5713/50000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [7, 32, 19, 39, 43, 6], ⟨147, true, (137171/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [8, 33, 20, 40, 41, 6], ⟨157, true, (99003/1000000)⟩⟩, ⟨.polynomial 18, [49, 48, 13], ⟨59, true, (320407/1000000)⟩⟩, ⟨.polynomial 29, [4, 11, 35], ⟨16, true, (303641/1000000)⟩⟩]
def state27 : List Endpoint := [⟨16, true, (303641/1000000)⟩, ⟨59, true, (320407/1000000)⟩, ⟨157, true, (99003/1000000)⟩, ⟨147, true, (137171/1000000)⟩, ⟨127, true, (5713/50000)⟩, ⟨17, true, (94563/1000000)⟩, ⟨236, true, (164559/1000000)⟩, ⟨16, false, (131189/200000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 19, [6, 48, 46], ⟨234, true, (350559/1000000)⟩⟩, ⟨.polynomial 20, [15, 5, 4], ⟨124, true, (453289/1000000)⟩⟩, ⟨.polynomial 21, [6, 15, 38], ⟨126, true, (362617/1000000)⟩⟩, ⟨.polynomial 22, [2, 21, 20, 49, 32], ⟨236, true, (82299/500000)⟩⟩, ⟨.polynomial 3, [2, 50, 52, 51, 35], ⟨146, true, (80833/500000)⟩⟩, ⟨.polynomial 31, [21, 41, 5, 48, 16], ⟨17, true, (94599/1000000)⟩⟩, ⟨.polynomial 23, [23, 42, 3, 49, 17], ⟨127, true, (114317/1000000)⟩⟩, ⟨.polynomial 4, [54, 43, 50, 2, 18], ⟨147, true, (68589/500000)⟩⟩]
def state28 : List Endpoint := [⟨147, true, (68589/500000)⟩, ⟨127, true, (114317/1000000)⟩, ⟨17, true, (94599/1000000)⟩, ⟨146, true, (80833/500000)⟩, ⟨236, true, (82299/500000)⟩, ⟨126, true, (362617/1000000)⟩, ⟨124, true, (453289/1000000)⟩, ⟨234, true, (350559/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 7, [26, 59, 44, 62, 51, 35, 40], ⟨367, true, (33143/250000)⟩⟩, ⟨.polynomial 8, [8, 3, 56, 34, 26, 31, 39], ⟨37, true, (167539/1000000)⟩⟩, ⟨.polynomial 24, [63, 53, 18, 26, 61, 57, 38], ⟨47, true, (63033/500000)⟩⟩, ⟨.polynomial 10, [60, 29, 51, 28, 59, 55, 40], ⟨256, true, (70307/500000)⟩⟩, ⟨.polynomial 30, [67, 48, 63, 9, 37, 21, 19], ⟨257, true, (103687/1000000)⟩⟩, ⟨.polynomial 32, [64, 7, 15], ⟨15, true, (143301/500000)⟩⟩, ⟨.polynomial 33, [8, 26, 50], ⟨16, true, (303677/1000000)⟩⟩, ⟨.polynomial 11, [11, 63, 61], ⟨234, true, (175299/500000)⟩⟩]
def state29 : List Endpoint := [⟨234, true, (175299/500000)⟩, ⟨16, true, (303677/1000000)⟩, ⟨15, true, (143301/500000)⟩, ⟨257, true, (103687/1000000)⟩, ⟨256, true, (70307/500000)⟩, ⟨47, true, (63033/500000)⟩, ⟨37, true, (167539/1000000)⟩, ⟨367, true, (33143/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 26, [30, 9, 8], ⟨124, true, (453353/1000000)⟩⟩, ⟨.polynomial 27, [4, 10, 19], ⟨125, true, (317007/1000000)⟩⟩, ⟨.polynomial 28, [11, 31, 54], ⟨126, true, (181337/500000)⟩⟩, ⟨.polynomial 13, [62, 10, 55], ⟨136, true, (79643/250000)⟩⟩, ⟨.polynomial 15, [4], ⟨123, true, (175299/500000)⟩⟩, ⟨.polynomial 16, [7], ⟨13, true, (143301/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [55, 14, 16, 11, 23, 61, 59], ⟨579, true, (33607/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [55, 25, 17, 74, 79, 72, 6], ⟨247, true, (25239/125000)⟩⟩]
def state30 : List Endpoint := [⟨247, true, (25239/125000)⟩, ⟨579, true, (33607/250000)⟩, ⟨13, true, (143301/500000)⟩, ⟨123, true, (175299/500000)⟩, ⟨136, true, (79643/250000)⟩, ⟨126, true, (181337/500000)⟩, ⟨125, true, (317007/1000000)⟩, ⟨124, true, (453353/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨247, true, (25239/125000)⟩, ⟨579, true, (33607/250000)⟩, ⟨13, true, (143301/500000)⟩, ⟨123, true, (175299/500000)⟩, ⟨136, true, (79643/250000)⟩, ⟨126, true, (181337/500000)⟩, ⟨125, true, (317007/1000000)⟩, ⟨124, true, (453353/1000000)⟩, ⟨234, true, (175299/500000)⟩, ⟨16, true, (303677/1000000)⟩, ⟨256, true, (70307/500000)⟩, ⟨47, true, (63033/500000)⟩, ⟨37, true, (167539/1000000)⟩, ⟨367, true, (33143/250000)⟩, ⟨127, true, (114317/1000000)⟩, ⟨17, true, (94599/1000000)⟩, ⟨236, true, (82299/500000)⟩, ⟨157, true, (99003/1000000)⟩, ⟨26, true, (23519/200000)⟩, ⟨27, true, (5009/50000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 17, 18, 20, 26, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [25, 17, 15, 44, 18, 10, 5], ⟨267, true, (38857/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [25, 40, 42, 17, 20, 13, 12], ⟨67, true, (116127/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [26, 41, 43, 18, 5, 24], ⟨136, false, (23203/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [27, 42, 44, 19, 10, 43], ⟨146, true, (6467/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [28, 43, 45, 20, 10, 41, 38], ⟨156, true, (96587/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [25, 34, 4, 19, 47, 39, 38], ⟨457, true, (108273/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,1, false⟩, [28, 2, 10, 45, 33, 32], ⟨16, false, (655939/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [29, 3, 11, 46, 15, 10], ⟨236, true, (41157/250000)⟩⟩]
def state31 : List Endpoint := [⟨236, true, (41157/250000)⟩, ⟨16, false, (655939/1000000)⟩, ⟨457, true, (108273/1000000)⟩, ⟨156, true, (96587/500000)⟩, ⟨146, true, (6467/40000)⟩, ⟨136, false, (23203/40000)⟩, ⟨67, true, (116127/1000000)⟩, ⟨267, true, (38857/250000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [5, 37, 21, 44, 10, 17], ⟨17, true, (18927/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [6, 38, 22, 45, 12, 14], ⟨127, true, (57177/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [7, 39, 23, 46, 50, 6], ⟨147, true, (27437/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [8, 40, 24, 47, 48, 6], ⟨157, true, (49507/500000)⟩⟩, ⟨.polynomial 18, [56, 55, 13], ⟨59, true, (80107/250000)⟩⟩, ⟨.polynomial 29, [4, 11, 42], ⟨16, true, (151881/500000)⟩⟩, ⟨.polynomial 19, [6, 55, 53], ⟨234, true, (87657/250000)⟩⟩, ⟨.polynomial 20, [15, 5, 4], ⟨124, true, (453451/1000000)⟩⟩]
def state32 : List Endpoint := [⟨124, true, (453451/1000000)⟩, ⟨234, true, (87657/250000)⟩, ⟨16, true, (151881/500000)⟩, ⟨59, true, (80107/250000)⟩, ⟨157, true, (49507/500000)⟩, ⟨147, true, (27437/200000)⟩, ⟨127, true, (57177/500000)⟩, ⟨17, true, (18927/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 21, [6, 15, 45], ⟨126, true, (181391/500000)⟩⟩, ⟨.polynomial 22, [2, 21, 20, 56, 39], ⟨236, true, (164639/1000000)⟩⟩, ⟨.polynomial 3, [2, 57, 59, 58, 42], ⟨146, true, (20211/125000)⟩⟩, ⟨.polynomial 31, [21, 48, 5, 55, 16], ⟨17, true, (94649/1000000)⟩⟩, ⟨.polynomial 23, [23, 49, 3, 56, 17], ⟨127, true, (28593/250000)⟩⟩, ⟨.polynomial 4, [61, 50, 57, 2, 18], ⟨147, true, (137187/1000000)⟩⟩, ⟨.polynomial 8, [7, 2, 62, 41, 25, 33, 45], ⟨37, true, (16761/100000)⟩⟩, ⟨.polynomial 24, [69, 59, 17, 25, 67, 63, 44], ⟨47, true, (15761/125000)⟩⟩]
def state33 : List Endpoint := [⟨47, true, (15761/125000)⟩, ⟨37, true, (16761/100000)⟩, ⟨147, true, (137187/1000000)⟩, ⟨127, true, (28593/250000)⟩, ⟨17, true, (94649/1000000)⟩, ⟨146, true, (20211/125000)⟩, ⟨236, true, (164639/1000000)⟩, ⟨126, true, (181391/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 10, [66, 28, 57, 27, 65, 61, 46], ⟨256, true, (14063/100000)⟩⟩, ⟨.polynomial 30, [72, 54, 69, 8, 44, 20, 18], ⟨257, true, (51859/500000)⟩⟩, ⟨.polynomial 32, [70, 6, 14], ⟨15, true, (286663/1000000)⟩⟩, ⟨.polynomial 33, [7, 25, 56], ⟨16, true, (9493/31250)⟩⟩, ⟨.polynomial 11, [10, 69, 67], ⟨234, true, (350639/1000000)⟩⟩, ⟨.polynomial 26, [29, 8, 7], ⟨124, true, (453471/1000000)⟩⟩, ⟨.polynomial 27, [4, 9, 18], ⟨125, true, (19819/62500)⟩⟩, ⟨.polynomial 28, [10, 30, 60], ⟨126, true, (907/2500)⟩⟩]
def state34 : List Endpoint := [⟨126, true, (907/2500)⟩, ⟨125, true, (19819/62500)⟩, ⟨124, true, (453471/1000000)⟩, ⟨234, true, (350639/1000000)⟩, ⟨16, true, (9493/31250)⟩, ⟨15, true, (286663/1000000)⟩, ⟨257, true, (51859/500000)⟩, ⟨256, true, (14063/100000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨126, true, (907/2500)⟩, ⟨125, true, (19819/62500)⟩, ⟨124, true, (453471/1000000)⟩, ⟨234, true, (350639/1000000)⟩, ⟨16, true, (9493/31250)⟩, ⟨15, true, (286663/1000000)⟩, ⟨256, true, (14063/100000)⟩, ⟨47, true, (15761/125000)⟩, ⟨37, true, (16761/100000)⟩, ⟨147, true, (137187/1000000)⟩, ⟨127, true, (28593/250000)⟩, ⟨17, true, (94649/1000000)⟩, ⟨236, true, (164639/1000000)⟩, ⟨59, true, (80107/250000)⟩, ⟨157, true, (49507/500000)⟩, ⟨136, true, (79643/250000)⟩, ⟨367, true, (33143/250000)⟩, ⟨26, true, (23519/200000)⟩, ⟨27, true, (5009/50000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 19, 20, 36, 45, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 15, [3], ⟨123, true, (350639/1000000)⟩⟩, ⟨.polynomial 16, [6], ⟨13, true, (286663/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [27, 11, 13, 9, 15, 32, 30], ⟨579, true, (26887/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [27, 17, 14, 45, 48, 43, 5], ⟨247, true, (201929/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [28, 18, 15, 46, 21, 10, 4], ⟨267, true, (3109/20000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [28, 42, 44, 17, 23, 13, 12], ⟨67, true, (7259/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [29, 43, 45, 18, 5, 27], ⟨136, false, (58007/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [30, 44, 46, 19, 9, 45], ⟨146, true, (161691/1000000)⟩⟩]
def state35 : List Endpoint := [⟨146, true, (161691/1000000)⟩, ⟨136, false, (58007/100000)⟩, ⟨67, true, (7259/62500)⟩, ⟨267, true, (3109/20000)⟩, ⟨247, true, (201929/1000000)⟩, ⟨579, true, (26887/200000)⟩, ⟨13, true, (286663/1000000)⟩, ⟨123, true, (350639/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [31, 45, 47, 20, 9, 43, 40], ⟨156, true, (48297/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [28, 36, 4, 19, 49, 41, 40], ⟨457, true, (54137/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [31, 2, 25, 47, 13, 9], ⟨236, true, (20581/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [4, 38, 27, 45, 9, 15], ⟨17, true, (47331/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [5, 39, 28, 46, 11, 12], ⟨127, true, (57191/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [6, 40, 29, 47, 51, 5], ⟨147, true, (137189/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [7, 41, 30, 48, 49, 5], ⟨157, true, (49509/500000)⟩⟩, ⟨.polynomial 18, [57, 56, 12], ⟨59, true, (64087/200000)⟩⟩]
def state36 : List Endpoint := [⟨59, true, (64087/200000)⟩, ⟨157, true, (49509/500000)⟩, ⟨147, true, (137189/1000000)⟩, ⟨127, true, (57191/500000)⟩, ⟨17, true, (47331/500000)⟩, ⟨236, true, (20581/125000)⟩, ⟨457, true, (54137/500000)⟩, ⟨156, true, (48297/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 29, [4, 10, 43], ⟨16, true, (151903/500000)⟩⟩, ⟨.polynomial 19, [6, 56, 54], ⟨234, true, (43831/125000)⟩⟩, ⟨.polynomial 20, [14, 5, 4], ⟨124, true, (907/2000)⟩⟩, ⟨.polynomial 21, [6, 14, 46], ⟨126, true, (22677/62500)⟩⟩, ⟨.polynomial 22, [2, 35, 19, 57, 41], ⟨236, true, (164651/1000000)⟩⟩, ⟨.polynomial 3, [2, 58, 60, 59, 44], ⟨146, true, (32339/200000)⟩⟩, ⟨.polynomial 31, [20, 49, 5, 56, 15], ⟨17, true, (94667/1000000)⟩⟩, ⟨.polynomial 23, [22, 50, 3, 57, 16], ⟨127, true, (114387/1000000)⟩⟩]
def state37 : List Endpoint := [⟨127, true, (114387/1000000)⟩, ⟨17, true, (94667/1000000)⟩, ⟨146, true, (32339/200000)⟩, ⟨236, true, (164651/1000000)⟩, ⟨126, true, (22677/62500)⟩, ⟨124, true, (907/2000)⟩, ⟨234, true, (43831/125000)⟩, ⟨16, true, (151903/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 8, [6, 1, 62, 42, 23, 31, 46], ⟨37, true, (33527/200000)⟩⟩, ⟨.polynomial 24, [69, 59, 15, 23, 67, 63, 45], ⟨47, true, (7881/62500)⟩⟩, ⟨.polynomial 10, [66, 41, 57, 25, 65, 61, 47], ⟨256, true, (70317/500000)⟩⟩, ⟨.polynomial 32, [69, 4, 12], ⟨15, true, (57337/200000)⟩⟩, ⟨.polynomial 33, [5, 22, 55], ⟨16, true, (303811/1000000)⟩⟩, ⟨.polynomial 11, [8, 68, 66], ⟨234, true, (350651/1000000)⟩⟩, ⟨.polynomial 26, [26, 6, 16], ⟨124, true, (90701/200000)⟩⟩, ⟨.polynomial 28, [7, 26, 58], ⟨126, true, (362837/1000000)⟩⟩]
def state38 : List Endpoint := [⟨126, true, (362837/1000000)⟩, ⟨124, true, (90701/200000)⟩, ⟨234, true, (350651/1000000)⟩, ⟨16, true, (303811/1000000)⟩, ⟨15, true, (57337/200000)⟩, ⟨256, true, (70317/500000)⟩, ⟨47, true, (7881/62500)⟩, ⟨37, true, (33527/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨126, true, (362837/1000000)⟩, ⟨124, true, (90701/200000)⟩, ⟨234, true, (350651/1000000)⟩, ⟨16, true, (303811/1000000)⟩, ⟨15, true, (57337/200000)⟩, ⟨256, true, (70317/500000)⟩, ⟨47, true, (7881/62500)⟩, ⟨37, true, (33527/200000)⟩, ⟨17, true, (94667/1000000)⟩, ⟨146, true, (32339/200000)⟩, ⟨236, true, (164651/1000000)⟩, ⟨59, true, (64087/200000)⟩, ⟨157, true, (49509/500000)⟩, ⟨147, true, (137189/1000000)⟩, ⟨457, true, (54137/500000)⟩, ⟨136, true, (79643/250000)⟩, ⟨367, true, (33143/250000)⟩, ⟨26, true, (23519/200000)⟩, ⟨27, true, (5009/50000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 16, 17, 18, 22, 47, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 15, [2], ⟨123, true, (350651/1000000)⟩⟩, ⟨.polynomial 16, [5], ⟨13, true, (57337/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [26, 15, 10, 8, 45, 4, 1], ⟨237, true, (84269/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [27, 16, 11, 9, 14, 32, 30], ⟨579, true, (134437/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [27, 16, 12, 43, 46, 41, 5], ⟨247, true, (100967/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [28, 17, 13, 44, 22, 10, 5], ⟨267, true, (155457/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [29, 18, 14, 45, 46, 36, 15], ⟨467, true, (102679/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [29, 41, 43, 17, 25, 14, 13], ⟨67, true, (2323/20000)⟩⟩]
def state39 : List Endpoint := [⟨67, true, (2323/20000)⟩, ⟨467, true, (102679/1000000)⟩, ⟨267, true, (155457/1000000)⟩, ⟨247, true, (100967/500000)⟩, ⟨579, true, (134437/1000000)⟩, ⟨237, true, (84269/500000)⟩, ⟨13, true, (57337/200000)⟩, ⟨123, true, (350651/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [30, 42, 44, 18, 7, 28], ⟨136, false, (145017/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [31, 43, 45, 19, 10, 44], ⟨146, true, (5053/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [30, 0, 25, 44, 12, 9], ⟨236, true, (164653/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [2, 37, 27, 43, 9, 14], ⟨17, true, (94671/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [3, 38, 28, 44, 11, 12], ⟨127, true, (11439/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [4, 39, 29, 45, 48, 3], ⟨147, true, (13719/100000)⟩⟩, ⟨.polynomial 18, [53, 52, 10], ⟨59, true, (320437/1000000)⟩⟩, ⟨.polynomial 29, [3, 7, 41], ⟨16, true, (303821/1000000)⟩⟩]
def state40 : List Endpoint := [⟨16, true, (303821/1000000)⟩, ⟨59, true, (320437/1000000)⟩, ⟨147, true, (13719/100000)⟩, ⟨127, true, (11439/100000)⟩, ⟨17, true, (94671/1000000)⟩, ⟨236, true, (164653/1000000)⟩, ⟨146, true, (5053/31250)⟩, ⟨136, false, (145017/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 19, [5, 52, 50], ⟨234, true, (350653/1000000)⟩⟩, ⟨.polynomial 20, [12, 4, 3], ⟨124, true, (226757/500000)⟩⟩, ⟨.polynomial 21, [5, 12, 44], ⟨126, true, (362847/1000000)⟩⟩, ⟨.polynomial 34, [39, 51, 5], ⟨347, false, (129261/200000)⟩⟩, ⟨.polynomial 35, [13, 48, 45], ⟨478, true, (288679/1000000)⟩⟩, ⟨.polynomial 22, [4, 36, 20, 55, 41], ⟨236, true, (82327/500000)⟩⟩, ⟨.polynomial 3, [4, 56, 58, 57, 44], ⟨146, true, (161697/1000000)⟩⟩, ⟨.polynomial 31, [21, 49, 7, 55, 14], ⟨17, true, (94673/1000000)⟩⟩]
def state41 : List Endpoint := [⟨17, true, (94673/1000000)⟩, ⟨146, true, (161697/1000000)⟩, ⟨236, true, (82327/500000)⟩, ⟨478, true, (288679/1000000)⟩, ⟨347, false, (129261/200000)⟩, ⟨126, true, (362847/1000000)⟩, ⟨124, true, (226757/500000)⟩, ⟨234, true, (350653/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 23, [23, 50, 5, 56, 15], ⟨127, true, (14299/125000)⟩⟩, ⟨.polynomial 8, [8, 1, 60, 43, 24, 31, 46], ⟨37, true, (83821/500000)⟩⟩, ⟨.polynomial 24, [67, 58, 40, 24, 65, 61, 45], ⟨47, true, (63049/500000)⟩⟩, ⟨.polynomial 36, [10, 52, 22, 58, 24, 55, 7], ⟨268, true, (51883/500000)⟩⟩, ⟨.polynomial 37, [1, 4, 14], ⟨14, true, (357961/1000000)⟩⟩, ⟨.polynomial 32, [68, 5, 41], ⟨15, true, (286691/1000000)⟩⟩, ⟨.polynomial 33, [6, 22, 56], ⟨16, true, (303823/1000000)⟩⟩, ⟨.polynomial 11, [9, 67, 65], ⟨234, true, (175327/500000)⟩⟩]
def state42 : List Endpoint := [⟨234, true, (175327/500000)⟩, ⟨16, true, (303823/1000000)⟩, ⟨15, true, (286691/1000000)⟩, ⟨14, true, (357961/1000000)⟩, ⟨268, true, (51883/500000)⟩, ⟨47, true, (63049/500000)⟩, ⟨37, true, (83821/500000)⟩, ⟨127, true, (14299/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨234, true, (175327/500000)⟩, ⟨16, true, (303823/1000000)⟩, ⟨15, true, (286691/1000000)⟩, ⟨14, true, (357961/1000000)⟩, ⟨268, true, (51883/500000)⟩, ⟨47, true, (63049/500000)⟩, ⟨37, true, (83821/500000)⟩, ⟨127, true, (14299/125000)⟩, ⟨17, true, (94673/1000000)⟩, ⟨146, true, (161697/1000000)⟩, ⟨236, true, (82327/500000)⟩, ⟨478, true, (288679/1000000)⟩, ⟨59, true, (320437/1000000)⟩, ⟨147, true, (13719/100000)⟩, ⟨136, false, (145017/250000)⟩, ⟨247, true, (100967/500000)⟩, ⟨579, true, (134437/1000000)⟩, ⟨157, true, (49509/500000)⟩, ⟨136, true, (79643/250000)⟩, ⟨367, true, (33143/250000)⟩, ⟨27, true, (5009/50000)⟩, ⟨134, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 18, 23, 27, 28, 44, 47, 48, 50, 52, 54, 55, 56, 58, 59, 60, 62, 64, 65, 66, 67, 68, 71, 72, 75] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 26, [15, 7, 13], ⟨124, true, (113379/250000)⟩⟩, ⟨.polynomial 38, [34, 5, 28], ⟨248, true, (144883/500000)⟩⟩, ⟨.polynomial 15, [2], ⟨123, true, (175327/500000)⟩⟩, ⟨.polynomial 16, [5], ⟨13, true, (286691/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [28, 17, 12, 9, 40, 4, 1], ⟨237, true, (84271/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [28, 22, 13, 39, 40, 33, 14], ⟨467, true, (2567/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [28, 37, 39, 16, 26, 12, 11], ⟨67, true, (14519/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [29, 38, 40, 17, 6, 39], ⟨146, true, (80849/500000)⟩⟩]
def state43 : List Endpoint := [⟨146, true, (80849/500000)⟩, ⟨67, true, (14519/125000)⟩, ⟨467, true, (2567/25000)⟩, ⟨237, true, (84271/500000)⟩, ⟨13, true, (286691/1000000)⟩, ⟨123, true, (175327/500000)⟩, ⟨248, true, (144883/500000)⟩, ⟨124, true, (113379/250000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [29, 0, 26, 39, 8, 5], ⟨236, true, (32931/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [23, 34, 28, 38, 5, 10], ⟨17, true, (47337/500000)⟩⟩]
def state44 : List Endpoint := [⟨17, true, (47337/500000)⟩, ⟨236, true, (32931/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-286691/1000000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-357961/1000000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-320437/1000000),[])]
def factor3 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-175327/500000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-144883/500000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-32931/200000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-303823/1000000),[])]
def factor10 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-84271/500000),[])]
def factor11 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-288679/1000000),[])]
def factor12 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-134437/1000000),[])]
def factor13 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-47337/500000),[])]
def factor14 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-14519/125000),[])]
def factor15 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-2567/25000),[])]
def factor16 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-80849/500000),[])]
def factor18 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-13719/100000),[])]
def factor19 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5]),(-1,[3])]
def factor22 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation23
def factor23 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation25
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation25
def factor25 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
namespace CoordinateRelation26
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation26
def factor26 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state44, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (286691/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((286691/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (357961/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((357961/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (320437/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((320437/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (175327/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((175327/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (144883/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((144883/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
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
  · have he := hb (⟨236, true, (32931/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((32931/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (303823/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((303823/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (84271/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((84271/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (288679/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((288679/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (134437/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((134437/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (47337/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((47337/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (14519/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((14519/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (2567/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((2567/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (80849/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((80849/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (13719/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((13719/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation23.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation23.rel.index facts true).getD [] = (CoordinateRelation23.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.rel.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation24.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation24.rel.index facts true).getD [] = (CoordinateRelation24.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.rel.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation25.terms (by simpa [CoordinateRelation25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation26.terms (by simpa [CoordinateRelation26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((31/251),(470329/1000000)), ((31/251),(470329/1000000)), ((133357/250000),(220/251)), ((133357/250000),(220/251)), ((133357/250000),(220/251)), ((133357/250000),(220/251)), ((224139/500000),(220/251)), ((54667/250000),(161721/250000)), ((125731/1000000),(507843/1000000)), ((355341/1000000),(737453/1000000)), ((704007/1000000),1), ((31/251),(272949/500000)), ((31/251),(102181/200000)), ((704007/1000000),1)]

def box0 : Box := [((31/251),(259267/500000)), ((31/251),(47643/100000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((97819/200000),(220/251)), ((240733/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((31/251),(102181/200000)), ((612601/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(274703/500000)⟩, ⟨0,5,true,(225297/500000)⟩, ⟨1,0,false,(259267/500000)⟩, ⟨1,5,true,(240733/500000)⟩, ⟨2,4,true,(97819/200000)⟩, ⟨2,12,false,(102181/200000)⟩, ⟨2,13,true,(612601/1000000)⟩, ⟨3,1,false,(47643/100000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(259267/500000)), ((31/251),(47643/100000)), ((52357/100000),(220/251)), ((8249/15625),(220/251)), ((97819/200000),(220/251)), ((240733/500000),(220/251)), ((31/251),(220/251)), ((54667/250000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((696807/1000000),1), ((31/251),(272949/500000)), ((31/251),(102181/200000)), ((165159/250000),1)]
def cutGroup1 : List Cut := [⟨3,2,true,(52357/100000)⟩, ⟨3,3,true,(465683/1000000)⟩, ⟨4,10,true,(72201/125000)⟩, ⟨4,11,false,(272949/500000)⟩, ⟨5,10,true,(696807/1000000)⟩, ⟨6,3,true,(8249/15625)⟩, ⟨7,13,true,(165159/250000)⟩, ⟨8,7,true,(54667/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(259267/500000)), ((31/251),(47643/100000)), ((52357/100000),(220/251)), ((8249/15625),(220/251)), ((97819/200000),(220/251)), ((240733/500000),(220/251)), ((403489/1000000),(220/251)), ((54667/250000),(375637/500000)), ((125731/1000000),(616623/1000000)), ((10787/40000),(752427/1000000)), ((696807/1000000),1), ((31/251),(272949/500000)), ((31/251),(102181/200000)), ((165159/250000),1)]
def cutGroup2 : List Cut := [⟨9,6,true,(403489/1000000)⟩, ⟨10,9,true,(22383/100000)⟩, ⟨11,8,false,(616623/1000000)⟩, ⟨12,9,false,(410731/500000)⟩, ⟨13,8,true,(125731/1000000)⟩, ⟨14,9,true,(10787/40000)⟩, ⟨15,7,false,(375637/500000)⟩, ⟨16,9,false,(752427/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(259267/500000)), ((31/251),(47643/100000)), ((52357/100000),(220/251)), ((8249/15625),(220/251)), ((8249/15625),(220/251)), ((8249/15625),(220/251)), ((224139/500000),(220/251)), ((54667/250000),(161721/250000)), ((125731/1000000),(101939/200000)), ((355341/1000000),(147861/200000)), ((696807/1000000),1), ((31/251),(272949/500000)), ((31/251),(102181/200000)), ((165159/250000),1)]
def cutGroup3 : List Cut := [⟨17,7,false,(714797/1000000)⟩, ⟨18,9,false,(147861/200000)⟩, ⟨19,8,false,(101939/200000)⟩, ⟨19,9,true,(355341/1000000)⟩, ⟨20,6,true,(224139/500000)⟩, ⟨20,7,false,(161721/250000)⟩, ⟨21,5,true,(8249/15625)⟩, ⟨22,4,true,(8249/15625)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(470329/1000000)), ((31/251),(470329/1000000)), ((529671/1000000),(220/251)), ((531951/1000000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((224139/500000),(220/251)), ((54667/250000),(161721/250000)), ((125731/1000000),(101939/200000)), ((355341/1000000),(147861/200000)), ((702049/1000000),1), ((31/251),(272949/500000)), ((31/251),(102181/200000)), ((165159/250000),1)]
def cutGroup4 : List Cut := [⟨23,0,false,(470329/1000000)⟩, ⟨23,4,true,(529671/1000000)⟩, ⟨24,1,false,(470329/1000000)⟩, ⟨24,3,true,(529671/1000000)⟩, ⟨25,5,true,(529671/1000000)⟩, ⟨26,2,true,(529671/1000000)⟩, ⟨5,10,true,(702049/1000000)⟩, ⟨6,3,true,(531951/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(470329/1000000)), ((31/251),(470329/1000000)), ((531951/1000000),(220/251)), ((133357/250000),(220/251)), ((531951/1000000),(220/251)), ((531951/1000000),(220/251)), ((224139/500000),(220/251)), ((54667/250000),(161721/250000)), ((125731/1000000),(507843/1000000)), ((355341/1000000),(737453/1000000)), ((704007/1000000),1), ((31/251),(272949/500000)), ((31/251),(102181/200000)), ((702049/1000000),1)]
def cutGroup5 : List Cut := [⟨7,13,true,(702049/1000000)⟩, ⟨16,9,false,(737453/1000000)⟩, ⟨19,8,false,(507843/1000000)⟩, ⟨21,5,true,(531951/1000000)⟩, ⟨22,4,true,(531951/1000000)⟩, ⟨26,2,true,(531951/1000000)⟩, ⟨5,10,true,(704007/1000000)⟩, ⟨6,3,true,(133357/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨7,13,true,(704007/1000000)⟩, ⟨21,5,true,(133357/250000)⟩, ⟨22,4,true,(133357/250000)⟩, ⟨26,2,true,(133357/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state44, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hAFP hAFQ hAEP hAQS hBEP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hs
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
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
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
  exact coordinate_bounds p hs hstate44


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,9,7) true, Bracket.fact (7,4,9) true, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (7,2,1) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((1222522995519/125500000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((10454491189751/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((899911719287/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((40029011/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-5240775336193/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((754671331/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((886782583377/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-5117/200000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((19672371/251000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-14108673583377/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb16 := (Bracket.fact (7,4,9) true) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb10
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩]) ht10 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    apply Bracket.fact_intro (8,9,7) true
    exact p.entry_cap_outside (k := 3) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb17 := (Bracket.fact (8,9,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨136, false, (2542725707638397/3937562500000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (166001407571509/251000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨135, true, (133357/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨126, true, (279/1000)⟩, ⟨125, true, (5367789701699/15687500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (133357/250000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (133357/250000)⟩, ⟨34, true, (5367789701699/15687500000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2742650817/15750250000)⟩, ⟨24, true, (2742650817/15750250000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,6) false (2542725707638397/3937562500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((2542725707638397/3937562500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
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
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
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
    cap_seed hs (0,2,5) true (166001407571509/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((166001407571509/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (5367789701699/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-5367789701699/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (133357/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-133357/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,3,4) true (5367789701699/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-5367789701699/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (2742650817/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-2742650817/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (2742650817/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-2742650817/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (-1,[13, 346]), (1,[36, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(1,[134, 156]), (-1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 5 2 3 4 6
def clause : Clause := [[(1,[234, 56]), (-1,[346, 25]), (-1,[246, 35]), (-1,[236, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 7 2 3 4 1
def clause : Clause := [[(-1,[234, 17]), (-1,[134, 27]), (1,[124, 37]), (-1,[123, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C18

namespace C19
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C19

namespace C20
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨3,2,4,1,6⟩
def clause : Clause := [[(-1,[234, 136]), (-1,[123, 346]), (1,[236, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨1,0,3,6,7⟩
def clause : Clause := [[(-1,[13, 167]), (-1,[16, 137]), (1,[17, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨1,2,3,6,7⟩
def clause : Clause := [[(-1,[123, 167]), (-1,[126, 137]), (1,[127, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 8 2 3 4 7
def clause : Clause := [[(-1,[234, 678]), (1,[347, 268]), (-1,[247, 368]), (-1,[237, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    signed_clause hs C18.terms (by simpa [C18.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C19.terms (by simpa [C19.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [2, 27, 24], ⟨146, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [52, 43, 49, 46, 13], ⟨13, true, (114243/1000000)⟩⟩, ⟨.polynomial 2, [53, 30, 0, 37, 13], ⟨123, true, (116679/1000000)⟩⟩, ⟨.polynomial 3, [49, 27, 1, 30, 5], ⟨36, true, (121039/1000000)⟩⟩, ⟨.polynomial 4, [36, 31, 35, 32, 10], ⟨146, true, (86479/500000)⟩⟩, ⟨.polynomial 5, [30, 0, 29, 26, 7], ⟨156, true, (72287/500000)⟩⟩, ⟨.polynomial 6, [34, 20, 29, 1, 6], ⟨147, true, (24971/200000)⟩⟩, ⟨.polynomial 7, [32, 21, 30, 1, 7], ⟨157, true, (97643/1000000)⟩⟩]
def state0 : List Endpoint := [⟨157, true, (97643/1000000)⟩, ⟨147, true, (24971/200000)⟩, ⟨156, true, (72287/500000)⟩, ⟨146, true, (86479/500000)⟩, ⟨36, true, (121039/1000000)⟩, ⟨123, true, (116679/1000000)⟩, ⟨13, true, (114243/1000000)⟩, ⟨146, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [39, 32, 37, 35, 7], ⟨236, true, (102863/1000000)⟩⟩, ⟨.polynomial 9, [36, 58, 40, 54, 0, 53, 15], ⟨56, true, (12677/100000)⟩⟩, ⟨.polynomial 10, [34, 51, 24, 55, 33, 0, 17], ⟨367, true, (132343/1000000)⟩⟩, ⟨.polynomial 11, [46, 50, 39, 58, 8, 54, 14], ⟨37, true, (115619/1000000)⟩⟩, ⟨.polynomial 12, [56, 35, 31, 10, 53, 40, 13], ⟨47, true, (20837/200000)⟩⟩, ⟨.polynomial 13, [64, 33, 58, 44, 62, 40, 18], ⟨46, true, (791/8000)⟩⟩, ⟨.polynomial 14, [55, 53, 6], ⟨15, true, (283643/1000000)⟩⟩, ⟨.polynomial 15, [6, 46, 42], ⟨234, true, (288863/1000000)⟩⟩]
def state1 : List Endpoint := [⟨234, true, (288863/1000000)⟩, ⟨15, true, (283643/1000000)⟩, ⟨46, true, (791/8000)⟩, ⟨47, true, (20837/200000)⟩, ⟨37, true, (115619/1000000)⟩, ⟨367, true, (132343/1000000)⟩, ⟨56, true, (12677/100000)⟩, ⟨236, true, (102863/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [43, 5, 33], ⟨347, true, (318343/1000000)⟩⟩, ⟨.polynomial 17, [40, 6, 31], ⟨136, true, (318343/1000000)⟩⟩, ⟨.polynomial 18, [2], ⟨123, true, (288863/1000000)⟩⟩, ⟨.polynomial 19, [4], ⟨13, true, (283643/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,1, false⟩, [31, 47, 6, 16, 30, 29], ⟨16, false, (131423/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [30, 14, 60, 8, 61, 39, 36], ⟨579, true, (123841/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [30, 38, 59, 8, 73, 6, 56], ⟨236, true, (11719/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [30, 15, 62, 64, 73, 56, 55], ⟨247, true, (14027/62500)⟩⟩]
def state2 : List Endpoint := [⟨247, true, (14027/62500)⟩, ⟨236, true, (11719/100000)⟩, ⟨579, true, (123841/1000000)⟩, ⟨16, false, (131423/200000)⟩, ⟨13, true, (283643/1000000)⟩, ⟨123, true, (288863/1000000)⟩, ⟨136, true, (318343/1000000)⟩, ⟨347, true, (318343/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [31, 16, 63, 65, 10, 44, 19], ⟨467, true, (6571/62500)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [4, 39, 63, 64, 69, 46, 45], ⟨457, true, (54367/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [32, 53, 57, 3, 75, 71, 70], ⟨56, true, (224429/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [33, 54, 58, 4, 74, 15, 14], ⟨67, true, (98173/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, false⟩, [34, 55, 59, 5, 32, 31], ⟨126, false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [35, 56, 60, 6, 10, 31], ⟨136, false, (23551/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [36, 57, 61, 7, 60, 55, 51], ⟨156, true, (2651/12500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [33, 26, 13, 58, 82, 81, 79], ⟨26, true, (122467/1000000)⟩⟩]
def state3 : List Endpoint := [⟨26, true, (122467/1000000)⟩, ⟨156, true, (2651/12500)⟩, ⟨136, false, (23551/40000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨67, true, (98173/1000000)⟩, ⟨56, true, (224429/1000000)⟩, ⟨457, true, (54367/500000)⟩, ⟨467, true, (6571/62500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨26, true, (122467/1000000)⟩, ⟨156, true, (2651/12500)⟩, ⟨136, false, (23551/40000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨67, true, (98173/1000000)⟩, ⟨56, true, (224429/1000000)⟩, ⟨457, true, (54367/500000)⟩, ⟨467, true, (6571/62500)⟩, ⟨247, true, (14027/62500)⟩, ⟨579, true, (123841/1000000)⟩, ⟨13, true, (283643/1000000)⟩, ⟨123, true, (288863/1000000)⟩, ⟨136, true, (318343/1000000)⟩, ⟨347, true, (318343/1000000)⟩, ⟨234, true, (288863/1000000)⟩, ⟨46, true, (791/8000)⟩, ⟨47, true, (20837/200000)⟩, ⟨367, true, (132343/1000000)⟩, ⟨147, true, (24971/200000)⟩, ⟨146, true, (86479/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (133357/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (133357/250000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (133357/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2742650817/15750250000)⟩, ⟨24, true, (2742650817/15750250000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 18, 19, 21, 25, 27, 33, 34, 35, 38, 39, 41, 45, 46, 47, 48, 50, 52, 53, 54, 55, 57, 58, 59, 60, 63, 64, 65, 68, 71, 73, 76, 77, 80, 81, 82, 83] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [21, 19, 12, 37, 14, 11], ⟨236, true, (33891/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [22, 19, 35, 14, 51, 50, 48], ⟨27, true, (12701/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [4, 29, 19, 36, 40, 21], ⟨147, true, (6847/50000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [5, 30, 20, 37, 38, 4], ⟨157, true, (29439/250000)⟩⟩, ⟨.polynomial 20, [48, 47, 0], ⟨15, true, (75939/250000)⟩⟩, ⟨.polynomial 21, [49, 47, 14], ⟨59, true, (309841/1000000)⟩⟩, ⟨.polynomial 22, [49, 10, 33], ⟨16, true, (284173/1000000)⟩⟩, ⟨.polynomial 23, [6, 46, 44], ⟨234, true, (80391/250000)⟩⟩]
def state4 : List Endpoint := [⟨234, true, (80391/250000)⟩, ⟨16, true, (284173/1000000)⟩, ⟨59, true, (309841/1000000)⟩, ⟨15, true, (75939/250000)⟩, ⟨157, true, (29439/250000)⟩, ⟨147, true, (6847/50000)⟩, ⟨27, true, (12701/125000)⟩, ⟨236, true, (33891/250000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 24, [0, 20, 19, 45, 29], ⟨236, true, (147441/1000000)⟩⟩, ⟨.polynomial 25, [20, 6, 49, 43, 30], ⟨127, true, (101729/1000000)⟩⟩, ⟨.polynomial 10, [22, 54, 37, 56, 44, 15, 34], ⟨367, true, (4739/31250)⟩⟩, ⟨.polynomial 11, [3, 54, 49, 9, 22, 27, 33], ⟨37, true, (148907/1000000)⟩⟩, ⟨.polynomial 12, [57, 46, 18, 22, 56, 50, 32], ⟨47, true, (127251/1000000)⟩⟩, ⟨.polynomial 26, [54, 25, 44, 24, 52, 48, 34], ⟨256, true, (6013/40000)⟩⟩, ⟨.polynomial 27, [53, 48, 21, 25, 22, 26, 35], ⟨267, true, (12603/100000)⟩⟩, ⟨.polynomial 15, [6, 54, 52], ⟨234, true, (333441/1000000)⟩⟩]
def state5 : List Endpoint := [⟨234, true, (333441/1000000)⟩, ⟨267, true, (12603/100000)⟩, ⟨256, true, (6013/40000)⟩, ⟨47, true, (127251/1000000)⟩, ⟨37, true, (148907/1000000)⟩, ⟨367, true, (4739/31250)⟩, ⟨127, true, (101729/1000000)⟩, ⟨236, true, (147441/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 28, [6, 1, 43], ⟨126, true, (320759/1000000)⟩⟩, ⟨.polynomial 16, [54, 6, 24], ⟨347, true, (43723/125000)⟩⟩, ⟨.polynomial 17, [52, 7, 45], ⟨136, true, (21103/62500)⟩⟩, ⟨.polynomial 18, [3], ⟨123, true, (333441/1000000)⟩⟩, ⟨.polynomial 19, [15], ⟨13, true, (75939/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [46, 18, 64, 8, 15, 51, 49], ⟨579, true, (26487/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [46, 18, 65, 66, 22, 8, 5], ⟨267, true, (77167/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [46, 60, 62, 14, 21, 11, 10], ⟨67, true, (114001/1000000)⟩⟩]
def state6 : List Endpoint := [⟨67, true, (114001/1000000)⟩, ⟨267, true, (77167/500000)⟩, ⟨579, true, (26487/200000)⟩, ⟨13, true, (75939/250000)⟩, ⟨123, true, (333441/1000000)⟩, ⟨136, true, (21103/62500)⟩, ⟨347, true, (43723/125000)⟩, ⟨126, true, (320759/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [47, 61, 63, 15, 4, 45], ⟨136, false, (582493/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [28, 52, 2, 15, 66, 57, 56], ⟨457, true, (1099/10000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [47, 45, 7, 63, 76, 75, 73], ⟨26, true, (62127/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [48, 46, 8, 64, 11, 7], ⟨236, true, (163829/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [49, 25, 62, 10, 8, 68], ⟨127, true, (54347/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [4, 56, 18, 63, 8, 22], ⟨17, true, (93867/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [5, 57, 19, 64, 68, 49], ⟨147, true, (138417/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [6, 58, 20, 65, 66, 32], ⟨157, true, (59513/500000)⟩⟩]
def state7 : List Endpoint := [⟨157, true, (59513/500000)⟩, ⟨147, true, (138417/1000000)⟩, ⟨17, true, (93867/1000000)⟩, ⟨127, true, (54347/500000)⟩, ⟨236, true, (163829/1000000)⟩, ⟨26, true, (62127/500000)⟩, ⟨457, true, (1099/10000)⟩, ⟨136, false, (582493/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨157, true, (59513/500000)⟩, ⟨147, true, (138417/1000000)⟩, ⟨17, true, (93867/1000000)⟩, ⟨127, true, (54347/500000)⟩, ⟨236, true, (163829/1000000)⟩, ⟨26, true, (62127/500000)⟩, ⟨457, true, (1099/10000)⟩, ⟨136, false, (582493/1000000)⟩, ⟨67, true, (114001/1000000)⟩, ⟨267, true, (77167/500000)⟩, ⟨579, true, (26487/200000)⟩, ⟨13, true, (75939/250000)⟩, ⟨123, true, (333441/1000000)⟩, ⟨136, true, (21103/62500)⟩, ⟨47, true, (127251/1000000)⟩, ⟨27, true, (12701/125000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨56, true, (224429/1000000)⟩, ⟨46, true, (791/8000)⟩, ⟨146, true, (86479/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (133357/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (133357/250000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (133357/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2742650817/15750250000)⟩, ⟨24, true, (2742650817/15750250000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 19, 30, 35, 37, 47, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 21, [43, 42, 10], ⟨59, true, (63687/200000)⟩⟩, ⟨.polynomial 22, [3, 9, 28], ⟨16, true, (75217/250000)⟩⟩, ⟨.polynomial 23, [6, 41, 39], ⟨234, true, (349829/1000000)⟩⟩, ⟨.polynomial 29, [6, 12, 30], ⟨126, true, (89007/250000)⟩⟩, ⟨.polynomial 24, [1, 17, 16, 41, 25], ⟨236, true, (85071/500000)⟩⟩, ⟨.polynomial 30, [16, 32, 3, 39, 12], ⟨17, true, (96533/1000000)⟩⟩, ⟨.polynomial 31, [18, 33, 2, 40, 13], ⟨127, true, (110079/1000000)⟩⟩, ⟨.polynomial 10, [20, 50, 34, 52, 41, 24, 31], ⟨367, true, (154369/1000000)⟩⟩]
def state8 : List Endpoint := [⟨367, true, (154369/1000000)⟩, ⟨127, true, (110079/1000000)⟩, ⟨17, true, (96533/1000000)⟩, ⟨236, true, (85071/500000)⟩, ⟨126, true, (89007/250000)⟩, ⟨234, true, (349829/1000000)⟩, ⟨16, true, (75217/250000)⟩, ⟨59, true, (63687/200000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 11, [5, 2, 46, 23, 20, 22, 30], ⟨37, true, (16739/100000)⟩⟩, ⟨.polynomial 12, [53, 43, 15, 20, 52, 47, 29], ⟨47, true, (2603/20000)⟩⟩, ⟨.polynomial 26, [51, 23, 41, 22, 49, 45, 31], ⟨256, true, (993/6250)⟩⟩, ⟨.polynomial 32, [58, 12, 54, 51, 26, 43, 36], ⟨257, true, (57279/500000)⟩⟩, ⟨.polynomial 14, [55, 6, 12], ⟨15, true, (308559/1000000)⟩⟩, ⟨.polynomial 33, [7, 21, 40], ⟨16, true, (151767/500000)⟩⟩, ⟨.polynomial 15, [9, 53, 51], ⟨234, true, (178071/500000)⟩⟩, ⟨.polynomial 34, [3, 8, 15], ⟨125, true, (343663/1000000)⟩⟩]
def state9 : List Endpoint := [⟨125, true, (343663/1000000)⟩, ⟨234, true, (178071/500000)⟩, ⟨16, true, (151767/500000)⟩, ⟨15, true, (308559/1000000)⟩, ⟨257, true, (57279/500000)⟩, ⟨256, true, (993/6250)⟩, ⟨47, true, (2603/20000)⟩, ⟨37, true, (16739/100000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 28, [9, 25, 43], ⟨126, true, (357413/1000000)⟩⟩, ⟨.polynomial 17, [51, 9, 44], ⟨136, true, (340369/1000000)⟩⟩, ⟨.polynomial 18, [3], ⟨123, true, (178071/500000)⟩⟩, ⟨.polynomial 19, [6], ⟨13, true, (308559/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [45, 21, 14, 10, 19, 50, 48], ⟨579, true, (3361/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [45, 21, 15, 64, 26, 10, 4], ⟨267, true, (162173/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [45, 59, 61, 17, 37, 13, 12], ⟨67, true, (23647/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [46, 60, 62, 18, 4, 44], ⟨136, false, (289647/500000)⟩⟩]
def state10 : List Endpoint := [⟨136, false, (289647/500000)⟩, ⟨67, true, (23647/200000)⟩, ⟨267, true, (162173/1000000)⟩, ⟨579, true, (3361/25000)⟩, ⟨13, true, (308559/1000000)⟩, ⟨123, true, (178071/500000)⟩, ⟨136, true, (340369/1000000)⟩, ⟨126, true, (357413/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [47, 61, 63, 19, 8, 59, 56], ⟨156, true, (212291/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [41, 52, 3, 18, 66, 57, 56], ⟨457, true, (110231/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [47, 45, 8, 63, 75, 74, 72], ⟨26, true, (62253/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [48, 46, 9, 64, 12, 8], ⟨236, true, (22011/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [4, 55, 20, 62, 8, 14], ⟨17, true, (19653/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [5, 56, 21, 63, 10, 12], ⟨127, true, (57277/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [6, 57, 22, 64, 68, 49], ⟨147, true, (139181/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [7, 58, 23, 65, 66, 6], ⟨157, true, (119717/1000000)⟩⟩]
def state11 : List Endpoint := [⟨157, true, (119717/1000000)⟩, ⟨147, true, (139181/1000000)⟩, ⟨127, true, (57277/500000)⟩, ⟨17, true, (19653/200000)⟩, ⟨236, true, (22011/125000)⟩, ⟨26, true, (62253/500000)⟩, ⟨457, true, (110231/1000000)⟩, ⟨156, true, (212291/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨157, true, (119717/1000000)⟩, ⟨147, true, (139181/1000000)⟩, ⟨127, true, (57277/500000)⟩, ⟨17, true, (19653/200000)⟩, ⟨236, true, (22011/125000)⟩, ⟨26, true, (62253/500000)⟩, ⟨457, true, (110231/1000000)⟩, ⟨136, false, (289647/500000)⟩, ⟨67, true, (23647/200000)⟩, ⟨267, true, (162173/1000000)⟩, ⟨579, true, (3361/25000)⟩, ⟨13, true, (308559/1000000)⟩, ⟨123, true, (178071/500000)⟩, ⟨136, true, (340369/1000000)⟩, ⟨47, true, (2603/20000)⟩, ⟨27, true, (12701/125000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨56, true, (224429/1000000)⟩, ⟨46, true, (791/8000)⟩, ⟨146, true, (86479/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (133357/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (133357/250000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (133357/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2742650817/15750250000)⟩, ⟨24, true, (2742650817/15750250000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 22, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 21, [43, 42, 10], ⟨59, true, (8011/25000)⟩⟩, ⟨.polynomial 22, [4, 9, 28], ⟨16, true, (619/2000)⟩⟩, ⟨.polynomial 23, [6, 41, 39], ⟨234, true, (45261/125000)⟩⟩, ⟨.polynomial 29, [5, 12, 30], ⟨126, true, (369727/1000000)⟩⟩, ⟨.polynomial 24, [1, 17, 16, 41, 25], ⟨236, true, (178397/1000000)⟩⟩, ⟨.polynomial 30, [16, 32, 3, 39, 12], ⟨17, true, (99223/1000000)⟩⟩, ⟨.polynomial 31, [18, 33, 2, 40, 13], ⟨127, true, (116531/1000000)⟩⟩, ⟨.polynomial 10, [20, 50, 34, 52, 41, 24, 31], ⟨367, true, (2418/15625)⟩⟩]
def state12 : List Endpoint := [⟨367, true, (2418/15625)⟩, ⟨127, true, (116531/1000000)⟩, ⟨17, true, (99223/1000000)⟩, ⟨236, true, (178397/1000000)⟩, ⟨126, true, (369727/1000000)⟩, ⟨234, true, (45261/125000)⟩, ⟨16, true, (619/2000)⟩, ⟨59, true, (8011/25000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 11, [5, 2, 46, 23, 20, 22, 30], ⟨37, true, (6973/40000)⟩⟩, ⟨.polynomial 12, [53, 43, 15, 20, 52, 47, 29], ⟨47, true, (130869/1000000)⟩⟩, ⟨.polynomial 26, [51, 23, 41, 22, 49, 45, 31], ⟨256, true, (40457/250000)⟩⟩, ⟨.polynomial 32, [58, 12, 54, 51, 26, 43, 36], ⟨257, true, (22947/200000)⟩⟩, ⟨.polynomial 14, [55, 6, 12], ⟨15, true, (15597/50000)⟩⟩, ⟨.polynomial 33, [7, 21, 40], ⟨16, true, (155229/500000)⟩⟩, ⟨.polynomial 15, [9, 53, 51], ⟨234, true, (364397/1000000)⟩⟩, ⟨.polynomial 34, [3, 8, 15], ⟨125, true, (350983/1000000)⟩⟩]
def state13 : List Endpoint := [⟨125, true, (350983/1000000)⟩, ⟨234, true, (364397/1000000)⟩, ⟨16, true, (155229/500000)⟩, ⟨15, true, (15597/50000)⟩, ⟨257, true, (22947/200000)⟩, ⟨256, true, (40457/250000)⟩, ⟨47, true, (130869/1000000)⟩, ⟨37, true, (6973/40000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 28, [9, 25, 43], ⟨126, true, (46463/125000)⟩⟩, ⟨.polynomial 17, [51, 9, 44], ⟨136, true, (21297/62500)⟩⟩, ⟨.polynomial 18, [3], ⟨123, true, (364397/1000000)⟩⟩, ⟨.polynomial 19, [6], ⟨13, true, (15597/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [45, 21, 14, 10, 19, 50, 48], ⟨579, true, (135039/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [45, 21, 15, 64, 26, 10, 4], ⟨267, true, (164949/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [45, 59, 61, 17, 37, 13, 12], ⟨67, true, (119763/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [46, 60, 62, 18, 4, 44], ⟨136, false, (578131/1000000)⟩⟩]
def state14 : List Endpoint := [⟨136, false, (578131/1000000)⟩, ⟨67, true, (119763/1000000)⟩, ⟨267, true, (164949/1000000)⟩, ⟨579, true, (135039/1000000)⟩, ⟨13, true, (15597/50000)⟩, ⟨123, true, (364397/1000000)⟩, ⟨136, true, (21297/62500)⟩, ⟨126, true, (46463/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [47, 61, 63, 19, 8, 59, 56], ⟨156, true, (106661/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [41, 52, 3, 18, 66, 57, 56], ⟨457, true, (27587/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [47, 45, 8, 63, 75, 74, 72], ⟨26, true, (62271/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [48, 46, 9, 64, 12, 8], ⟨236, true, (180329/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [4, 55, 20, 62, 8, 14], ⟨17, true, (2503/25000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [5, 56, 21, 63, 10, 12], ⟨127, true, (118411/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [6, 57, 22, 64, 68, 49], ⟨147, true, (139461/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [7, 58, 23, 65, 66, 6], ⟨157, true, (30031/250000)⟩⟩]
def state15 : List Endpoint := [⟨157, true, (30031/250000)⟩, ⟨147, true, (139461/1000000)⟩, ⟨127, true, (118411/1000000)⟩, ⟨17, true, (2503/25000)⟩, ⟨236, true, (180329/1000000)⟩, ⟨26, true, (62271/500000)⟩, ⟨457, true, (27587/250000)⟩, ⟨156, true, (106661/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨157, true, (30031/250000)⟩, ⟨147, true, (139461/1000000)⟩, ⟨127, true, (118411/1000000)⟩, ⟨17, true, (2503/25000)⟩, ⟨236, true, (180329/1000000)⟩, ⟨26, true, (62271/500000)⟩, ⟨457, true, (27587/250000)⟩, ⟨136, false, (578131/1000000)⟩, ⟨67, true, (119763/1000000)⟩, ⟨267, true, (164949/1000000)⟩, ⟨579, true, (135039/1000000)⟩, ⟨13, true, (15597/50000)⟩, ⟨123, true, (364397/1000000)⟩, ⟨136, true, (21297/62500)⟩, ⟨47, true, (130869/1000000)⟩, ⟨27, true, (12701/125000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨56, true, (224429/1000000)⟩, ⟨46, true, (791/8000)⟩, ⟨146, true, (86479/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (133357/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (133357/250000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (133357/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2742650817/15750250000)⟩, ⟨24, true, (2742650817/15750250000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 22, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 21, [43, 42, 10], ⟨59, true, (321039/1000000)⟩⟩, ⟨.polynomial 22, [4, 9, 28], ⟨16, true, (312883/1000000)⟩⟩, ⟨.polynomial 23, [6, 41, 39], ⟨234, true, (366329/1000000)⟩⟩, ⟨.polynomial 29, [5, 12, 30], ⟨126, true, (9409/25000)⟩⟩, ⟨.polynomial 24, [1, 17, 16, 41, 25], ⟨236, true, (4527/25000)⟩⟩, ⟨.polynomial 30, [16, 32, 3, 39, 12], ⟨17, true, (100511/1000000)⟩⟩, ⟨.polynomial 31, [18, 33, 2, 40, 13], ⟨127, true, (2979/25000)⟩⟩, ⟨.polynomial 10, [20, 50, 34, 52, 41, 24, 31], ⟨367, true, (77403/500000)⟩⟩]
def state16 : List Endpoint := [⟨367, true, (77403/500000)⟩, ⟨127, true, (2979/25000)⟩, ⟨17, true, (100511/1000000)⟩, ⟨236, true, (4527/25000)⟩, ⟨126, true, (9409/25000)⟩, ⟨234, true, (366329/1000000)⟩, ⟨16, true, (312883/1000000)⟩, ⟨59, true, (321039/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 11, [5, 2, 46, 23, 20, 22, 30], ⟨37, true, (44217/250000)⟩⟩, ⟨.polynomial 12, [53, 43, 15, 20, 52, 47, 29], ⟨47, true, (16417/125000)⟩⟩, ⟨.polynomial 26, [51, 23, 41, 22, 49, 45, 31], ⟨256, true, (8139/50000)⟩⟩, ⟨.polynomial 32, [58, 12, 54, 51, 26, 43, 36], ⟨257, true, (114799/1000000)⟩⟩, ⟨.polynomial 14, [55, 6, 12], ⟨15, true, (62727/200000)⟩⟩, ⟨.polynomial 33, [7, 21, 40], ⟨16, true, (156637/500000)⟩⟩, ⟨.polynomial 15, [9, 53, 51], ⟨234, true, (9177/25000)⟩⟩, ⟨.polynomial 34, [3, 8, 15], ⟨125, true, (354083/1000000)⟩⟩]
def state17 : List Endpoint := [⟨125, true, (354083/1000000)⟩, ⟨234, true, (9177/25000)⟩, ⟨16, true, (156637/500000)⟩, ⟨15, true, (62727/200000)⟩, ⟨257, true, (114799/1000000)⟩, ⟨256, true, (8139/50000)⟩, ⟨47, true, (16417/125000)⟩, ⟨37, true, (44217/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 28, [9, 25, 43], ⟨126, true, (377109/1000000)⟩⟩, ⟨.polynomial 17, [51, 9, 44], ⟨136, true, (170403/500000)⟩⟩, ⟨.polynomial 18, [3], ⟨123, true, (9177/25000)⟩⟩, ⟨.polynomial 19, [6], ⟨13, true, (62727/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [45, 21, 14, 10, 19, 50, 48], ⟨579, true, (27047/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [45, 21, 15, 64, 69, 62, 61], ⟨247, true, (3507/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [46, 22, 16, 65, 27, 11, 5], ⟨267, true, (82977/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [46, 60, 62, 18, 38, 14, 13], ⟨67, true, (120369/1000000)⟩⟩]
def state18 : List Endpoint := [⟨67, true, (120369/1000000)⟩, ⟨267, true, (82977/500000)⟩, ⟨247, true, (3507/15625)⟩, ⟨579, true, (27047/200000)⟩, ⟨13, true, (62727/200000)⟩, ⟨123, true, (9177/25000)⟩, ⟨136, true, (170403/500000)⟩, ⟨126, true, (377109/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [47, 61, 63, 19, 5, 45], ⟨136, false, (577753/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [48, 62, 64, 20, 9, 60, 57], ⟨156, true, (213759/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [42, 53, 3, 19, 67, 58, 57], ⟨457, true, (110391/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [48, 46, 9, 64, 76, 75, 73], ⟨26, true, (124547/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [49, 47, 10, 65, 13, 9], ⟨236, true, (2271/12500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [4, 56, 21, 63, 9, 15], ⟨17, true, (6307/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [5, 57, 22, 64, 11, 13], ⟨127, true, (11979/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [6, 58, 23, 65, 69, 50], ⟨147, true, (4361/31250)⟩⟩]
def state19 : List Endpoint := [⟨147, true, (4361/31250)⟩, ⟨127, true, (11979/100000)⟩, ⟨17, true, (6307/62500)⟩, ⟨236, true, (2271/12500)⟩, ⟨26, true, (124547/1000000)⟩, ⟨457, true, (110391/1000000)⟩, ⟨156, true, (213759/1000000)⟩, ⟨136, false, (577753/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨147, true, (4361/31250)⟩, ⟨127, true, (11979/100000)⟩, ⟨17, true, (6307/62500)⟩, ⟨236, true, (2271/12500)⟩, ⟨26, true, (124547/1000000)⟩, ⟨457, true, (110391/1000000)⟩, ⟨156, true, (213759/1000000)⟩, ⟨136, false, (577753/1000000)⟩, ⟨67, true, (120369/1000000)⟩, ⟨267, true, (82977/500000)⟩, ⟨247, true, (3507/15625)⟩, ⟨579, true, (27047/200000)⟩, ⟨13, true, (62727/200000)⟩, ⟨123, true, (9177/25000)⟩, ⟨136, true, (170403/500000)⟩, ⟨47, true, (16417/125000)⟩, ⟨367, true, (77403/500000)⟩, ⟨27, true, (12701/125000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨56, true, (224429/1000000)⟩, ⟨46, true, (791/8000)⟩, ⟨146, true, (86479/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (133357/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (133357/250000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (133357/250000)⟩, ⟨25, true, (2742650817/15750250000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 22, 24, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [7, 29, 16, 36, 37, 6], ⟨157, true, (120273/1000000)⟩⟩, ⟨.polynomial 21, [46, 45, 12], ⟨59, true, (64247/200000)⟩⟩, ⟨.polynomial 22, [4, 10, 31], ⟨16, true, (314281/1000000)⟩⟩, ⟨.polynomial 23, [6, 44, 42], ⟨234, true, (1149/3125)⟩⟩, ⟨.polynomial 29, [5, 13, 33], ⟨126, true, (47343/125000)⟩⟩, ⟨.polynomial 24, [1, 19, 18, 44, 28], ⟨236, true, (181913/1000000)⟩⟩, ⟨.polynomial 30, [18, 35, 3, 42, 13], ⟨17, true, (50537/500000)⟩⟩, ⟨.polynomial 31, [20, 36, 2, 43, 14], ⟨127, true, (60027/500000)⟩⟩]
def state20 : List Endpoint := [⟨127, true, (60027/500000)⟩, ⟨17, true, (50537/500000)⟩, ⟨236, true, (181913/1000000)⟩, ⟨126, true, (47343/125000)⟩, ⟨234, true, (1149/3125)⟩, ⟨16, true, (314281/1000000)⟩, ⟨59, true, (64247/200000)⟩, ⟨157, true, (120273/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 10, [22, 53, 37, 55, 44, 27, 34], ⟨367, true, (77407/500000)⟩⟩, ⟨.polynomial 11, [5, 2, 49, 26, 22, 24, 33], ⟨37, true, (35571/200000)⟩⟩, ⟨.polynomial 12, [56, 46, 15, 22, 55, 50, 32], ⟨47, true, (32891/250000)⟩⟩, ⟨.polynomial 26, [54, 25, 44, 24, 52, 48, 34], ⟨256, true, (6523/40000)⟩⟩, ⟨.polynomial 32, [60, 12, 57, 54, 29, 46, 39], ⟨257, true, (5741/50000)⟩⟩, ⟨.polynomial 14, [58, 6, 12], ⟨15, true, (314347/1000000)⟩⟩, ⟨.polynomial 33, [7, 22, 43], ⟨16, true, (314443/1000000)⟩⟩, ⟨.polynomial 15, [9, 56, 54], ⟨234, true, (367913/1000000)⟩⟩]
def state21 : List Endpoint := [⟨234, true, (367913/1000000)⟩, ⟨16, true, (314443/1000000)⟩, ⟨15, true, (314347/1000000)⟩, ⟨257, true, (5741/50000)⟩, ⟨256, true, (6523/40000)⟩, ⟨47, true, (32891/250000)⟩, ⟨37, true, (35571/200000)⟩, ⟨367, true, (77407/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 34, [3, 8, 15], ⟨125, true, (355147/1000000)⟩⟩, ⟨.polynomial 28, [9, 26, 46], ⟨126, true, (5922/15625)⟩⟩, ⟨.polynomial 17, [54, 9, 47], ⟨136, true, (170407/500000)⟩⟩, ⟨.polynomial 18, [3], ⟨123, true, (367913/1000000)⟩⟩, ⟨.polynomial 19, [6], ⟨13, true, (314347/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [48, 21, 14, 10, 19, 53, 51], ⟨579, true, (135299/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [48, 21, 15, 67, 26, 10, 4], ⟨267, true, (166303/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [48, 62, 64, 17, 40, 13, 12], ⟨67, true, (3769/31250)⟩⟩]
def state22 : List Endpoint := [⟨67, true, (3769/31250)⟩, ⟨267, true, (166303/1000000)⟩, ⟨579, true, (135299/1000000)⟩, ⟨13, true, (314347/1000000)⟩, ⟨123, true, (367913/1000000)⟩, ⟨136, true, (170407/500000)⟩, ⟨126, true, (5922/15625)⟩, ⟨125, true, (355147/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [49, 63, 65, 18, 4, 47], ⟨136, false, (144409/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [50, 64, 66, 19, 8, 62, 59], ⟨156, true, (213909/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [44, 55, 3, 18, 69, 60, 59], ⟨457, true, (55203/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [50, 48, 8, 66, 11, 7], ⟨236, true, (36419/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [3, 57, 19, 64, 7, 13], ⟨17, true, (20247/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [4, 58, 20, 65, 9, 11], ⟨127, true, (24051/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [5, 59, 21, 66, 70, 51], ⟨147, true, (139581/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [6, 60, 22, 67, 68, 5], ⟨157, true, (60161/500000)⟩⟩]
def state23 : List Endpoint := [⟨157, true, (60161/500000)⟩, ⟨147, true, (139581/1000000)⟩, ⟨127, true, (24051/200000)⟩, ⟨17, true, (20247/200000)⟩, ⟨236, true, (36419/200000)⟩, ⟨457, true, (55203/500000)⟩, ⟨156, true, (213909/1000000)⟩, ⟨136, false, (144409/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨157, true, (60161/500000)⟩, ⟨147, true, (139581/1000000)⟩, ⟨127, true, (24051/200000)⟩, ⟨17, true, (20247/200000)⟩, ⟨236, true, (36419/200000)⟩, ⟨457, true, (55203/500000)⟩, ⟨136, false, (144409/250000)⟩, ⟨67, true, (3769/31250)⟩, ⟨267, true, (166303/1000000)⟩, ⟨579, true, (135299/1000000)⟩, ⟨13, true, (314347/1000000)⟩, ⟨123, true, (367913/1000000)⟩, ⟨136, true, (170407/500000)⟩, ⟨47, true, (32891/250000)⟩, ⟨26, true, (124547/1000000)⟩, ⟨247, true, (3507/15625)⟩, ⟨27, true, (12701/125000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨56, true, (224429/1000000)⟩, ⟨46, true, (791/8000)⟩, ⟨146, true, (86479/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (133357/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (133357/250000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (133357/250000)⟩, ⟨25, true, (2742650817/15750250000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 21, 36, 42, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 21, [44, 43, 9], ⟨59, true, (321299/1000000)⟩⟩, ⟨.polynomial 22, [4, 8, 29], ⟨16, true, (314843/1000000)⟩⟩, ⟨.polynomial 23, [6, 42, 40], ⟨234, true, (73619/200000)⟩⟩, ⟨.polynomial 29, [5, 11, 31], ⟨126, true, (189779/500000)⟩⟩, ⟨.polynomial 24, [1, 16, 15, 42, 26], ⟨236, true, (91083/500000)⟩⟩, ⟨.polynomial 30, [15, 33, 3, 40, 11], ⟨17, true, (1013/10000)⟩⟩, ⟨.polynomial 31, [17, 34, 2, 41, 12], ⟨127, true, (120343/1000000)⟩⟩, ⟨.polynomial 10, [19, 51, 35, 53, 42, 25, 32], ⟨367, true, (30963/200000)⟩⟩]
def state24 : List Endpoint := [⟨367, true, (30963/200000)⟩, ⟨127, true, (120343/1000000)⟩, ⟨17, true, (1013/10000)⟩, ⟨236, true, (91083/500000)⟩, ⟨126, true, (189779/500000)⟩, ⟨234, true, (73619/200000)⟩, ⟨16, true, (314843/1000000)⟩, ⟨59, true, (321299/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 11, [5, 2, 47, 24, 19, 21, 31], ⟨37, true, (178219/1000000)⟩⟩, ⟨.polynomial 12, [54, 44, 14, 19, 53, 48, 30], ⟨47, true, (131659/1000000)⟩⟩, ⟨.polynomial 26, [52, 22, 42, 21, 50, 46, 32], ⟨256, true, (32633/200000)⟩⟩, ⟨.polynomial 32, [58, 12, 55, 52, 27, 44, 37], ⟨257, true, (114827/1000000)⟩⟩, ⟨.polynomial 14, [56, 6, 12], ⟨15, true, (157311/500000)⟩⟩, ⟨.polynomial 33, [7, 20, 41], ⟨16, true, (78727/250000)⟩⟩, ⟨.polynomial 15, [9, 54, 52], ⟨234, true, (184083/500000)⟩⟩, ⟨.polynomial 34, [3, 8, 15], ⟨125, true, (88873/250000)⟩⟩]
def state25 : List Endpoint := [⟨125, true, (88873/250000)⟩, ⟨234, true, (184083/500000)⟩, ⟨16, true, (78727/250000)⟩, ⟨15, true, (157311/500000)⟩, ⟨257, true, (114827/1000000)⟩, ⟨256, true, (32633/200000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨37, true, (178219/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 28, [9, 24, 44], ⟨126, true, (189823/500000)⟩⟩, ⟨.polynomial 17, [52, 9, 45], ⟨136, true, (68163/200000)⟩⟩, ⟨.polynomial 18, [3], ⟨123, true, (184083/500000)⟩⟩, ⟨.polynomial 19, [6], ⟨13, true, (157311/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [46, 21, 14, 10, 19, 51, 49], ⟨579, true, (135319/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [46, 21, 15, 65, 35, 10, 4], ⟨267, true, (8321/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [47, 22, 16, 66, 41, 54, 42], ⟨467, true, (52669/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [47, 61, 63, 18, 39, 14, 13], ⟨67, true, (120697/1000000)⟩⟩]
def state26 : List Endpoint := [⟨67, true, (120697/1000000)⟩, ⟨467, true, (52669/500000)⟩, ⟨267, true, (8321/50000)⟩, ⟨579, true, (135319/1000000)⟩, ⟨13, true, (157311/500000)⟩, ⟨123, true, (184083/500000)⟩, ⟨136, true, (68163/200000)⟩, ⟨126, true, (189823/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [48, 62, 64, 19, 5, 46], ⟨136, false, (361/625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [49, 63, 65, 20, 9, 61, 58], ⟨156, true, (106979/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [43, 54, 4, 19, 68, 59, 58], ⟨457, true, (110411/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [49, 47, 9, 65, 12, 8], ⟨236, true, (182221/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [3, 56, 20, 63, 8, 14], ⟨17, true, (101361/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [4, 57, 21, 64, 10, 12], ⟨127, true, (60203/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [5, 58, 22, 65, 69, 50], ⟨147, true, (139589/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [6, 59, 23, 66, 67, 5], ⟨157, true, (120337/1000000)⟩⟩]
def state27 : List Endpoint := [⟨157, true, (120337/1000000)⟩, ⟨147, true, (139589/1000000)⟩, ⟨127, true, (60203/500000)⟩, ⟨17, true, (101361/1000000)⟩, ⟨236, true, (182221/1000000)⟩, ⟨457, true, (110411/1000000)⟩, ⟨156, true, (106979/500000)⟩, ⟨136, false, (361/625)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨157, true, (120337/1000000)⟩, ⟨147, true, (139589/1000000)⟩, ⟨127, true, (60203/500000)⟩, ⟨17, true, (101361/1000000)⟩, ⟨236, true, (182221/1000000)⟩, ⟨457, true, (110411/1000000)⟩, ⟨136, false, (361/625)⟩, ⟨67, true, (120697/1000000)⟩, ⟨467, true, (52669/500000)⟩, ⟨267, true, (8321/50000)⟩, ⟨579, true, (135319/1000000)⟩, ⟨13, true, (157311/500000)⟩, ⟨123, true, (184083/500000)⟩, ⟨136, true, (68163/200000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨367, true, (30963/200000)⟩, ⟨26, true, (124547/1000000)⟩, ⟨247, true, (3507/15625)⟩, ⟨27, true, (12701/125000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨146, true, (86479/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (133357/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (133357/250000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨25, true, (2742650817/15750250000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 22, 24, 46, 47, 48, 49, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 21, [44, 43, 10], ⟨59, true, (321319/1000000)⟩⟩, ⟨.polynomial 22, [4, 8, 29], ⟨16, true, (157529/500000)⟩⟩, ⟨.polynomial 23, [6, 42, 40], ⟨234, true, (368221/1000000)⟩⟩, ⟨.polynomial 29, [5, 12, 31], ⟨126, true, (189913/500000)⟩⟩, ⟨.polynomial 35, [42, 19, 12], ⟨347, true, (353153/1000000)⟩⟩, ⟨.polynomial 24, [2, 18, 17, 43, 27], ⟨236, true, (91121/500000)⟩⟩, ⟨.polynomial 30, [17, 34, 4, 41, 12], ⟨17, true, (20277/200000)⟩⟩, ⟨.polynomial 31, [19, 35, 3, 42, 13], ⟨127, true, (24087/200000)⟩⟩]
def state28 : List Endpoint := [⟨127, true, (24087/200000)⟩, ⟨17, true, (20277/200000)⟩, ⟨236, true, (91121/500000)⟩, ⟨347, true, (353153/1000000)⟩, ⟨126, true, (189913/500000)⟩, ⟨234, true, (368221/1000000)⟩, ⟨16, true, (157529/500000)⟩, ⟨59, true, (321319/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 11, [5, 1, 47, 26, 20, 22, 31], ⟨37, true, (178347/1000000)⟩⟩, ⟨.polynomial 12, [54, 44, 14, 20, 53, 48, 30], ⟨47, true, (8231/62500)⟩⟩, ⟨.polynomial 26, [52, 23, 42, 22, 50, 46, 32], ⟨256, true, (20399/125000)⟩⟩, ⟨.polynomial 32, [57, 12, 55, 52, 29, 44, 37], ⟨257, true, (114829/1000000)⟩⟩, ⟨.polynomial 14, [56, 5, 12], ⟨15, true, (157361/500000)⟩⟩, ⟨.polynomial 33, [6, 20, 41], ⟨16, true, (157541/500000)⟩⟩, ⟨.polynomial 15, [8, 54, 52], ⟨234, true, (184121/500000)⟩⟩, ⟨.polynomial 34, [3, 7, 15], ⟨125, true, (355601/1000000)⟩⟩]
def state29 : List Endpoint := [⟨125, true, (355601/1000000)⟩, ⟨234, true, (184121/500000)⟩, ⟨16, true, (157541/500000)⟩, ⟨15, true, (157361/500000)⟩, ⟨257, true, (114829/1000000)⟩, ⟨256, true, (20399/125000)⟩, ⟨47, true, (8231/62500)⟩, ⟨37, true, (178347/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 28, [8, 25, 44], ⟨126, true, (75971/200000)⟩⟩, ⟨.polynomial 18, [2], ⟨123, true, (184121/500000)⟩⟩, ⟨.polynomial 19, [5], ⟨13, true, (157361/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [45, 20, 12, 9, 18, 50, 48], ⟨579, true, (5413/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [45, 20, 13, 64, 36, 9, 3], ⟨267, true, (166459/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [45, 59, 61, 15, 39, 12, 11], ⟨67, true, (120729/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [46, 60, 62, 16, 4, 44], ⟨136, false, (577589/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [47, 61, 63, 17, 7, 59, 56], ⟨156, true, (213973/1000000)⟩⟩]
def state30 : List Endpoint := [⟨156, true, (213973/1000000)⟩, ⟨136, false, (577589/1000000)⟩, ⟨67, true, (120729/1000000)⟩, ⟨267, true, (166459/1000000)⟩, ⟨579, true, (5413/40000)⟩, ⟨13, true, (157361/500000)⟩, ⟨123, true, (184121/500000)⟩, ⟨126, true, (75971/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [43, 52, 3, 16, 66, 57, 56], ⟨457, true, (27603/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [47, 45, 38, 63, 10, 7], ⟨236, true, (91129/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [3, 54, 41, 61, 7, 12], ⟨17, true, (101407/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [4, 55, 42, 62, 9, 10], ⟨127, true, (60227/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [5, 56, 43, 63, 67, 48], ⟨147, true, (17449/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [6, 57, 44, 64, 65, 5], ⟨157, true, (60171/500000)⟩⟩, ⟨.polynomial 21, [74, 73, 10], ⟨59, true, (12853/40000)⟩⟩, ⟨.polynomial 22, [4, 9, 59], ⟨16, true, (4924/15625)⟩⟩]
def state31 : List Endpoint := [⟨16, true, (4924/15625)⟩, ⟨59, true, (12853/40000)⟩, ⟨157, true, (60171/500000)⟩, ⟨147, true, (17449/125000)⟩, ⟨127, true, (60227/500000)⟩, ⟨17, true, (101407/1000000)⟩, ⟨236, true, (91129/500000)⟩, ⟨457, true, (27603/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨16, true, (4924/15625)⟩, ⟨59, true, (12853/40000)⟩, ⟨157, true, (60171/500000)⟩, ⟨147, true, (17449/125000)⟩, ⟨127, true, (60227/500000)⟩, ⟨236, true, (91129/500000)⟩, ⟨457, true, (27603/250000)⟩, ⟨136, false, (577589/1000000)⟩, ⟨67, true, (120729/1000000)⟩, ⟨267, true, (166459/1000000)⟩, ⟨13, true, (157361/500000)⟩, ⟨123, true, (184121/500000)⟩, ⟨47, true, (8231/62500)⟩, ⟨347, true, (353153/1000000)⟩, ⟨136, true, (68163/200000)⟩, ⟨367, true, (30963/200000)⟩, ⟨247, true, (3507/15625)⟩, ⟨27, true, (12701/125000)⟩, ⟨146, true, (86479/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (133357/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (133357/250000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨25, true, (2742650817/15750250000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 13, 14, 22, 27, 45, 47, 49, 50, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 23, [5, 36, 34], ⟨234, true, (184129/500000)⟩⟩, ⟨.polynomial 29, [5, 10, 26], ⟨126, true, (379913/1000000)⟩⟩, ⟨.polynomial 24, [1, 16, 13, 36, 22], ⟨236, true, (36453/200000)⟩⟩, ⟨.polynomial 30, [13, 28, 3, 34, 10], ⟨17, true, (12677/125000)⟩⟩, ⟨.polynomial 31, [15, 29, 2, 35, 11], ⟨127, true, (120463/1000000)⟩⟩, ⟨.polynomial 11, [4, 1, 40, 22, 16, 17, 26], ⟨37, true, (178391/1000000)⟩⟩, ⟨.polynomial 12, [46, 37, 12, 16, 45, 41, 25], ⟨47, true, (131709/1000000)⟩⟩, ⟨.polynomial 32, [48, 10, 46, 44, 24, 36, 30], ⟨257, true, (11483/100000)⟩⟩]
def state32 : List Endpoint := [⟨257, true, (11483/100000)⟩, ⟨47, true, (131709/1000000)⟩, ⟨37, true, (178391/1000000)⟩, ⟨127, true, (120463/1000000)⟩, ⟨17, true, (12677/125000)⟩, ⟨236, true, (36453/200000)⟩, ⟨126, true, (379913/1000000)⟩, ⟨234, true, (184129/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 14, [47, 4, 10], ⟨15, true, (157379/500000)⟩⟩, ⟨.polynomial 33, [5, 17, 34], ⟨16, true, (63029/200000)⟩⟩, ⟨.polynomial 15, [7, 46, 44], ⟨234, true, (73653/200000)⟩⟩, ⟨.polynomial 34, [3, 6, 13], ⟨125, true, (71127/200000)⟩⟩, ⟨.polynomial 18, [1], ⟨123, true, (73653/200000)⟩⟩, ⟨.polynomial 19, [4], ⟨13, true, (157379/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [37, 17, 10, 7, 15, 42, 40], ⟨579, true, (135327/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [37, 49, 51, 12, 32, 9, 8], ⟨67, true, (6037/50000)⟩⟩]
def state33 : List Endpoint := [⟨67, true, (6037/50000)⟩, ⟨579, true, (135327/1000000)⟩, ⟨13, true, (157379/500000)⟩, ⟨123, true, (73653/200000)⟩, ⟨125, true, (71127/200000)⟩, ⟨234, true, (73653/200000)⟩, ⟨16, true, (63029/200000)⟩, ⟨15, true, (157379/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [38, 50, 52, 13, 3, 36], ⟨136, false, (288793/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [39, 51, 53, 14, 5, 49, 46], ⟨156, true, (106989/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [38, 36, 32, 52, 7, 5], ⟨236, true, (18227/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [39, 22, 50, 32, 8, 6], ⟨237, true, (93727/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [3, 45, 35, 51, 6, 10], ⟨17, true, (101423/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [4, 46, 36, 52, 56, 39], ⟨147, true, (139593/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [5, 47, 37, 53, 54, 4], ⟨157, true, (120343/1000000)⟩⟩, ⟨.polynomial 21, [62, 61, 8], ⟨59, true, (321327/1000000)⟩⟩]
def state34 : List Endpoint := [⟨59, true, (321327/1000000)⟩, ⟨157, true, (120343/1000000)⟩, ⟨147, true, (139593/1000000)⟩, ⟨17, true, (101423/1000000)⟩, ⟨237, true, (93727/500000)⟩, ⟨236, true, (18227/100000)⟩, ⟨156, true, (106989/500000)⟩, ⟨136, false, (288793/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨59, true, (321327/1000000)⟩, ⟨157, true, (120343/1000000)⟩, ⟨147, true, (139593/1000000)⟩, ⟨17, true, (101423/1000000)⟩, ⟨237, true, (93727/500000)⟩, ⟨236, true, (18227/100000)⟩, ⟨136, false, (288793/500000)⟩, ⟨67, true, (6037/50000)⟩, ⟨13, true, (157379/500000)⟩, ⟨123, true, (73653/200000)⟩, ⟨136, true, (68163/200000)⟩, ⟨367, true, (30963/200000)⟩, ⟨247, true, (3507/15625)⟩, ⟨146, true, (86479/500000)⟩, ⟨134, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 38, 39, 40, 42, 44, 46, 48, 49, 50, 51, 54, 55, 57, 58, 59, 60, 63] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 22, [3, 7, 17], ⟨16, true, (315163/1000000)⟩⟩, ⟨.polynomial 23, [6, 26, 24], ⟨234, true, (36827/100000)⟩⟩, ⟨.polynomial 36, [16, 23, 4], ⟨347, false, (321951/500000)⟩⟩, ⟨.polynomial 24, [1, 13, 12, 26, 17], ⟨236, true, (2848/15625)⟩⟩, ⟨.polynomial 30, [12, 21, 3, 25, 10], ⟨17, true, (50713/500000)⟩⟩, ⟨.polynomial 37, [3, 21, 17, 25, 9, 24, 2], ⟨268, true, (112681/1000000)⟩⟩, ⟨.polynomial 14, [32, 1, 7], ⟨15, true, (314769/1000000)⟩⟩, ⟨.polynomial 33, [2, 14, 24], ⟨16, true, (157583/500000)⟩⟩]
def state35 : List Endpoint := [⟨16, true, (157583/500000)⟩, ⟨15, true, (314769/1000000)⟩, ⟨268, true, (112681/1000000)⟩, ⟨17, true, (50713/500000)⟩, ⟨236, true, (2848/15625)⟩, ⟨347, false, (321951/500000)⟩, ⟨234, true, (36827/100000)⟩, ⟨16, true, (315163/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 15, [4, 33, 31], ⟨234, true, (23017/62500)⟩⟩, ⟨.polynomial 38, [34, 3, 28], ⟨248, true, (298681/1000000)⟩⟩, ⟨.polynomial 18, [1], ⟨123, true, (23017/62500)⟩⟩, ⟨.polynomial 19, [4], ⟨13, true, (314769/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [27, 35, 37, 8, 1, 26], ⟨136, false, (115517/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [27, 26, 23, 36, 4, 2], ⟨236, true, (182273/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [1, 31, 25, 35, 2, 6], ⟨17, true, (101429/1000000)⟩⟩]
def state36 : List Endpoint := [⟨17, true, (101429/1000000)⟩, ⟨236, true, (182273/1000000)⟩, ⟨136, false, (115517/200000)⟩, ⟨13, true, (314769/1000000)⟩, ⟨123, true, (23017/62500)⟩, ⟨248, true, (298681/1000000)⟩, ⟨234, true, (23017/62500)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def factor0 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-321327/1000000),[])]
def factor1 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-23017/62500),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-298681/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-182273/1000000),[])]
def factor7 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-68163/200000),[])]
def factor8 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-101429/1000000),[])]
def factor9 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[5]),(-1,[3])]
def factor13 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state36, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨59, true, (321327/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((321327/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (23017/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((23017/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (298681/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((298681/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (182273/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((182273/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (68163/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((68163/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (101429/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((101429/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((31/251),(470329/1000000)), ((31/251),(45633/100000)), ((54367/100000),(220/251)), ((540823/1000000),(220/251)), ((540823/1000000),(220/251)), ((540823/1000000),(220/251)), ((117919/250000),(220/251)), ((121033/500000),(161721/250000)), ((67351/500000),(505493/1000000)), ((45539/125000),(735103/1000000)), ((28563/40000),1), ((31/251),(535727/1000000)), ((31/251),(50989/100000)), ((711629/1000000),1)]

def box0 : Box := [((31/251),(470329/1000000)), ((31/251),(45633/100000)), ((54367/100000),(220/251)), ((540823/1000000),(220/251)), ((133357/250000),(220/251)), ((133357/250000),(220/251)), ((224139/500000),(220/251)), ((121033/500000),(161721/250000)), ((125731/1000000),(507843/1000000)), ((355341/1000000),(737453/1000000)), ((28563/40000),1), ((31/251),(535727/1000000)), ((31/251),(50989/100000)), ((176319/250000),1)]
def cutGroup0 : List Cut := [⟨0,12,false,(50989/100000)⟩, ⟨1,1,false,(45633/100000)⟩, ⟨1,2,true,(54367/100000)⟩, ⟨2,11,false,(535727/1000000)⟩, ⟨3,10,true,(28563/40000)⟩, ⟨4,3,true,(540823/1000000)⟩, ⟨5,13,true,(176319/250000)⟩, ⟨6,7,true,(121033/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(470329/1000000)), ((31/251),(45633/100000)), ((54367/100000),(220/251)), ((540823/1000000),(220/251)), ((540823/1000000),(220/251)), ((540823/1000000),(220/251)), ((117919/250000),(220/251)), ((121033/500000),(161721/250000)), ((67351/500000),(505493/1000000)), ((45539/125000),(735103/1000000)), ((28563/40000),1), ((31/251),(535727/1000000)), ((31/251),(50989/100000)), ((176319/250000),1)]
def cutGroup1 : List Cut := [⟨7,6,true,(452491/1000000)⟩, ⟨8,8,true,(67351/500000)⟩, ⟨9,9,false,(735103/1000000)⟩, ⟨10,8,false,(505493/1000000)⟩, ⟨10,9,true,(45539/125000)⟩, ⟨11,6,true,(117919/250000)⟩, ⟨12,5,true,(540823/1000000)⟩, ⟨13,4,true,(540823/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨5,13,true,(711629/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state36, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAQS hBEP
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
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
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
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  exact coordinate_bounds p hbox hs hstate36


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hAFP hAFQ hAEP hAQS hBEP
  exact Stage1.phaseOne_box p hc hbox hAFP hAFQ hAEP hAQS hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmpmpm
