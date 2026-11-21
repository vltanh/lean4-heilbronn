module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the BC/FS route BoundsRppmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRppmpm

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

open UpperSigns.BC_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (7,4,2) false, Bracket.fact (7,4,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,5) true, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (6,9,4) false, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (6,0,9) false, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (6,0,9) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .central false, .hull 2, .hull 4, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩]) ht0 (by rfl)
  let tb15 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (7,4,2) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,5) true) :: tb8
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central true, .hull 3, .hull 4, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
  exact ht15

def seeds : List Endpoint := [⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (48400/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩]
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
    cap_seed hs (0,3,7) true (48400/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((48400/63001))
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
    cap_seed hs (0,2,3) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(-1,[345, 137]), (-1,[134, 357]), (1,[347, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (1,[346, 137]), (-1,[347, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(-1,[37, 157]), (-1,[57, 137]), (1,[17, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C15

namespace C16
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C16

namespace C17
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C17

namespace C18
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (-1,[14, 137]), (1,[17, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 4 3 1 6 7
def clause : Clause := [[(-1,[136, 47]), (1,[167, 34]), (-1,[367, 14]), (-1,[137, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [[(-1,[46, 137]), (-1,[467, 13]), (1,[67, 134]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (-1,[134, 57]), (1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨1,0,3,4,6⟩
def clause : Clause := [[(-1,[13, 146]), (-1,[14, 136]), (1,[16, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 7 9 0 5 1 6
def clause : Clause := [[(-1,[15, 679]), (1,[156, 79]), (-1,[16, 579]), (-1,[56, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(-1,[45]), (-1,[57]), (1,[47]), (1,[457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    signed_clause hs C15.terms (by simpa [C15.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C16.terms (by
      have h := p.upper_area.1
      norm_num [C16.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C17.terms (by
      have h := p.upper_area.2
      norm_num [C17.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [1, 29, 19], ⟨137, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [1, 25, 18], ⟨357, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [33, 26, 32, 28, 2], ⟨347, true, (2259/20000)⟩⟩, ⟨.polynomial 3, [33, 26, 0, 28, 2], ⟨346, true, (27171/250000)⟩⟩, ⟨.polynomial 4, [51, 31, 45, 41, 6], ⟨13, true, (107811/1000000)⟩⟩, ⟨.polynomial 5, [42, 24, 38, 29, 6], ⟨127, true, (28993/200000)⟩⟩, ⟨.polynomial 6, [33, 25, 30, 28, 7], ⟨157, true, (2259/20000)⟩⟩, ⟨.polynomial 7, [51, 0, 47, 31, 5], ⟨17, true, (14237/125000)⟩⟩]
def state0 : List Endpoint := [⟨17, true, (14237/125000)⟩, ⟨157, true, (2259/20000)⟩, ⟨127, true, (28993/200000)⟩, ⟨13, true, (107811/1000000)⟩, ⟨346, true, (27171/250000)⟩, ⟨347, true, (2259/20000)⟩, ⟨357, false, (100899/200000)⟩, ⟨137, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [51, 32, 29, 3, 48, 38, 8], ⟨47, true, (136219/1000000)⟩⟩, ⟨.polynomial 9, [55, 28, 49, 39, 53, 31, 16], ⟨357, true, (36779/200000)⟩⟩, ⟨.polynomial 10, [41, 23, 32, 33, 40, 25, 10], ⟨467, true, (19969/200000)⟩⟩, ⟨.polynomial 11, [56, 53, 7], ⟨34, true, (73671/250000)⟩⟩, ⟨.polynomial 12, [3, 4, 31], ⟨14, true, (68623/200000)⟩⟩, ⟨.polynomial 13, [53, 5, 6], ⟨15, true, (159923/500000)⟩⟩, ⟨.polynomial 14, [33, 3, 27], ⟨146, true, (57169/200000)⟩⟩, ⟨.polynomial 15, [1], ⟨13, true, (159923/500000)⟩⟩]
def state1 : List Endpoint := [⟨13, true, (159923/500000)⟩, ⟨146, true, (57169/200000)⟩, ⟨15, true, (159923/500000)⟩, ⟨14, true, (68623/200000)⟩, ⟨34, true, (73671/250000)⟩, ⟨467, true, (19969/200000)⟩, ⟨357, true, (36779/200000)⟩, ⟨47, true, (136219/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [46], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 17, [44], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [27, 14, 60, 63, 58, 8, 39], ⟨567, true, (103071/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [27, 42, 57, 64, 62, 50, 40], ⟨456, true, (26221/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, true⟩, [27, 39, 12, 11, 30, 25, 24], ⟨237, false, (126401/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [27, 14, 13, 61, 69, 55, 54], ⟨247, true, (39567/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [28, 15, 14, 62, 10, 53, 52], ⟨347, true, (23319/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [29, 16, 15, 63, 7, 23], ⟨137, false, (274123/500000)⟩⟩]
def state2 : List Endpoint := [⟨137, false, (274123/500000)⟩, ⟨347, true, (23319/100000)⟩, ⟨247, true, (39567/200000)⟩, ⟨237, false, (126401/200000)⟩, ⟨456, true, (26221/250000)⟩, ⟨567, true, (103071/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [30, 17, 16, 64, 66, 4, 9], ⟨467, true, (7639/62500)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [4, 48, 57, 61, 59, 56, 46], ⟨456, true, (53723/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,3, true⟩, [29, 45, 20, 4, 31, 30], ⟨237, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [28, 46, 51, 4, 11, 14], ⟨17, true, (28631/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,1, true⟩, [29, 47, 52, 5, 29], ⟨147, false, (72861/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [5, 42, 52, 54, 13, 73], ⟨36, true, (101583/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [6, 43, 53, 55, 60, 7], ⟨346, true, (983/6250)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 44, 54, 56, 58, 21], ⟨356, true, (74459/500000)⟩⟩]
def state3 : List Endpoint := [⟨356, true, (74459/500000)⟩, ⟨346, true, (983/6250)⟩, ⟨36, true, (101583/1000000)⟩, ⟨147, false, (72861/200000)⟩, ⟨17, true, (28631/200000)⟩, ⟨237, false, (294981/500000)⟩, ⟨456, true, (53723/500000)⟩, ⟨467, true, (7639/62500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨356, true, (74459/500000)⟩, ⟨346, true, (983/6250)⟩, ⟨36, true, (101583/1000000)⟩, ⟨147, false, (72861/200000)⟩, ⟨17, true, (28631/200000)⟩, ⟨237, false, (294981/500000)⟩, ⟨456, true, (53723/500000)⟩, ⟨467, true, (7639/62500)⟩, ⟨137, false, (274123/500000)⟩, ⟨567, true, (103071/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (159923/500000)⟩, ⟨47, true, (136219/1000000)⟩, ⟨157, true, (2259/20000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 16, 23, 25, 32, 33, 38, 39, 41, 43, 44, 45, 46, 48, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 62, 63, 64, 66, 67, 68, 70, 71, 72, 74, 75, 78] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [8, 22, 30, 32, 16, 3], ⟨146, false, (64093/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 23, 8, 27, 28, 25, 24], ⟨579, true, (29997/250000)⟩⟩, ⟨.polynomial 18, [4, 43, 32], ⟨37, true, (287583/1000000)⟩⟩, ⟨.polynomial 19, [16, 7, 29], ⟨14, true, (186187/500000)⟩⟩, ⟨.polynomial 20, [30, 11, 26], ⟨146, true, (4816/15625)⟩⟩, ⟨.polynomial 21, [19, 14, 27], ⟨156, true, (309021/1000000)⟩⟩, ⟨.polynomial 22, [15, 4, 26], ⟨569, true, (316059/1000000)⟩⟩, ⟨.polynomial 23, [19, 37, 4, 39, 15], ⟨36, true, (103039/1000000)⟩⟩]
def state4 : List Endpoint := [⟨36, true, (103039/1000000)⟩, ⟨569, true, (316059/1000000)⟩, ⟨156, true, (309021/1000000)⟩, ⟨146, true, (4816/15625)⟩, ⟨14, true, (186187/500000)⟩, ⟨37, true, (287583/1000000)⟩, ⟨579, true, (29997/250000)⟩, ⟨146, false, (64093/100000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 24, [20, 34, 4, 39, 24], ⟨17, true, (38117/250000)⟩⟩, ⟨.polynomial 8, [54, 40, 37, 21, 52, 44, 24], ⟨47, true, (158717/1000000)⟩⟩, ⟨.polynomial 9, [56, 36, 53, 45, 7, 39, 28], ⟨357, true, (185303/1000000)⟩⟩, ⟨.polynomial 11, [3, 55, 12], ⟨34, true, (353319/1000000)⟩⟩, ⟨.polynomial 25, [4, 53, 42], ⟨37, true, (289039/1000000)⟩⟩, ⟨.polynomial 12, [3, 4, 39], ⟨14, true, (80837/200000)⟩⟩, ⟨.polynomial 13, [57, 5, 28], ⟨15, true, (179209/500000)⟩⟩, ⟨.polynomial 15, [0], ⟨13, true, (179209/500000)⟩⟩]
def state5 : List Endpoint := [⟨13, true, (179209/500000)⟩, ⟨15, true, (179209/500000)⟩, ⟨14, true, (80837/200000)⟩, ⟨37, true, (289039/1000000)⟩, ⟨34, true, (353319/1000000)⟩, ⟨357, true, (185303/1000000)⟩, ⟨47, true, (158717/1000000)⟩, ⟨17, true, (38117/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [35, 17, 60, 8, 59, 5, 44], ⟨567, true, (103227/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [35, 43, 8, 7, 1, 33], ⟨137, false, (539223/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [35, 32, 9, 61, 6, 54, 53], ⟨347, true, (9729/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [36, 33, 10, 62, 63, 25, 14], ⟨467, true, (15833/125000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [25, 50, 57, 60, 58, 56, 48], ⟨456, true, (27119/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [37, 47, 52, 2, 5, 7], ⟨17, true, (166687/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [37, 16, 54, 22, 38, 51], ⟨146, false, (19421/31250)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [5, 45, 53, 55, 7, 10], ⟨36, true, (111667/1000000)⟩⟩]
def state6 : List Endpoint := [⟨36, true, (111667/1000000)⟩, ⟨146, false, (19421/31250)⟩, ⟨17, true, (166687/1000000)⟩, ⟨456, true, (27119/250000)⟩, ⟨467, true, (15833/125000)⟩, ⟨347, true, (9729/40000)⟩, ⟨137, false, (539223/1000000)⟩, ⟨567, true, (103227/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [6, 46, 54, 56, 59, 5], ⟨346, true, (161643/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 47, 55, 57, 58, 14], ⟨356, true, (151653/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 48, 6, 52, 53, 50, 19], ⟨579, true, (126379/1000000)⟩⟩, ⟨.polynomial 18, [3, 68, 57], ⟨37, true, (297667/1000000)⟩⟩, ⟨.polynomial 19, [18, 6, 54], ⟨14, true, (104601/250000)⟩⟩, ⟨.polynomial 22, [12, 2, 49], ⟨569, true, (161303/500000)⟩⟩, ⟨.polynomial 23, [14, 60, 2, 62, 12], ⟨36, true, (22631/200000)⟩⟩, ⟨.polynomial 24, [15, 57, 2, 62, 47], ⟨17, true, (171213/1000000)⟩⟩]
def state7 : List Endpoint := [⟨17, true, (171213/1000000)⟩, ⟨36, true, (22631/200000)⟩, ⟨569, true, (161303/500000)⟩, ⟨14, true, (104601/250000)⟩, ⟨37, true, (297667/1000000)⟩, ⟨579, true, (126379/1000000)⟩, ⟨356, true, (151653/1000000)⟩, ⟨346, true, (161643/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨17, true, (171213/1000000)⟩, ⟨36, true, (22631/200000)⟩, ⟨569, true, (161303/500000)⟩, ⟨14, true, (104601/250000)⟩, ⟨37, true, (297667/1000000)⟩, ⟨356, true, (151653/1000000)⟩, ⟨346, true, (161643/1000000)⟩, ⟨456, true, (27119/250000)⟩, ⟨467, true, (15833/125000)⟩, ⟨567, true, (103227/1000000)⟩, ⟨13, true, (179209/500000)⟩, ⟨47, true, (158717/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨157, true, (2259/20000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 6, 7, 11, 12, 15, 16, 22, 42, 43, 46, 47, 48, 49, 50, 51, 52, 53, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 74, 75, 76, 77, 78] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 26, [30, 11, 28, 3, 29, 39, 19], ⟨167, true, (4743/50000)⟩⟩, ⟨.polynomial 8, [41, 30, 27, 11, 39, 34, 16], ⟨47, true, (162809/1000000)⟩⟩, ⟨.polynomial 27, [41, 31, 10, 12, 0, 32, 18], ⟨67, true, (98673/1000000)⟩⟩, ⟨.polynomial 9, [44, 27, 41, 36, 7, 30, 21], ⟨357, true, (186957/1000000)⟩⟩, ⟨.polynomial 11, [5, 43, 10], ⟨34, true, (183899/500000)⟩⟩, ⟨.polynomial 25, [6, 2, 33], ⟨37, true, (76207/250000)⟩⟩, ⟨.polynomial 12, [4, 6, 30], ⟨14, true, (213511/500000)⟩⟩, ⟨.polynomial 13, [45, 7, 21], ⟨15, true, (377163/1000000)⟩⟩]
def state8 : List Endpoint := [⟨15, true, (377163/1000000)⟩, ⟨14, true, (213511/500000)⟩, ⟨37, true, (76207/250000)⟩, ⟨34, true, (183899/500000)⟩, ⟨357, true, (186957/1000000)⟩, ⟨67, true, (98673/1000000)⟩, ⟨47, true, (162809/1000000)⟩, ⟨167, true, (4743/50000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 28, [38, 36, 7], ⟨137, true, (14043/50000)⟩⟩, ⟨.polynomial 14, [33, 17, 8], ⟨146, true, (78631/250000)⟩⟩, ⟨.polynomial 29, [24, 19, 9], ⟨156, true, (311037/1000000)⟩⟩, ⟨.polynomial 15, [3], ⟨13, true, (377163/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [31, 18, 51, 13, 50, 8, 38], ⟨567, true, (10341/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [31, 37, 13, 11, 1, 29], ⟨137, false, (106429/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [31, 28, 14, 52, 9, 48, 47], ⟨347, true, (122851/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [32, 29, 15, 53, 54, 22, 5], ⟨467, true, (128229/1000000)⟩⟩]
def state9 : List Endpoint := [⟨467, true, (128229/1000000)⟩, ⟨347, true, (122851/500000)⟩, ⟨137, false, (106429/200000)⟩, ⟨567, true, (10341/100000)⟩, ⟨13, true, (377163/1000000)⟩, ⟨156, true, (311037/1000000)⟩, ⟨146, true, (78631/250000)⟩, ⟨137, true, (14043/50000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [32, 40, 7, 1, 4, 9], ⟨17, true, (176851/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [33, 41, 8, 2, 48, 44], ⟨157, true, (28303/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [33, 7, 48, 23, 34, 45], ⟨146, false, (618737/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [5, 18, 47, 49, 7, 13], ⟨36, true, (119187/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [6, 19, 48, 50, 53, 5], ⟨346, true, (82113/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 20, 49, 51, 52, 17], ⟨356, true, (153959/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 21, 6, 46, 47, 44, 24], ⟨579, true, (127511/1000000)⟩⟩, ⟨.polynomial 18, [3, 20, 51], ⟨37, true, (15543/50000)⟩⟩]
def state10 : List Endpoint := [⟨37, true, (15543/50000)⟩, ⟨579, true, (127511/1000000)⟩, ⟨356, true, (153959/1000000)⟩, ⟨346, true, (82113/500000)⟩, ⟨36, true, (119187/1000000)⟩, ⟨146, false, (618737/1000000)⟩, ⟨157, true, (28303/250000)⟩, ⟨17, true, (176851/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 19, [22, 7, 48], ⟨14, true, (21633/50000)⟩⟩, ⟨.polynomial 22, [12, 2, 45], ⟨569, true, (323921/1000000)⟩⟩, ⟨.polynomial 23, [14, 54, 2, 56, 12], ⟨36, true, (120241/1000000)⟩⟩, ⟨.polynomial 24, [15, 51, 2, 18, 43], ⟨17, true, (89329/500000)⟩⟩, ⟨.polynomial 26, [58, 26, 56, 3, 19, 67, 47], ⟨167, true, (97099/1000000)⟩⟩, ⟨.polynomial 8, [69, 20, 55, 17, 67, 62, 44], ⟨47, true, (165139/1000000)⟩⟩, ⟨.polynomial 27, [69, 21, 14, 18, 0, 60, 46], ⟨67, true, (41/400)⟩⟩, ⟨.polynomial 9, [72, 55, 69, 64, 7, 58, 49], ⟨357, true, (189121/1000000)⟩⟩]
def state11 : List Endpoint := [⟨357, true, (189121/1000000)⟩, ⟨67, true, (41/400)⟩, ⟨47, true, (165139/1000000)⟩, ⟨167, true, (97099/1000000)⟩, ⟨17, true, (89329/500000)⟩, ⟨36, true, (120241/1000000)⟩, ⟨569, true, (323921/1000000)⟩, ⟨14, true, (21633/50000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨357, true, (189121/1000000)⟩, ⟨67, true, (41/400)⟩, ⟨47, true, (165139/1000000)⟩, ⟨167, true, (97099/1000000)⟩, ⟨17, true, (89329/500000)⟩, ⟨36, true, (120241/1000000)⟩, ⟨569, true, (323921/1000000)⟩, ⟨356, true, (153959/1000000)⟩, ⟨346, true, (82113/500000)⟩, ⟨157, true, (28303/250000)⟩, ⟨467, true, (128229/1000000)⟩, ⟨567, true, (10341/100000)⟩, ⟨456, true, (27119/250000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 10, 11, 14, 16, 19, 39, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 11, [5, 38, 8], ⟨34, true, (377467/1000000)⟩⟩, ⟨.polynomial 25, [6, 2, 29], ⟨37, true, (315741/1000000)⟩⟩, ⟨.polynomial 12, [4, 6, 26], ⟨14, true, (436797/1000000)⟩⟩, ⟨.polynomial 13, [40, 7, 12], ⟨15, true, (38487/100000)⟩⟩, ⟨.polynomial 28, [33, 32, 7], ⟨137, true, (283099/1000000)⟩⟩, ⟨.polynomial 14, [29, 15, 8], ⟨146, true, (39791/125000)⟩⟩, ⟨.polynomial 29, [15, 17, 9], ⟨156, true, (313721/1000000)⟩⟩, ⟨.polynomial 15, [3], ⟨13, true, (38487/100000)⟩⟩]
def state12 : List Endpoint := [⟨13, true, (38487/100000)⟩, ⟨156, true, (313721/1000000)⟩, ⟨146, true, (39791/125000)⟩, ⟨137, true, (283099/1000000)⟩, ⟨15, true, (38487/100000)⟩, ⟨14, true, (436797/1000000)⟩, ⟨37, true, (315741/1000000)⟩, ⟨34, true, (377467/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [27, 16, 46, 13, 45, 8, 34], ⟨567, true, (2073/20000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [27, 33, 13, 11, 1, 25], ⟨137, false, (528481/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [27, 19, 14, 47, 9, 43, 42], ⟨347, true, (123729/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [28, 20, 15, 48, 49, 23, 5], ⟨467, true, (6447/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [28, 36, 7, 1, 4, 9], ⟨17, true, (181917/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [29, 37, 8, 2, 43, 40], ⟨157, true, (113527/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [29, 7, 43, 21, 30, 41], ⟨146, false, (616431/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [5, 18, 43, 44, 7, 13], ⟨36, true, (12329/100000)⟩⟩]
def state13 : List Endpoint := [⟨36, true, (12329/100000)⟩, ⟨146, false, (616431/1000000)⟩, ⟨157, true, (113527/1000000)⟩, ⟨17, true, (181917/1000000)⟩, ⟨467, true, (6447/50000)⟩, ⟨347, true, (123729/500000)⟩, ⟨137, false, (528481/1000000)⟩, ⟨567, true, (2073/20000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [6, 19, 44, 45, 48, 5], ⟨346, true, (82837/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 20, 45, 46, 47, 17], ⟨356, true, (9713/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 21, 6, 42, 43, 40, 24], ⟨579, true, (63919/500000)⟩⟩, ⟨.polynomial 30, [3, 57, 2], ⟨34, true, (95491/250000)⟩⟩, ⟨.polynomial 18, [4, 21, 48], ⟨37, true, (31879/100000)⟩⟩, ⟨.polynomial 19, [23, 8, 45], ⟨14, true, (55007/125000)⟩⟩, ⟨.polynomial 22, [13, 3, 42], ⟨569, true, (40561/125000)⟩⟩, ⟨.polynomial 23, [15, 51, 2, 52, 13], ⟨36, true, (123827/1000000)⟩⟩]
def state14 : List Endpoint := [⟨36, true, (123827/1000000)⟩, ⟨569, true, (40561/125000)⟩, ⟨14, true, (55007/125000)⟩, ⟨37, true, (31879/100000)⟩, ⟨34, true, (95491/250000)⟩, ⟨579, true, (63919/500000)⟩, ⟨356, true, (9713/62500)⟩, ⟨346, true, (82837/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 24, [16, 48, 2, 19, 40], ⟨17, true, (18297/100000)⟩⟩, ⟨.polynomial 26, [54, 27, 53, 3, 20, 63, 44], ⟨167, true, (3937/40000)⟩⟩, ⟨.polynomial 8, [65, 21, 52, 18, 63, 58, 41], ⟨47, true, (166367/1000000)⟩⟩, ⟨.polynomial 27, [65, 22, 15, 19, 0, 56, 43], ⟨67, true, (26077/250000)⟩⟩, ⟨.polynomial 31, [8, 14, 60, 65, 20, 54, 46], ⟨357, true, (190837/1000000)⟩⟩, ⟨.polynomial 11, [5, 67, 12], ⟨34, true, (382501/1000000)⟩⟩, ⟨.polynomial 25, [6, 2, 58], ⟨37, true, (64227/200000)⟩⟩, ⟨.polynomial 12, [4, 6, 55], ⟨14, true, (442337/1000000)⟩⟩]
def state15 : List Endpoint := [⟨14, true, (442337/1000000)⟩, ⟨37, true, (64227/200000)⟩, ⟨34, true, (382501/1000000)⟩, ⟨357, true, (190837/1000000)⟩, ⟨67, true, (26077/250000)⟩, ⟨47, true, (166367/1000000)⟩, ⟨167, true, (3937/40000)⟩, ⟨17, true, (18297/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 13, [69, 7, 18], ⟨15, true, (389497/1000000)⟩⟩, ⟨.polynomial 28, [62, 61, 7], ⟨137, true, (11377/40000)⟩⟩, ⟨.polynomial 14, [58, 22, 8], ⟨146, true, (64073/200000)⟩⟩, ⟨.polynomial 29, [21, 26, 9], ⟨156, true, (157801/500000)⟩⟩, ⟨.polynomial 15, [3], ⟨13, true, (389497/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [56, 20, 75, 13, 74, 8, 63], ⟨567, true, (649/6250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [56, 62, 13, 11, 1, 54], ⟨137, false, (6581/12500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [56, 25, 14, 76, 9, 72, 71], ⟨347, true, (49689/200000)⟩⟩]
def state16 : List Endpoint := [⟨347, true, (49689/200000)⟩, ⟨137, false, (6581/12500)⟩, ⟨567, true, (649/6250)⟩, ⟨13, true, (389497/1000000)⟩, ⟨156, true, (157801/500000)⟩, ⟨146, true, (64073/200000)⟩, ⟨137, true, (11377/40000)⟩, ⟨15, true, (389497/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨347, true, (49689/200000)⟩, ⟨137, false, (6581/12500)⟩, ⟨567, true, (649/6250)⟩, ⟨13, true, (389497/1000000)⟩, ⟨156, true, (157801/500000)⟩, ⟨146, true, (64073/200000)⟩, ⟨137, true, (11377/40000)⟩, ⟨14, true, (442337/1000000)⟩, ⟨37, true, (64227/200000)⟩, ⟨357, true, (190837/1000000)⟩, ⟨67, true, (26077/250000)⟩, ⟨47, true, (166367/1000000)⟩, ⟨167, true, (3937/40000)⟩, ⟨17, true, (18297/100000)⟩, ⟨569, true, (40561/125000)⟩, ⟨356, true, (9713/62500)⟩, ⟨157, true, (113527/1000000)⟩, ⟨456, true, (27119/250000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 17, 22, 26, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [22, 16, 13, 42, 43, 17, 5], ⟨467, true, (8083/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [22, 30, 7, 1, 4, 8], ⟨17, true, (184867/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [23, 31, 8, 2, 37, 34], ⟨157, true, (56857/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [23, 7, 37, 18, 24, 35], ⟨146, false, (307491/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [5, 16, 37, 38, 7, 12], ⟨36, true, (125529/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [6, 17, 38, 39, 42, 5], ⟨346, true, (83239/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 18, 39, 40, 41, 15], ⟨356, true, (156301/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 19, 6, 36, 37, 34, 21], ⟨579, true, (64003/500000)⟩⟩]
def state17 : List Endpoint := [⟨579, true, (64003/500000)⟩, ⟨356, true, (156301/1000000)⟩, ⟨346, true, (83239/500000)⟩, ⟨36, true, (125529/1000000)⟩, ⟨146, false, (307491/500000)⟩, ⟨157, true, (56857/500000)⟩, ⟨17, true, (184867/1000000)⟩, ⟨467, true, (8083/62500)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 30, [3, 51, 2], ⟨34, true, (385007/1000000)⟩⟩, ⟨.polynomial 18, [4, 19, 42], ⟨37, true, (322837/1000000)⟩⟩, ⟨.polynomial 19, [21, 8, 39], ⟨14, true, (222117/500000)⟩⟩, ⟨.polynomial 22, [13, 3, 36], ⟨569, true, (162423/500000)⟩⟩, ⟨.polynomial 23, [15, 45, 2, 46, 13], ⟨36, true, (12583/100000)⟩⟩, ⟨.polynomial 24, [16, 42, 2, 19, 34], ⟨17, true, (92741/500000)⟩⟩, ⟨.polynomial 26, [48, 25, 47, 3, 20, 57, 38], ⟨167, true, (99171/1000000)⟩⟩, ⟨.polynomial 8, [59, 21, 46, 18, 57, 52, 35], ⟨47, true, (83551/500000)⟩⟩]
def state18 : List Endpoint := [⟨47, true, (83551/500000)⟩, ⟨167, true, (99171/1000000)⟩, ⟨17, true, (92741/500000)⟩, ⟨36, true, (12583/100000)⟩, ⟨569, true, (162423/500000)⟩, ⟨14, true, (222117/500000)⟩, ⟨37, true, (322837/1000000)⟩, ⟨34, true, (385007/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 27, [59, 22, 15, 19, 0, 50, 37], ⟨67, true, (105379/1000000)⟩⟩, ⟨.polynomial 31, [8, 14, 54, 59, 20, 48, 40], ⟨357, true, (191963/1000000)⟩⟩, ⟨.polynomial 11, [5, 61, 12], ⟨34, true, (96327/250000)⟩⟩, ⟨.polynomial 25, [6, 2, 52], ⟨37, true, (324209/1000000)⟩⟩, ⟨.polynomial 12, [4, 6, 49], ⟨14, true, (27849/62500)⟩⟩, ⟨.polynomial 13, [63, 7, 18], ⟨15, true, (98049/250000)⟩⟩, ⟨.polynomial 28, [56, 55, 7], ⟨137, true, (285171/1000000)⟩⟩, ⟨.polynomial 14, [52, 22, 8], ⟨146, true, (321499/1000000)⟩⟩]
def state19 : List Endpoint := [⟨146, true, (321499/1000000)⟩, ⟨137, true, (285171/1000000)⟩, ⟨15, true, (98049/250000)⟩, ⟨14, true, (27849/62500)⟩, ⟨37, true, (324209/1000000)⟩, ⟨34, true, (96327/250000)⟩, ⟨357, true, (191963/1000000)⟩, ⟨67, true, (105379/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 29, [21, 26, 9], ⟨156, true, (12669/40000)⟩⟩, ⟨.polynomial 15, [3], ⟨13, true, (98049/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [50, 20, 69, 13, 68, 8, 57], ⟨567, true, (20793/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [50, 56, 13, 11, 1, 48], ⟨137, false, (525291/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [50, 25, 14, 70, 9, 66, 65], ⟨347, true, (124501/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [51, 26, 15, 71, 72, 46, 5], ⟨467, true, (129547/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [51, 59, 7, 1, 4, 9], ⟨17, true, (93293/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [52, 60, 8, 2, 66, 63], ⟨157, true, (113819/1000000)⟩⟩]
def state20 : List Endpoint := [⟨157, true, (113819/1000000)⟩, ⟨17, true, (93293/500000)⟩, ⟨467, true, (129547/1000000)⟩, ⟨347, true, (124501/500000)⟩, ⟨137, false, (525291/1000000)⟩, ⟨567, true, (20793/200000)⟩, ⟨13, true, (98049/250000)⟩, ⟨156, true, (12669/40000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨157, true, (113819/1000000)⟩, ⟨17, true, (93293/500000)⟩, ⟨467, true, (129547/1000000)⟩, ⟨347, true, (124501/500000)⟩, ⟨137, false, (525291/1000000)⟩, ⟨567, true, (20793/200000)⟩, ⟨13, true, (98049/250000)⟩, ⟨156, true, (12669/40000)⟩, ⟨137, true, (285171/1000000)⟩, ⟨37, true, (324209/1000000)⟩, ⟨357, true, (191963/1000000)⟩, ⟨67, true, (105379/1000000)⟩, ⟨47, true, (83551/500000)⟩, ⟨167, true, (99171/1000000)⟩, ⟨569, true, (162423/500000)⟩, ⟨356, true, (156301/1000000)⟩, ⟨456, true, (27119/250000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 14, 15, 16, 17, 20, 25, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [19, 7, 33, 15, 20, 31], ⟨146, false, (614089/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [5, 14, 33, 34, 7, 10], ⟨36, true, (25367/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [6, 15, 34, 35, 38, 5], ⟨346, true, (166953/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 16, 35, 36, 37, 13], ⟨356, true, (31371/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 17, 6, 32, 33, 30, 18], ⟨579, true, (128111/1000000)⟩⟩, ⟨.polynomial 30, [3, 47, 2], ⟨34, true, (96697/250000)⟩⟩, ⟨.polynomial 18, [4, 17, 38], ⟨37, true, (162607/500000)⟩⟩, ⟨.polynomial 19, [19, 8, 35], ⟨14, true, (13959/31250)⟩⟩]
def state21 : List Endpoint := [⟨14, true, (13959/31250)⟩, ⟨37, true, (162607/500000)⟩, ⟨34, true, (96697/250000)⟩, ⟨579, true, (128111/1000000)⟩, ⟨356, true, (31371/200000)⟩, ⟨346, true, (166953/1000000)⟩, ⟨36, true, (25367/200000)⟩, ⟨146, false, (614089/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 22, [13, 3, 32], ⟨569, true, (81269/250000)⟩⟩, ⟨.polynomial 23, [15, 41, 2, 42, 13], ⟨36, true, (127013/1000000)⟩⟩, ⟨.polynomial 24, [16, 38, 2, 18, 30], ⟨17, true, (37389/200000)⟩⟩, ⟨.polynomial 26, [44, 23, 43, 3, 19, 53, 34], ⟨167, true, (99607/1000000)⟩⟩, ⟨.polynomial 8, [55, 20, 42, 18, 53, 48, 31], ⟨47, true, (6701/40000)⟩⟩, ⟨.polynomial 27, [55, 21, 15, 19, 0, 46, 33], ⟨67, true, (53/500)⟩⟩, ⟨.polynomial 31, [8, 14, 50, 55, 20, 44, 36], ⟨357, true, (192619/1000000)⟩⟩, ⟨.polynomial 11, [5, 57, 12], ⟨34, true, (193483/500000)⟩⟩]
def state22 : List Endpoint := [⟨34, true, (193483/500000)⟩, ⟨357, true, (192619/1000000)⟩, ⟨67, true, (53/500)⟩, ⟨47, true, (6701/40000)⟩, ⟨167, true, (99607/1000000)⟩, ⟨17, true, (37389/200000)⟩, ⟨36, true, (127013/1000000)⟩, ⟨569, true, (81269/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 25, [6, 2, 48], ⟨37, true, (326013/1000000)⟩⟩, ⟨.polynomial 12, [4, 6, 45], ⟨14, true, (44747/100000)⟩⟩, ⟨.polynomial 13, [59, 7, 18], ⟨15, true, (98441/250000)⟩⟩, ⟨.polynomial 28, [52, 51, 7], ⟨137, true, (285607/1000000)⟩⟩, ⟨.polynomial 14, [48, 22, 8], ⟨146, true, (161077/500000)⟩⟩, ⟨.polynomial 29, [21, 26, 9], ⟨156, true, (317391/1000000)⟩⟩, ⟨.polynomial 15, [3], ⟨13, true, (98441/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [46, 20, 65, 13, 64, 8, 53], ⟨567, true, (52019/500000)⟩⟩]
def state23 : List Endpoint := [⟨567, true, (52019/500000)⟩, ⟨13, true, (98441/250000)⟩, ⟨156, true, (317391/1000000)⟩, ⟨146, true, (161077/500000)⟩, ⟨137, true, (285607/1000000)⟩, ⟨15, true, (98441/250000)⟩, ⟨14, true, (44747/100000)⟩, ⟨37, true, (326013/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [46, 52, 13, 11, 1, 44], ⟨137, false, (104921/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [46, 25, 14, 66, 9, 62, 61], ⟨347, true, (24933/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [47, 26, 15, 67, 68, 42, 5], ⟨467, true, (64837/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [47, 55, 7, 1, 4, 9], ⟨17, true, (46897/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [48, 56, 8, 2, 62, 59], ⟨157, true, (113881/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [48, 7, 62, 25, 49, 60], ⟨146, false, (122707/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [5, 18, 62, 63, 7, 13], ⟨36, true, (127599/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [6, 19, 63, 64, 67, 5], ⟨346, true, (167229/1000000)⟩⟩]
def state24 : List Endpoint := [⟨346, true, (167229/1000000)⟩, ⟨36, true, (127599/1000000)⟩, ⟨146, false, (122707/200000)⟩, ⟨157, true, (113881/1000000)⟩, ⟨17, true, (46897/250000)⟩, ⟨467, true, (64837/500000)⟩, ⟨347, true, (24933/100000)⟩, ⟨137, false, (104921/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨346, true, (167229/1000000)⟩, ⟨36, true, (127599/1000000)⟩, ⟨146, false, (122707/200000)⟩, ⟨157, true, (113881/1000000)⟩, ⟨17, true, (46897/250000)⟩, ⟨467, true, (64837/500000)⟩, ⟨137, false, (104921/200000)⟩, ⟨567, true, (52019/500000)⟩, ⟨13, true, (98441/250000)⟩, ⟨137, true, (285607/1000000)⟩, ⟨357, true, (192619/1000000)⟩, ⟨67, true, (53/500)⟩, ⟨47, true, (6701/40000)⟩, ⟨167, true, (99607/1000000)⟩, ⟨569, true, (81269/250000)⟩, ⟨456, true, (27119/250000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 17, 18, 19, 20, 23, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [6, 13, 31, 32, 33, 10], ⟨356, true, (19647/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 14, 6, 28, 29, 26, 15], ⟨579, true, (64089/500000)⟩⟩, ⟨.polynomial 30, [3, 43, 2], ⟨34, true, (96957/250000)⟩⟩, ⟨.polynomial 18, [4, 14, 34], ⟨37, true, (326599/1000000)⟩⟩, ⟨.polynomial 19, [16, 8, 31], ⟨14, true, (448113/1000000)⟩⟩, ⟨.polynomial 22, [12, 3, 28], ⟨569, true, (10163/31250)⟩⟩, ⟨.polynomial 23, [14, 37, 2, 38, 12], ⟨36, true, (127703/1000000)⟩⟩, ⟨.polynomial 24, [15, 34, 2, 16, 26], ⟨17, true, (93899/500000)⟩⟩]
def state25 : List Endpoint := [⟨17, true, (93899/500000)⟩, ⟨36, true, (127703/1000000)⟩, ⟨569, true, (10163/31250)⟩, ⟨14, true, (448113/1000000)⟩, ⟨37, true, (326599/1000000)⟩, ⟨34, true, (96957/250000)⟩, ⟨579, true, (64089/500000)⟩, ⟨356, true, (19647/125000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 26, [40, 20, 39, 3, 17, 49, 30], ⟨167, true, (4993/50000)⟩⟩, ⟨.polynomial 8, [51, 18, 38, 17, 49, 44, 27], ⟨47, true, (167771/1000000)⟩⟩, ⟨.polynomial 27, [51, 19, 15, 18, 0, 42, 29], ⟨67, true, (106361/1000000)⟩⟩, ⟨.polynomial 31, [8, 14, 46, 51, 19, 40, 32], ⟨357, true, (96501/500000)⟩⟩, ⟨.polynomial 11, [5, 53, 12], ⟨34, true, (96983/250000)⟩⟩, ⟨.polynomial 25, [6, 2, 44], ⟨37, true, (40883/125000)⟩⟩, ⟨.polynomial 12, [4, 6, 41], ⟨14, true, (448569/1000000)⟩⟩, ⟨.polynomial 13, [55, 7, 18], ⟨15, true, (394679/1000000)⟩⟩]
def state26 : List Endpoint := [⟨15, true, (394679/1000000)⟩, ⟨14, true, (448569/1000000)⟩, ⟨37, true, (40883/125000)⟩, ⟨34, true, (96983/250000)⟩, ⟨357, true, (96501/500000)⟩, ⟨67, true, (106361/1000000)⟩, ⟨47, true, (167771/1000000)⟩, ⟨167, true, (4993/50000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 28, [48, 47, 7], ⟨137, true, (14293/50000)⟩⟩, ⟨.polynomial 14, [44, 22, 8], ⟨146, true, (161267/500000)⟩⟩, ⟨.polynomial 29, [21, 25, 9], ⟨156, true, (317779/1000000)⟩⟩, ⟨.polynomial 15, [3], ⟨13, true, (394679/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [42, 20, 61, 13, 60, 8, 49], ⟨567, true, (1301/12500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [42, 48, 13, 11, 1, 40], ⟨137, false, (262103/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [42, 25, 14, 62, 9, 58, 57], ⟨347, true, (249521/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [43, 26, 15, 63, 64, 38, 5], ⟨467, true, (129747/1000000)⟩⟩]
def state27 : List Endpoint := [⟨467, true, (129747/1000000)⟩, ⟨347, true, (249521/1000000)⟩, ⟨137, false, (262103/500000)⟩, ⟨567, true, (1301/12500)⟩, ⟨13, true, (394679/1000000)⟩, ⟨156, true, (317779/1000000)⟩, ⟨146, true, (161267/500000)⟩, ⟨137, true, (14293/50000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [43, 51, 7, 1, 4, 9], ⟨17, true, (188173/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [44, 52, 8, 2, 58, 55], ⟨157, true, (28479/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [44, 7, 58, 25, 45, 56], ⟨146, false, (306607/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [5, 18, 58, 59, 7, 13], ⟨36, true, (25609/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [6, 19, 59, 60, 63, 5], ⟨346, true, (167391/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 20, 60, 61, 62, 17], ⟨356, true, (39341/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 21, 6, 57, 58, 55, 24], ⟨579, true, (128217/1000000)⟩⟩, ⟨.polynomial 30, [3, 72, 2], ⟨34, true, (97109/250000)⟩⟩]
def state28 : List Endpoint := [⟨34, true, (97109/250000)⟩, ⟨579, true, (128217/1000000)⟩, ⟨356, true, (39341/250000)⟩, ⟨346, true, (167391/1000000)⟩, ⟨36, true, (25609/200000)⟩, ⟨146, false, (306607/500000)⟩, ⟨157, true, (28479/250000)⟩, ⟨17, true, (188173/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨34, true, (97109/250000)⟩, ⟨579, true, (128217/1000000)⟩, ⟨356, true, (39341/250000)⟩, ⟨346, true, (167391/1000000)⟩, ⟨36, true, (25609/200000)⟩, ⟨157, true, (28479/250000)⟩, ⟨17, true, (188173/1000000)⟩, ⟨467, true, (129747/1000000)⟩, ⟨137, false, (262103/500000)⟩, ⟨567, true, (1301/12500)⟩, ⟨13, true, (394679/1000000)⟩, ⟨137, true, (14293/50000)⟩, ⟨67, true, (106361/1000000)⟩, ⟨47, true, (167771/1000000)⟩, ⟨456, true, (27119/250000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 15, 21, 22, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 18, [4, 12, 30], ⟨37, true, (163703/500000)⟩⟩, ⟨.polynomial 19, [14, 7, 27], ⟨14, true, (28059/62500)⟩⟩, ⟨.polynomial 22, [11, 3, 24], ⟨569, true, (325297/1000000)⟩⟩, ⟨.polynomial 23, [13, 33, 2, 34, 11], ⟨36, true, (25621/200000)⟩⟩, ⟨.polynomial 24, [14, 30, 2, 15, 22], ⟨17, true, (37659/200000)⟩⟩, ⟨.polynomial 26, [36, 18, 35, 3, 16, 45, 26], ⟨167, true, (100007/1000000)⟩⟩, ⟨.polynomial 8, [47, 17, 34, 16, 45, 40, 23], ⟨47, true, (83957/500000)⟩⟩, ⟨.polynomial 27, [47, 18, 14, 17, 0, 38, 25], ⟨67, true, (106571/1000000)⟩⟩]
def state29 : List Endpoint := [⟨67, true, (106571/1000000)⟩, ⟨47, true, (83957/500000)⟩, ⟨167, true, (100007/1000000)⟩, ⟨17, true, (37659/200000)⟩, ⟨36, true, (25621/200000)⟩, ⟨569, true, (325297/1000000)⟩, ⟨14, true, (28059/62500)⟩, ⟨37, true, (163703/500000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 31, [8, 13, 42, 47, 18, 36, 28], ⟨357, true, (7729/40000)⟩⟩, ⟨.polynomial 11, [5, 49, 12], ⟨34, true, (24281/62500)⟩⟩, ⟨.polynomial 25, [6, 2, 40], ⟨37, true, (81919/250000)⟩⟩, ⟨.polynomial 12, [4, 6, 37], ⟨14, true, (449209/1000000)⟩⟩, ⟨.polynomial 13, [51, 7, 17], ⟨15, true, (395211/1000000)⟩⟩, ⟨.polynomial 28, [44, 43, 7], ⟨137, true, (286007/1000000)⟩⟩, ⟨.polynomial 14, [40, 21, 8], ⟨146, true, (161377/500000)⟩⟩, ⟨.polynomial 29, [20, 24, 9], ⟨156, true, (318003/1000000)⟩⟩]
def state30 : List Endpoint := [⟨156, true, (318003/1000000)⟩, ⟨146, true, (161377/500000)⟩, ⟨137, true, (286007/1000000)⟩, ⟨15, true, (395211/1000000)⟩, ⟨14, true, (449209/1000000)⟩, ⟨37, true, (81919/250000)⟩, ⟨34, true, (24281/62500)⟩, ⟨357, true, (7729/40000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 15, [3], ⟨13, true, (395211/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [38, 20, 57, 13, 56, 8, 45], ⟨567, true, (20821/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [38, 44, 13, 11, 1, 36], ⟨137, false, (523973/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [38, 24, 14, 58, 9, 54, 53], ⟨347, true, (249633/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [39, 25, 15, 59, 60, 34, 5], ⟨467, true, (12979/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,4, true⟩, [39, 47, 7, 1, 11, 41], ⟨47, false, (193083/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [40, 48, 8, 2, 5, 10], ⟨17, true, (94257/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [41, 49, 9, 3, 38, 39], ⟨457, false, (4123/20000)⟩⟩]
def state31 : List Endpoint := [⟨457, false, (4123/20000)⟩, ⟨17, true, (94257/500000)⟩, ⟨47, false, (193083/500000)⟩, ⟨467, true, (12979/100000)⟩, ⟨347, true, (249633/1000000)⟩, ⟨137, false, (523973/1000000)⟩, ⟨567, true, (20821/200000)⟩, ⟨13, true, (395211/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [42, 50, 10, 4, 56, 53], ⟨157, true, (113937/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [42, 9, 56, 27, 43, 54], ⟨146, false, (306513/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [7, 20, 56, 57, 9, 15], ⟨36, true, (25661/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [8, 21, 57, 58, 61, 7], ⟨346, true, (33497/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [9, 22, 58, 59, 60, 19], ⟨356, true, (157473/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 23, 8, 55, 56, 53, 26], ⟨579, true, (1603/12500)⟩⟩, ⟨.polynomial 30, [3, 70, 2], ⟨34, true, (38879/100000)⟩⟩, ⟨.polynomial 18, [4, 23, 61], ⟨37, true, (81969/250000)⟩⟩]
def state32 : List Endpoint := [⟨37, true, (81969/250000)⟩, ⟨34, true, (38879/100000)⟩, ⟨579, true, (1603/12500)⟩, ⟨356, true, (157473/1000000)⟩, ⟨346, true, (33497/200000)⟩, ⟨36, true, (25661/200000)⟩, ⟨146, false, (306513/500000)⟩, ⟨157, true, (113937/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨37, true, (81969/250000)⟩, ⟨34, true, (38879/100000)⟩, ⟨579, true, (1603/12500)⟩, ⟨356, true, (157473/1000000)⟩, ⟨346, true, (33497/200000)⟩, ⟨157, true, (113937/1000000)⟩, ⟨457, false, (4123/20000)⟩, ⟨17, true, (94257/500000)⟩, ⟨47, false, (193083/500000)⟩, ⟨467, true, (12979/100000)⟩, ⟨137, false, (523973/1000000)⟩, ⟨567, true, (20821/200000)⟩, ⟨13, true, (395211/1000000)⟩, ⟨137, true, (286007/1000000)⟩, ⟨47, true, (83957/500000)⟩, ⟨167, true, (100007/1000000)⟩, ⟨456, true, (27119/250000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 13, 14, 15, 18, 25, 26, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 19, [14, 7, 27], ⟨14, true, (112357/250000)⟩⟩, ⟨.polynomial 32, [40, 8, 6], ⟨15, true, (395451/1000000)⟩⟩, ⟨.polynomial 33, [20, 5, 33], ⟨156, false, (313011/500000)⟩⟩, ⟨.polynomial 20, [30, 12, 18], ⟨146, true, (322797/1000000)⟩⟩, ⟨.polynomial 22, [15, 6, 27], ⟨569, true, (65069/200000)⟩⟩, ⟨.polynomial 23, [17, 35, 5, 36, 15], ⟨36, true, (6417/50000)⟩⟩, ⟨.polynomial 34, [18, 2, 5, 37, 25], ⟨16, true, (38647/200000)⟩⟩, ⟨.polynomial 24, [19, 34, 6, 20, 26], ⟨17, true, (37717/200000)⟩⟩]
def state33 : List Endpoint := [⟨17, true, (37717/200000)⟩, ⟨16, true, (38647/200000)⟩, ⟨36, true, (6417/50000)⟩, ⟨569, true, (65069/200000)⟩, ⟨146, true, (322797/1000000)⟩, ⟨156, false, (313011/500000)⟩, ⟨15, true, (395451/1000000)⟩, ⟨14, true, (112357/250000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 35, [20, 33, 46, 40, 28], ⟨139, true, (76741/500000)⟩⟩, ⟨.polynomial 36, [43, 34, 0, 38, 27], ⟨149, true, (95263/1000000)⟩⟩, ⟨.polynomial 26, [41, 24, 40, 9, 23, 50, 32], ⟨167, true, (100093/1000000)⟩⟩, ⟨.polynomial 37, [52, 42, 27, 23, 51, 43, 30], ⟨56, true, (34899/250000)⟩⟩, ⟨.polynomial 8, [53, 25, 40, 24, 51, 46, 30], ⟨47, true, (83999/500000)⟩⟩, ⟨.polynomial 31, [14, 18, 47, 52, 25, 41, 34], ⟨357, true, (38671/200000)⟩⟩, ⟨.polynomial 38, [12, 37, 7, 16, 2, 38, 11], ⟨79, true, (119069/1000000)⟩⟩, ⟨.polynomial 11, [9, 55, 19], ⟨34, true, (15553/40000)⟩⟩]
def state34 : List Endpoint := [⟨34, true, (15553/40000)⟩, ⟨79, true, (119069/1000000)⟩, ⟨357, true, (38671/200000)⟩, ⟨47, true, (83999/500000)⟩, ⟨56, true, (34899/250000)⟩, ⟨167, true, (100093/1000000)⟩, ⟨149, true, (95263/1000000)⟩, ⟨139, true, (76741/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 39, [24, 55, 22], ⟨45, false, (124829/250000)⟩⟩, ⟨.polynomial 12, [4, 9, 44], ⟨14, true, (449583/1000000)⟩⟩, ⟨.polynomial 40, [5, 3, 44], ⟨49, true, (380067/1000000)⟩⟩, ⟨.polynomial 13, [58, 11, 24], ⟨15, true, (197761/500000)⟩⟩, ⟨.polynomial 41, [59, 5, 22], ⟨59, true, (340309/1000000)⟩⟩, ⟨.polynomial 28, [52, 51, 10], ⟨137, true, (286093/1000000)⟩⟩, ⟨.polynomial 14, [49, 31, 11], ⟨146, true, (322883/1000000)⟩⟩, ⟨.polynomial 15, [3], ⟨13, true, (197761/500000)⟩⟩]
def state35 : List Endpoint := [⟨13, true, (197761/500000)⟩, ⟨146, true, (322883/1000000)⟩, ⟨137, true, (286093/1000000)⟩, ⟨59, true, (340309/1000000)⟩, ⟨15, true, (197761/500000)⟩, ⟨49, true, (380067/1000000)⟩, ⟨14, true, (449583/1000000)⟩, ⟨45, false, (124829/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [46, 28, 64, 18, 63, 10, 52], ⟨567, true, (104119/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [46, 52, 17, 12, 1, 44], ⟨137, false, (523837/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [46, 31, 18, 65, 10, 61, 60], ⟨347, true, (124849/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,1, true⟩, [46, 4, 58, 31, 3, 9], ⟨16, true, (38681/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [47, 55, 6, 1, 4, 10], ⟨17, true, (188713/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [3, 18, 59, 60, 63, 2], ⟨346, true, (8377/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [4, 19, 60, 61, 62, 16], ⟨356, true, (157537/1000000)⟩⟩]
def state36 : List Endpoint := [⟨356, true, (157537/1000000)⟩, ⟨346, true, (8377/50000)⟩, ⟨17, true, (188713/1000000)⟩, ⟨16, true, (38681/200000)⟩, ⟨347, true, (124849/500000)⟩, ⟨137, false, (523837/1000000)⟩, ⟨567, true, (104119/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-197761/500000),[])]
def factor1 : Polynomial := [((-125171/250000),[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])]
def factor2 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-380067/1000000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-340309/1000000),[])]
def factor4 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-197761/500000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor7 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-347/500),[])]
def factor8 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor9 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-95263/1000000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-65069/200000),[])]
def factor12 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-38681/200000),[])]
def factor13 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-8377/50000),[])]
def factor14 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-279/1000),[])]
def factor15 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-188713/1000000),[])]
def factor16 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-124849/500000),[])]
def factor17 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-104119/1000000),[])]
def factor19 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-157537/1000000),[])]
def factor20 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-38671/200000),[])]
def factor21 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-322883/1000000),[])]
def factor22 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2]),(-1,[4])]
def factor25 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-286093/1000000),[])]
def factor26 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state36, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (197761/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((197761/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨45, false, (124829/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,4,5)) ≤ (((124829/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (380067/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((380067/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (340309/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((340309/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨15, true, (197761/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((197761/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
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
  · have he := hb (⟨135, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (95263/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((95263/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (65069/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((65069/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (38681/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((38681/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (8377/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((8377/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (188713/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((188713/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (124849/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((124849/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (104119/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((104119/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (157537/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((157537/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (38671/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((38671/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (322883/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((322883/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨137, true, (286093/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((286093/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(10631/25000)), ((31/251),(260199/500000)), ((27949/50000),(220/251)), ((550017/1000000),(220/251)), ((27949/50000),(220/251)), ((14369/25000),(220/251)), ((131121/500000),(706941/1000000)), ((31/251),(138403/250000)), ((125309/500000),(110777/200000)), ((517051/1000000),(156699/200000)), ((181807/250000),1), ((31/251),(31657/55000)), ((31/251),(488233/1000000)), ((46299/62500),1)]

def box0 : Box := [((31/251),(10631/25000)), ((31/251),(31657/55000)), ((525269/1000000),(220/251)), ((255657/500000),(220/251)), ((511767/1000000),(220/251)), ((14369/25000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((31/251),(488233/1000000)), ((635273/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(10631/25000)⟩, ⟨0,2,true,(525269/1000000)⟩, ⟨0,5,true,(14369/25000)⟩, ⟨1,3,true,(255657/500000)⟩, ⟨2,13,true,(551469/1000000)⟩, ⟨3,4,true,(511767/1000000)⟩, ⟨3,12,false,(488233/1000000)⟩, ⟨3,13,true,(635273/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(10631/25000)), ((31/251),(31657/55000)), ((525269/1000000),(220/251)), ((550017/1000000),(220/251)), ((27949/50000),(220/251)), ((14369/25000),(220/251)), ((31/251),(220/251)), ((31/251),(567929/1000000)), ((31/251),(220/251)), ((31/251),(220/251)), ((698267/1000000),1), ((31/251),(31657/55000)), ((31/251),(488233/1000000)), ((46299/62500),1)]
def cutGroup1 : List Cut := [⟨4,4,true,(525269/1000000)⟩, ⟨5,10,true,(698267/1000000)⟩, ⟨6,3,true,(66133/125000)⟩, ⟨7,4,true,(27949/50000)⟩, ⟨8,3,true,(550017/1000000)⟩, ⟨9,13,true,(328971/500000)⟩, ⟨10,13,true,(46299/62500)⟩, ⟨11,7,false,(567929/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(10631/25000)), ((31/251),(558181/1000000)), ((525269/1000000),(220/251)), ((550017/1000000),(220/251)), ((27949/50000),(220/251)), ((14369/25000),(220/251)), ((5137/20000),(76353/100000)), ((31/251),(567929/1000000)), ((125309/500000),(741787/1000000)), ((370523/1000000),(220/251)), ((698267/1000000),1), ((31/251),(31657/55000)), ((31/251),(488233/1000000)), ((46299/62500),1)]
def cutGroup2 : List Cut := [⟨12,6,true,(5137/20000)⟩, ⟨13,6,false,(765373/1000000)⟩, ⟨14,1,false,(558181/1000000)⟩, ⟨14,9,true,(370523/1000000)⟩, ⟨15,8,true,(125309/500000)⟩, ⟨16,8,false,(827807/1000000)⟩, ⟨17,6,false,(76353/100000)⟩, ⟨18,8,false,(741787/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(10631/25000)), ((31/251),(558181/1000000)), ((27949/50000),(220/251)), ((550017/1000000),(220/251)), ((27949/50000),(220/251)), ((14369/25000),(220/251)), ((5137/20000),(359479/500000)), ((31/251),(138403/250000)), ((125309/500000),(110777/200000)), ((120057/250000),(156699/200000)), ((181807/250000),1), ((31/251),(31657/55000)), ((31/251),(488233/1000000)), ((46299/62500),1)]
def cutGroup3 : List Cut := [⟨19,6,false,(359479/500000)⟩, ⟨20,8,false,(34157/50000)⟩, ⟨21,7,false,(138403/250000)⟩, ⟨22,9,false,(156699/200000)⟩, ⟨23,8,false,(110777/200000)⟩, ⟨23,9,true,(120057/250000)⟩, ⟨24,2,true,(27949/50000)⟩, ⟨5,10,true,(181807/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def cutGroup4 : List Cut := [⟨14,1,false,(260199/500000)⟩, ⟨25,9,true,(517051/1000000)⟩, ⟨26,6,true,(131121/500000)⟩, ⟨17,6,false,(706941/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state36, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hEHP hEHQ hAFP hAFQ hAEP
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
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  exact coordinate_bounds p hs hstate36


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (7,4,0) false, Bracket.fact (6,2,1) false, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-1578933111/10000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((3019262109217/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((45387507153/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-119650663/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-4092774440399/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-44477456399727/690250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-13241502549503/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((203985680392763/3465055000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-5305979783/137500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,7,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb15 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: tb9
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht9 (by rfl)
  exact ht15

def seeds : List Endpoint := [⟨137, false, (629138932963/1255000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨34, false, (1292719811/1575025000)⟩, ⟨25, false, (2107848657181/3137500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (46166433727/200000000000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (282305189/1575025000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27949/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,7) false (629138932963/1255000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((629138932963/1255000000000))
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
    cap_seed hs (0,3,7) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (1292719811/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((1292719811/1575025000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (2107848657181/3137500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((2107848657181/3137500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (46166433727/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-46166433727/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (282305189/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-282305189/1575025000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (27949/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-27949/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (1,[346, 137]), (-1,[347, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(-1,[37, 157]), (-1,[57, 137]), (1,[17, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (-1,[137, 45]), (1,[347, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C14

namespace C15
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C15

namespace C16
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (-1,[14, 137]), (1,[17, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [[(-1,[46, 137]), (-1,[467, 13]), (1,[67, 134]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 4 3 1 6 7
def clause : Clause := [[(-1,[136, 47]), (1,[167, 34]), (-1,[367, 14]), (-1,[137, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨1,0,3,4,6⟩
def clause : Clause := [[(-1,[13, 146]), (-1,[14, 136]), (1,[16, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 9 0 5 1 6
def clause : Clause := [[(-1,[15, 679]), (1,[156, 79]), (-1,[16, 579]), (-1,[56, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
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
    signed_clause hs C14.terms (by simpa [C14.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C15.terms (by
      have h := p.upper_area.1
      norm_num [C15.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [2, 20, 15], ⟨347, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [2, 21, 15], ⟨357, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [39, 32, 38, 37, 9], ⟨13, true, (29/250)⟩⟩, ⟨.polynomial 3, [29, 22, 28, 24, 3], ⟨346, true, (17157/100000)⟩⟩, ⟨.polynomial 4, [27, 23, 26, 25, 4], ⟨356, true, (73/500)⟩⟩, ⟨.polynomial 5, [28, 20, 25, 23, 7], ⟨157, true, (2259/20000)⟩⟩, ⟨.polynomial 6, [39, 0, 35, 26, 4], ⟨17, true, (14237/125000)⟩⟩, ⟨.polynomial 7, [33, 36, 22, 42, 27, 39, 10], ⟨347, true, (252329/1000000)⟩⟩]
def state0 : List Endpoint := [⟨347, true, (252329/1000000)⟩, ⟨17, true, (14237/125000)⟩, ⟨157, true, (2259/20000)⟩, ⟨356, true, (73/500)⟩, ⟨346, true, (17157/100000)⟩, ⟨13, true, (29/250)⟩, ⟨357, false, (100899/200000)⟩, ⟨347, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [34, 37, 23, 43, 28, 40, 7], ⟨15, true, (330101/1000000)⟩⟩, ⟨.polynomial 8, [41, 29, 26, 6, 38, 35, 10], ⟨47, true, (71499/500000)⟩⟩, ⟨.polynomial 9, [45, 25, 39, 36, 43, 28, 14], ⟨357, true, (100257/500000)⟩⟩, ⟨.polynomial 10, [38, 21, 29, 30, 37, 23, 12], ⟨467, true, (19969/200000)⟩⟩, ⟨.polynomial 11, [14, 8, 33], ⟨146, false, (24477/40000)⟩⟩, ⟨.polynomial 12, [28, 1, 23], ⟨146, true, (57169/200000)⟩⟩, ⟨.polynomial 13, [8, 26, 24], ⟨156, true, (5979/20000)⟩⟩, ⟨.polynomial 14, [6], ⟨13, true, (330101/1000000)⟩⟩]
def state1 : List Endpoint := [⟨13, true, (330101/1000000)⟩, ⟨156, true, (5979/20000)⟩, ⟨146, true, (57169/200000)⟩, ⟨146, false, (24477/40000)⟩, ⟨467, true, (19969/200000)⟩, ⟨357, true, (100257/500000)⟩, ⟨47, true, (71499/500000)⟩, ⟨15, true, (330101/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [42], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [23, 13, 48, 51, 46, 6, 34], ⟨567, true, (52591/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [23, 37, 46, 52, 50, 45, 35], ⟨456, true, (109783/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [22, 13, 12, 48, 50, 0, 5], ⟨467, true, (12307/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [21, 5, 41, 15, 55, 4], ⟨36, true, (14287/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [22, 15, 41, 10, 5, 12], ⟨17, true, (73807/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [22, 32, 41, 43, 48, 14], ⟨346, true, (87779/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [23, 33, 42, 44, 46, 12], ⟨356, true, (82973/500000)⟩⟩]
def state2 : List Endpoint := [⟨356, true, (82973/500000)⟩, ⟨346, true, (87779/500000)⟩, ⟨17, true, (73807/500000)⟩, ⟨36, true, (14287/125000)⟩, ⟨467, true, (12307/100000)⟩, ⟨456, true, (109783/1000000)⟩, ⟨567, true, (52591/500000)⟩, ⟨145, false, (153/500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [11, 34, 4, 39, 40, 37, 35], ⟨579, true, (30317/250000)⟩⟩, ⟨.polynomial 16, [4, 53, 44], ⟨37, true, (37537/125000)⟩⟩, ⟨.polynomial 17, [16, 4, 41], ⟨14, true, (95903/250000)⟩⟩, ⟨.polynomial 18, [42, 7, 37], ⟨146, true, (30907/100000)⟩⟩, ⟨.polynomial 19, [22, 10, 38], ⟨156, true, (77783/250000)⟩⟩, ⟨.polynomial 20, [11, 4, 37], ⟨569, true, (6389/20000)⟩⟩, ⟨.polynomial 21, [65, 51, 14, 6, 31], ⟨36, true, (7613/62500)⟩⟩, ⟨.polynomial 22, [15, 46, 4, 51, 33], ⟨17, true, (78567/500000)⟩⟩]
def state3 : List Endpoint := [⟨17, true, (78567/500000)⟩, ⟨36, true, (7613/62500)⟩, ⟨569, true, (6389/20000)⟩, ⟨156, true, (77783/250000)⟩, ⟨146, true, (30907/100000)⟩, ⟨14, true, (95903/250000)⟩, ⟨37, true, (37537/125000)⟩, ⟨579, true, (30317/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 8, [64, 52, 49, 16, 61, 58, 33], ⟨47, true, (33143/200000)⟩⟩, ⟨.polynomial 23, [64, 53, 13, 17, 0, 54, 35], ⟨67, true, (2923/31250)⟩⟩, ⟨.polynomial 9, [69, 49, 63, 60, 8, 52, 38], ⟨357, true, (204007/1000000)⟩⟩, ⟨.polynomial 24, [2, 3, 50], ⟨14, true, (415849/1000000)⟩⟩, ⟨.polynomial 25, [65, 4, 30], ⟨15, true, (90771/250000)⟩⟩, ⟨.polynomial 14, [0], ⟨13, true, (90771/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [44, 15, 69, 7, 67, 3, 55], ⟨567, true, (52789/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [44, 58, 5, 8, 71, 66, 56], ⟨456, true, (109809/1000000)⟩⟩]
def state4 : List Endpoint := [⟨456, true, (109809/1000000)⟩, ⟨567, true, (52789/500000)⟩, ⟨13, true, (90771/250000)⟩, ⟨15, true, (90771/250000)⟩, ⟨14, true, (415849/1000000)⟩, ⟨357, true, (204007/1000000)⟩, ⟨67, true, (2923/31250)⟩, ⟨47, true, (33143/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨456, true, (109809/1000000)⟩, ⟨567, true, (52789/500000)⟩, ⟨13, true, (90771/250000)⟩, ⟨14, true, (415849/1000000)⟩, ⟨357, true, (204007/1000000)⟩, ⟨67, true, (2923/31250)⟩, ⟨47, true, (33143/200000)⟩, ⟨17, true, (78567/500000)⟩, ⟨569, true, (6389/20000)⟩, ⟨156, true, (77783/250000)⟩, ⟨146, true, (30907/100000)⟩, ⟨356, true, (82973/500000)⟩, ⟨346, true, (87779/500000)⟩, ⟨145, false, (153/500)⟩, ⟨347, true, (252329/1000000)⟩, ⟨157, true, (2259/20000)⟩, ⟨137, false, (629138932963/1255000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨34, false, (1292719811/1575025000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (282305189/1575025000)⟩, ⟨35, true, (27949/50000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 16, 17, 23, 32, 34, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 53, 55, 56, 57, 58, 59, 60, 61, 63, 64, 66, 67, 69, 71, 72, 75] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [19, 15, 7, 38, 39, 0, 10], ⟨467, true, (15931/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [19, 28, 33, 15, 3, 4], ⟨17, true, (34179/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [19, 11, 35, 13, 43, 4], ⟨36, true, (32013/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [20, 12, 36, 14, 21, 33], ⟨146, false, (151111/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [20, 29, 35, 37, 38, 8], ⟨356, true, (83297/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 30, 4, 32, 33, 31, 13], ⟨579, true, (127841/1000000)⟩⟩, ⟨.polynomial 16, [3, 11, 37], ⟨37, true, (78647/250000)⟩⟩, ⟨.polynomial 17, [13, 5, 34], ⟨14, true, (42961/100000)⟩⟩]
def state5 : List Endpoint := [⟨14, true, (42961/100000)⟩, ⟨37, true, (78647/250000)⟩, ⟨579, true, (127841/1000000)⟩, ⟨356, true, (83297/500000)⟩, ⟨146, false, (151111/250000)⟩, ⟨36, true, (32013/250000)⟩, ⟨17, true, (34179/200000)⟩, ⟨467, true, (15931/125000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 20, [9, 2, 31], ⟨569, true, (326419/1000000)⟩⟩, ⟨.polynomial 21, [50, 42, 11, 4, 26], ⟨36, true, (128321/1000000)⟩⟩, ⟨.polynomial 22, [12, 37, 2, 42, 28], ⟨17, true, (7011/40000)⟩⟩, ⟨.polynomial 26, [44, 17, 42, 3, 43, 50, 33], ⟨167, true, (99069/1000000)⟩⟩, ⟨.polynomial 8, [52, 44, 41, 14, 50, 48, 29], ⟨47, true, (33843/200000)⟩⟩, ⟨.polynomial 23, [52, 45, 12, 15, 0, 46, 31], ⟨67, true, (1568/15625)⟩⟩, ⟨.polynomial 9, [55, 41, 52, 50, 7, 44, 34], ⟨357, true, (12897/62500)⟩⟩, ⟨.polynomial 24, [2, 4, 42], ⟨14, true, (43749/100000)⟩⟩]
def state6 : List Endpoint := [⟨14, true, (43749/100000)⟩, ⟨357, true, (12897/62500)⟩, ⟨67, true, (1568/15625)⟩, ⟨47, true, (33843/200000)⟩, ⟨167, true, (99069/1000000)⟩, ⟨17, true, (7011/40000)⟩, ⟨36, true, (128321/1000000)⟩, ⟨569, true, (326419/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 25, [54, 5, 31], ⟨15, true, (15249/40000)⟩⟩, ⟨.polynomial 27, [50, 48, 5], ⟨137, true, (285069/1000000)⟩⟩, ⟨.polynomial 12, [45, 17, 6], ⟨146, true, (319517/1000000)⟩⟩, ⟨.polynomial 13, [34, 20, 7], ⟨156, true, (317597/1000000)⟩⟩, ⟨.polynomial 14, [3], ⟨13, true, (15249/40000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [43, 33, 60, 11, 59, 6, 50], ⟨567, true, (105843/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [43, 53, 8, 12, 62, 59, 51], ⟨456, true, (11013/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [42, 38, 12, 61, 62, 0, 4], ⟨467, true, (32367/250000)⟩⟩]
def state7 : List Endpoint := [⟨467, true, (32367/250000)⟩, ⟨456, true, (11013/100000)⟩, ⟨567, true, (105843/1000000)⟩, ⟨13, true, (15249/40000)⟩, ⟨156, true, (317597/1000000)⟩, ⟨146, true, (319517/1000000)⟩, ⟨137, true, (285069/1000000)⟩, ⟨15, true, (15249/40000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [42, 51, 6, 38, 3, 8], ⟨17, true, (182737/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [43, 52, 7, 39, 59, 55], ⟨157, true, (22761/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [43, 6, 59, 21, 67, 5], ⟨36, true, (131769/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [44, 7, 60, 22, 45, 57], ⟨146, false, (150949/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [44, 16, 59, 61, 62, 13], ⟨356, true, (167029/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 17, 5, 56, 57, 55, 20], ⟨579, true, (16119/125000)⟩⟩, ⟨.polynomial 16, [3, 16, 61], ⟨37, true, (325121/1000000)⟩⟩, ⟨.polynomial 17, [18, 6, 58], ⟨14, true, (55619/125000)⟩⟩]
def state8 : List Endpoint := [⟨14, true, (55619/125000)⟩, ⟨37, true, (325121/1000000)⟩, ⟨579, true, (16119/125000)⟩, ⟨356, true, (167029/1000000)⟩, ⟨146, false, (150949/250000)⟩, ⟨36, true, (131769/1000000)⟩, ⟨157, true, (22761/200000)⟩, ⟨17, true, (182737/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨14, true, (55619/125000)⟩, ⟨37, true, (325121/1000000)⟩, ⟨579, true, (16119/125000)⟩, ⟨356, true, (167029/1000000)⟩, ⟨157, true, (22761/200000)⟩, ⟨467, true, (32367/250000)⟩, ⟨567, true, (105843/1000000)⟩, ⟨13, true, (15249/40000)⟩, ⟨137, true, (285069/1000000)⟩, ⟨47, true, (33843/200000)⟩, ⟨346, true, (87779/500000)⟩, ⟨145, false, (153/500)⟩, ⟨137, false, (629138932963/1255000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨34, false, (1292719811/1575025000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (282305189/1575025000)⟩, ⟨35, true, (27949/50000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 6, 8, 10, 11, 14, 19, 44, 45, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 20, [6, 2, 19], ⟨569, true, (65559/200000)⟩⟩, ⟨.polynomial 21, [36, 28, 8, 4, 14], ⟨36, true, (65979/500000)⟩⟩, ⟨.polynomial 22, [9, 24, 2, 10, 16], ⟨17, true, (46291/250000)⟩⟩, ⟨.polynomial 26, [30, 12, 29, 3, 11, 36, 21], ⟨167, true, (101891/1000000)⟩⟩, ⟨.polynomial 7, [34, 36, 26, 39, 12, 38, 19], ⟨347, true, (253977/1000000)⟩⟩, ⟨.polynomial 8, [39, 13, 29, 12, 37, 35, 18], ⟨47, true, (172381/1000000)⟩⟩, ⟨.polynomial 23, [39, 14, 11, 13, 0, 33, 20], ⟨67, true, (6553/62500)⟩⟩, ⟨.polynomial 9, [42, 29, 39, 37, 8, 32, 23], ⟨357, true, (208079/1000000)⟩⟩]
def state9 : List Endpoint := [⟨357, true, (208079/1000000)⟩, ⟨67, true, (6553/62500)⟩, ⟨47, true, (172381/1000000)⟩, ⟨347, true, (253977/1000000)⟩, ⟨167, true, (101891/1000000)⟩, ⟨17, true, (46291/250000)⟩, ⟨36, true, (65979/500000)⟩, ⟨569, true, (65559/200000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 24, [2, 5, 30], ⟨14, true, (90109/200000)⟩⟩, ⟨.polynomial 25, [41, 6, 13], ⟨15, true, (391969/1000000)⟩⟩, ⟨.polynomial 27, [37, 36, 6], ⟨137, true, (287891/1000000)⟩⟩, ⟨.polynomial 12, [33, 16, 7], ⟨146, true, (324359/1000000)⟩⟩, ⟨.polynomial 13, [16, 18, 8], ⟨156, true, (321539/1000000)⟩⟩, ⟨.polynomial 14, [3], ⟨13, true, (391969/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [32, 24, 47, 12, 46, 6, 38], ⟨567, true, (106039/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [32, 41, 8, 13, 49, 46, 39], ⟨456, true, (55171/500000)⟩⟩]
def state10 : List Endpoint := [⟨456, true, (55171/500000)⟩, ⟨567, true, (106039/1000000)⟩, ⟨13, true, (391969/1000000)⟩, ⟨156, true, (321539/1000000)⟩, ⟨146, true, (324359/1000000)⟩, ⟨137, true, (287891/1000000)⟩, ⟨15, true, (391969/1000000)⟩, ⟨14, true, (90109/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [31, 20, 13, 48, 49, 0, 4], ⟨467, true, (65233/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [31, 39, 6, 12, 3, 8], ⟨17, true, (94787/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [32, 40, 7, 13, 46, 43], ⟨157, true, (114203/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [32, 6, 46, 22, 54, 5], ⟨36, true, (26801/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [33, 7, 47, 23, 34, 45], ⟨146, false, (603361/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [33, 17, 47, 48, 51, 16], ⟨346, true, (21983/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [34, 18, 48, 49, 50, 14], ⟨356, true, (167349/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 19, 6, 45, 46, 44, 22], ⟨579, true, (12919/100000)⟩⟩]
def state11 : List Endpoint := [⟨579, true, (12919/100000)⟩, ⟨356, true, (167349/1000000)⟩, ⟨346, true, (21983/125000)⟩, ⟨146, false, (603361/1000000)⟩, ⟨36, true, (26801/200000)⟩, ⟨157, true, (114203/1000000)⟩, ⟨17, true, (94787/500000)⟩, ⟨467, true, (65233/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 16, [4, 17, 50], ⟨37, true, (331853/1000000)⟩⟩, ⟨.polynomial 17, [19, 7, 47], ⟨14, true, (90991/200000)⟩⟩, ⟨.polynomial 20, [11, 2, 45], ⟨569, true, (328229/1000000)⟩⟩, ⟨.polynomial 28, [13, 53, 2, 54, 39], ⟨36, true, (3357/25000)⟩⟩, ⟨.polynomial 22, [14, 50, 2, 17, 42], ⟨17, true, (191023/1000000)⟩⟩, ⟨.polynomial 26, [56, 23, 55, 3, 18, 62, 47], ⟨167, true, (103703/1000000)⟩⟩, ⟨.polynomial 7, [60, 62, 52, 65, 19, 64, 45], ⟨347, true, (254743/1000000)⟩⟩, ⟨.polynomial 8, [65, 20, 55, 17, 63, 61, 44], ⟨47, true, (87049/500000)⟩⟩]
def state12 : List Endpoint := [⟨47, true, (87049/500000)⟩, ⟨347, true, (254743/1000000)⟩, ⟨167, true, (103703/1000000)⟩, ⟨17, true, (191023/1000000)⟩, ⟨36, true, (3357/25000)⟩, ⟨569, true, (328229/1000000)⟩, ⟨14, true, (90991/200000)⟩, ⟨37, true, (331853/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 23, [65, 21, 15, 18, 0, 59, 46], ⟨67, true, (107363/1000000)⟩⟩, ⟨.polynomial 9, [68, 55, 65, 63, 8, 58, 49], ⟨357, true, (209183/1000000)⟩⟩, ⟨.polynomial 29, [6, 1, 60], ⟨37, true, (334643/1000000)⟩⟩, ⟨.polynomial 24, [3, 6, 57], ⟨14, true, (458121/1000000)⟩⟩, ⟨.polynomial 25, [68, 7, 17], ⟨15, true, (199113/500000)⟩⟩, ⟨.polynomial 27, [64, 63, 7], ⟨137, true, (289703/1000000)⟩⟩, ⟨.polynomial 12, [60, 21, 8], ⟨146, true, (327169/1000000)⟩⟩, ⟨.polynomial 13, [20, 24, 9], ⟨156, true, (64789/200000)⟩⟩]
def state13 : List Endpoint := [⟨156, true, (64789/200000)⟩, ⟨146, true, (327169/1000000)⟩, ⟨137, true, (289703/1000000)⟩, ⟨15, true, (199113/500000)⟩, ⟨14, true, (458121/1000000)⟩, ⟨37, true, (334643/1000000)⟩, ⟨357, true, (209183/1000000)⟩, ⟨67, true, (107363/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨156, true, (64789/200000)⟩, ⟨146, true, (327169/1000000)⟩, ⟨137, true, (289703/1000000)⟩, ⟨15, true, (199113/500000)⟩, ⟨14, true, (458121/1000000)⟩, ⟨37, true, (334643/1000000)⟩, ⟨357, true, (209183/1000000)⟩, ⟨67, true, (107363/1000000)⟩, ⟨47, true, (87049/500000)⟩, ⟨347, true, (254743/1000000)⟩, ⟨167, true, (103703/1000000)⟩, ⟨17, true, (191023/1000000)⟩, ⟨36, true, (3357/25000)⟩, ⟨569, true, (328229/1000000)⟩, ⟨356, true, (167349/1000000)⟩, ⟨346, true, (21983/125000)⟩, ⟨157, true, (114203/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨137, false, (629138932963/1255000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨34, false, (1292719811/1575025000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (282305189/1575025000)⟩, ⟨35, true, (27949/50000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 21, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 14, [3], ⟨13, true, (199113/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [25, 16, 40, 13, 39, 7, 31], ⟨567, true, (26541/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [25, 34, 9, 14, 42, 39, 32], ⟨456, true, (110461/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [24, 19, 14, 41, 42, 0, 4], ⟨467, true, (2621/20000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [24, 32, 6, 13, 3, 8], ⟨17, true, (193673/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [25, 33, 7, 14, 39, 36], ⟨157, true, (57229/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [25, 6, 39, 20, 26, 37], ⟨146, false, (603041/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [25, 17, 39, 40, 6, 12], ⟨36, true, (67979/500000)⟩⟩]
def state14 : List Endpoint := [⟨36, true, (67979/500000)⟩, ⟨146, false, (603041/1000000)⟩, ⟨157, true, (57229/500000)⟩, ⟨17, true, (193673/1000000)⟩, ⟨467, true, (2621/20000)⟩, ⟨456, true, (110461/1000000)⟩, ⟨567, true, (26541/250000)⟩, ⟨13, true, (199113/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [26, 18, 40, 41, 44, 17], ⟨346, true, (88003/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [27, 19, 41, 42, 43, 15], ⟨356, true, (83777/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 20, 6, 38, 39, 37, 23], ⟨579, true, (32319/250000)⟩⟩, ⟨.polynomial 16, [3, 18, 43], ⟨37, true, (336321/1000000)⟩⟩, ⟨.polynomial 17, [20, 7, 40], ⟨14, true, (460771/1000000)⟩⟩, ⟨.polynomial 20, [11, 2, 38], ⟨569, true, (8211/25000)⟩⟩, ⟨.polynomial 28, [13, 46, 2, 47, 32], ⟨36, true, (136269/1000000)⟩⟩, ⟨.polynomial 22, [14, 43, 2, 17, 35], ⟨17, true, (194549/1000000)⟩⟩]
def state15 : List Endpoint := [⟨17, true, (194549/1000000)⟩, ⟨36, true, (136269/1000000)⟩, ⟨569, true, (8211/25000)⟩, ⟨14, true, (460771/1000000)⟩, ⟨37, true, (336321/1000000)⟩, ⟨579, true, (32319/250000)⟩, ⟨356, true, (83777/500000)⟩, ⟨346, true, (88003/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 26, [49, 24, 48, 3, 18, 55, 40], ⟨167, true, (52381/500000)⟩⟩, ⟨.polynomial 7, [53, 55, 45, 58, 19, 57, 38], ⟨347, true, (51047/200000)⟩⟩, ⟨.polynomial 8, [58, 20, 48, 17, 56, 54, 37], ⟨47, true, (43783/250000)⟩⟩, ⟨.polynomial 23, [58, 21, 15, 18, 0, 52, 39], ⟨67, true, (54431/500000)⟩⟩, ⟨.polynomial 9, [61, 48, 58, 56, 8, 51, 42], ⟨357, true, (52479/250000)⟩⟩, ⟨.polynomial 29, [6, 1, 53], ⟨37, true, (338131/1000000)⟩⟩, ⟨.polynomial 24, [3, 6, 50], ⟨14, true, (462681/1000000)⟩⟩, ⟨.polynomial 25, [61, 7, 17], ⟨15, true, (402007/1000000)⟩⟩]
def state16 : List Endpoint := [⟨15, true, (402007/1000000)⟩, ⟨14, true, (462681/1000000)⟩, ⟨37, true, (338131/1000000)⟩, ⟨357, true, (52479/250000)⟩, ⟨67, true, (54431/500000)⟩, ⟨47, true, (43783/250000)⟩, ⟨347, true, (51047/200000)⟩, ⟨167, true, (52381/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 27, [57, 56, 7], ⟨137, true, (145381/500000)⟩⟩, ⟨.polynomial 12, [53, 21, 8], ⟨146, true, (82203/250000)⟩⟩, ⟨.polynomial 13, [20, 24, 9], ⟨156, true, (40673/125000)⟩⟩, ⟨.polynomial 14, [3], ⟨13, true, (402007/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [52, 19, 67, 13, 66, 7, 58], ⟨567, true, (106247/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [52, 61, 9, 14, 69, 66, 59], ⟨456, true, (110531/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [51, 24, 14, 68, 69, 0, 4], ⟨467, true, (32849/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [51, 59, 6, 13, 3, 8], ⟨17, true, (196141/1000000)⟩⟩]
def state17 : List Endpoint := [⟨17, true, (196141/1000000)⟩, ⟨467, true, (32849/250000)⟩, ⟨456, true, (110531/1000000)⟩, ⟨567, true, (106247/1000000)⟩, ⟨13, true, (402007/1000000)⟩, ⟨156, true, (40673/125000)⟩, ⟨146, true, (82203/250000)⟩, ⟨137, true, (145381/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨17, true, (196141/1000000)⟩, ⟨467, true, (32849/250000)⟩, ⟨567, true, (106247/1000000)⟩, ⟨13, true, (402007/1000000)⟩, ⟨156, true, (40673/125000)⟩, ⟨137, true, (145381/500000)⟩, ⟨37, true, (338131/1000000)⟩, ⟨357, true, (52479/250000)⟩, ⟨67, true, (54431/500000)⟩, ⟨47, true, (43783/250000)⟩, ⟨347, true, (51047/200000)⟩, ⟨167, true, (52381/500000)⟩, ⟨569, true, (8211/25000)⟩, ⟨356, true, (83777/500000)⟩, ⟨145, false, (153/500)⟩, ⟨137, false, (629138932963/1255000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨34, false, (1292719811/1575025000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (282305189/1575025000)⟩, ⟨35, true, (27949/50000)⟩]
theorem retainChecked18 : references state17 [0, 1, 3, 4, 5, 7, 10, 11, 12, 13, 14, 15, 18, 22, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [17, 25, 5, 10, 31, 28], ⟨157, true, (114607/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [17, 5, 31, 14, 18, 29], ⟨146, false, (150709/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [17, 13, 31, 32, 5, 8], ⟨36, true, (137307/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [18, 14, 32, 33, 36, 13], ⟨346, true, (176097/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [19, 15, 33, 34, 35, 11], ⟨356, true, (16769/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 16, 6, 30, 31, 29, 17], ⟨579, true, (129321/1000000)⟩⟩, ⟨.polynomial 16, [3, 14, 35], ⟨37, true, (339169/1000000)⟩⟩, ⟨.polynomial 17, [16, 7, 32], ⟨14, true, (464273/1000000)⟩⟩]
def state18 : List Endpoint := [⟨14, true, (464273/1000000)⟩, ⟨37, true, (339169/1000000)⟩, ⟨579, true, (129321/1000000)⟩, ⟨356, true, (16769/100000)⟩, ⟨346, true, (176097/1000000)⟩, ⟨36, true, (137307/1000000)⟩, ⟨146, false, (150709/250000)⟩, ⟨157, true, (114607/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 20, [10, 2, 30], ⟨569, true, (41071/125000)⟩⟩, ⟨.polynomial 28, [12, 38, 2, 39, 24], ⟨36, true, (137499/1000000)⟩⟩, ⟨.polynomial 22, [13, 35, 2, 15, 27], ⟨17, true, (196669/1000000)⟩⟩, ⟨.polynomial 26, [41, 20, 40, 3, 16, 47, 32], ⟨167, true, (26349/250000)⟩⟩, ⟨.polynomial 7, [45, 47, 37, 50, 17, 49, 30], ⟨347, true, (255523/1000000)⟩⟩, ⟨.polynomial 8, [50, 18, 40, 16, 48, 46, 29], ⟨47, true, (703/4000)⟩⟩, ⟨.polynomial 23, [50, 19, 15, 17, 0, 44, 31], ⟨67, true, (27441/250000)⟩⟩, ⟨.polynomial 9, [53, 40, 50, 48, 8, 43, 34], ⟨357, true, (210383/1000000)⟩⟩]
def state19 : List Endpoint := [⟨357, true, (210383/1000000)⟩, ⟨67, true, (27441/250000)⟩, ⟨47, true, (703/4000)⟩, ⟨347, true, (255523/1000000)⟩, ⟨167, true, (26349/250000)⟩, ⟨17, true, (196669/1000000)⟩, ⟨36, true, (137499/1000000)⟩, ⟨569, true, (41071/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 29, [6, 1, 45], ⟨37, true, (340263/1000000)⟩⟩, ⟨.polynomial 24, [3, 6, 42], ⟨14, true, (465419/1000000)⟩⟩, ⟨.polynomial 25, [53, 7, 17], ⟨15, true, (101069/250000)⟩⟩, ⟨.polynomial 27, [49, 48, 7], ⟨137, true, (72849/250000)⟩⟩, ⟨.polynomial 12, [45, 21, 8], ⟨146, true, (5153/15625)⟩⟩, ⟨.polynomial 13, [20, 23, 9], ⟨156, true, (261/800)⟩⟩, ⟨.polynomial 14, [3], ⟨13, true, (101069/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [44, 19, 59, 13, 58, 7, 50], ⟨567, true, (1063/10000)⟩⟩]
def state20 : List Endpoint := [⟨567, true, (1063/10000)⟩, ⟨13, true, (101069/250000)⟩, ⟨156, true, (261/800)⟩, ⟨146, true, (5153/15625)⟩, ⟨137, true, (72849/250000)⟩, ⟨15, true, (101069/250000)⟩, ⟨14, true, (465419/1000000)⟩, ⟨37, true, (340263/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [44, 53, 9, 14, 61, 58, 51], ⟨456, true, (55287/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [43, 24, 14, 60, 61, 0, 4], ⟨467, true, (131603/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [43, 51, 6, 13, 3, 8], ⟨17, true, (197627/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [44, 52, 7, 14, 58, 55], ⟨157, true, (14337/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [44, 6, 58, 23, 45, 56], ⟨146, false, (6027/10000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [44, 17, 58, 59, 6, 12], ⟨36, true, (138123/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [45, 18, 59, 60, 63, 17], ⟨346, true, (176151/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [46, 19, 60, 61, 62, 15], ⟨356, true, (167777/1000000)⟩⟩]
def state21 : List Endpoint := [⟨356, true, (167777/1000000)⟩, ⟨346, true, (176151/1000000)⟩, ⟨36, true, (138123/1000000)⟩, ⟨146, false, (6027/10000)⟩, ⟨157, true, (14337/125000)⟩, ⟨17, true, (197627/1000000)⟩, ⟨467, true, (131603/1000000)⟩, ⟨456, true, (55287/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨356, true, (167777/1000000)⟩, ⟨346, true, (176151/1000000)⟩, ⟨36, true, (138123/1000000)⟩, ⟨146, false, (6027/10000)⟩, ⟨157, true, (14337/125000)⟩, ⟨17, true, (197627/1000000)⟩, ⟨467, true, (131603/1000000)⟩, ⟨567, true, (1063/10000)⟩, ⟨13, true, (101069/250000)⟩, ⟨137, true, (72849/250000)⟩, ⟨67, true, (27441/250000)⟩, ⟨47, true, (703/4000)⟩, ⟨167, true, (26349/250000)⟩, ⟨569, true, (41071/125000)⟩, ⟨145, false, (153/500)⟩, ⟨137, false, (629138932963/1255000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨34, false, (1292719811/1575025000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (282305189/1575025000)⟩, ⟨35, true, (27949/50000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 17, 18, 20, 23, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 12, 6, 25, 26, 24, 13], ⟨579, true, (129349/1000000)⟩⟩, ⟨.polynomial 16, [3, 11, 30], ⟨37, true, (340887/1000000)⟩⟩, ⟨.polynomial 17, [13, 7, 27], ⟨14, true, (466377/1000000)⟩⟩, ⟨.polynomial 20, [10, 2, 25], ⟨569, true, (328649/1000000)⟩⟩, ⟨.polynomial 28, [12, 33, 2, 34, 19], ⟨36, true, (138239/1000000)⟩⟩, ⟨.polynomial 22, [13, 30, 2, 14, 22], ⟨17, true, (39589/200000)⟩⟩, ⟨.polynomial 26, [36, 17, 35, 3, 15, 42, 27], ⟨167, true, (6611/62500)⟩⟩, ⟨.polynomial 7, [40, 42, 32, 45, 16, 44, 25], ⟨347, true, (51139/200000)⟩⟩]
def state22 : List Endpoint := [⟨347, true, (51139/200000)⟩, ⟨167, true, (6611/62500)⟩, ⟨17, true, (39589/200000)⟩, ⟨36, true, (138239/1000000)⟩, ⟨569, true, (328649/1000000)⟩, ⟨14, true, (466377/1000000)⟩, ⟨37, true, (340887/1000000)⟩, ⟨579, true, (129349/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 8, [45, 17, 35, 16, 43, 41, 24], ⟨47, true, (176121/1000000)⟩⟩, ⟨.polynomial 23, [45, 18, 15, 17, 0, 39, 26], ⟨67, true, (55153/500000)⟩⟩, ⟨.polynomial 9, [48, 35, 45, 43, 8, 38, 29], ⟨357, true, (42133/200000)⟩⟩, ⟨.polynomial 29, [6, 1, 40], ⟨37, true, (68309/200000)⟩⟩, ⟨.polynomial 24, [3, 6, 37], ⟨14, true, (233533/500000)⟩⟩, ⟨.polynomial 25, [48, 7, 17], ⟨15, true, (405641/1000000)⟩⟩, ⟨.polynomial 27, [44, 43, 7], ⟨137, true, (4559/15625)⟩⟩, ⟨.polynomial 12, [40, 21, 8], ⟨146, true, (330379/1000000)⟩⟩]
def state23 : List Endpoint := [⟨146, true, (330379/1000000)⟩, ⟨137, true, (4559/15625)⟩, ⟨15, true, (405641/1000000)⟩, ⟨14, true, (233533/500000)⟩, ⟨37, true, (68309/200000)⟩, ⟨357, true, (42133/200000)⟩, ⟨67, true, (55153/500000)⟩, ⟨47, true, (176121/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 13, [20, 23, 9], ⟨156, true, (81693/250000)⟩⟩, ⟨.polynomial 14, [3], ⟨13, true, (405641/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [39, 19, 54, 13, 53, 7, 45], ⟨567, true, (26583/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [39, 48, 9, 14, 56, 53, 46], ⟨456, true, (553/5000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [38, 24, 14, 55, 56, 0, 4], ⟨467, true, (8233/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [38, 46, 6, 13, 3, 8], ⟨17, true, (198521/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [39, 47, 7, 14, 53, 50], ⟨157, true, (459/4000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [39, 6, 53, 23, 40, 51], ⟨146, false, (602613/1000000)⟩⟩]
def state24 : List Endpoint := [⟨146, false, (602613/1000000)⟩, ⟨157, true, (459/4000)⟩, ⟨17, true, (198521/1000000)⟩, ⟨467, true, (8233/62500)⟩, ⟨456, true, (553/5000)⟩, ⟨567, true, (26583/250000)⟩, ⟨13, true, (405641/1000000)⟩, ⟨156, true, (81693/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [39, 17, 53, 54, 6, 12], ⟨36, true, (69307/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [40, 18, 54, 55, 56, 14], ⟨356, true, (167829/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 19, 5, 51, 52, 50, 22], ⟨579, true, (129367/1000000)⟩⟩, ⟨.polynomial 16, [2, 17, 56], ⟨37, true, (2137/6250)⟩⟩, ⟨.polynomial 17, [19, 6, 53], ⟨14, true, (233821/500000)⟩⟩, ⟨.polynomial 20, [10, 2, 51], ⟨569, true, (328699/1000000)⟩⟩, ⟨.polynomial 28, [12, 59, 2, 60, 45], ⟨36, true, (34671/250000)⟩⟩, ⟨.polynomial 22, [13, 56, 2, 16, 48], ⟨17, true, (198713/1000000)⟩⟩]
def state25 : List Endpoint := [⟨17, true, (198713/1000000)⟩, ⟨36, true, (34671/250000)⟩, ⟨569, true, (328699/1000000)⟩, ⟨14, true, (233821/500000)⟩, ⟨37, true, (2137/6250)⟩, ⟨579, true, (129367/1000000)⟩, ⟨356, true, (167829/1000000)⟩, ⟨36, true, (69307/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨17, true, (198713/1000000)⟩, ⟨36, true, (34671/250000)⟩, ⟨569, true, (328699/1000000)⟩, ⟨14, true, (233821/500000)⟩, ⟨37, true, (2137/6250)⟩, ⟨356, true, (167829/1000000)⟩, ⟨157, true, (459/4000)⟩, ⟨467, true, (8233/62500)⟩, ⟨567, true, (26583/250000)⟩, ⟨13, true, (405641/1000000)⟩, ⟨137, true, (4559/15625)⟩, ⟨47, true, (176121/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨137, false, (629138932963/1255000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨34, false, (1292719811/1575025000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (282305189/1575025000)⟩, ⟨35, true, (27949/50000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 6, 9, 11, 13, 14, 17, 23, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 26, [28, 11, 27, 3, 10, 34, 19], ⟨167, true, (21201/200000)⟩⟩, ⟨.polynomial 7, [32, 34, 24, 37, 11, 36, 17], ⟨347, true, (127899/500000)⟩⟩, ⟨.polynomial 8, [37, 12, 27, 11, 35, 33, 16], ⟨47, true, (176343/1000000)⟩⟩, ⟨.polynomial 23, [37, 13, 10, 12, 0, 31, 18], ⟨67, true, (110633/1000000)⟩⟩, ⟨.polynomial 9, [40, 27, 37, 35, 8, 30, 21], ⟨357, true, (42167/200000)⟩⟩, ⟨.polynomial 29, [6, 1, 32], ⟨37, true, (342317/1000000)⟩⟩, ⟨.polynomial 24, [3, 6, 29], ⟨14, true, (58507/125000)⟩⟩, ⟨.polynomial 25, [40, 7, 13], ⟨15, true, (406463/1000000)⟩⟩]
def state26 : List Endpoint := [⟨15, true, (406463/1000000)⟩, ⟨14, true, (58507/125000)⟩, ⟨37, true, (342317/1000000)⟩, ⟨357, true, (42167/200000)⟩, ⟨67, true, (110633/1000000)⟩, ⟨47, true, (176343/1000000)⟩, ⟨347, true, (127899/500000)⟩, ⟨167, true, (21201/200000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 27, [36, 35, 7], ⟨137, true, (58401/200000)⟩⟩, ⟨.polynomial 12, [32, 16, 8], ⟨146, true, (330733/1000000)⟩⟩, ⟨.polynomial 13, [16, 18, 9], ⟨156, true, (327087/1000000)⟩⟩, ⟨.polynomial 14, [3], ⟨13, true, (406463/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [30, 39, 8, 13, 47, 44, 37], ⟨456, true, (22123/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [29, 19, 13, 46, 47, 0, 3], ⟨467, true, (65901/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [29, 37, 5, 12, 2, 7], ⟨17, true, (9953/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [30, 38, 6, 13, 44, 41], ⟨157, true, (57391/500000)⟩⟩]
def state27 : List Endpoint := [⟨157, true, (57391/500000)⟩, ⟨17, true, (9953/50000)⟩, ⟨467, true, (65901/500000)⟩, ⟨456, true, (22123/200000)⟩, ⟨13, true, (406463/1000000)⟩, ⟨156, true, (327087/1000000)⟩, ⟨146, true, (330733/1000000)⟩, ⟨137, true, (58401/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [30, 5, 44, 21, 31, 42], ⟨146, false, (602561/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [30, 16, 44, 45, 5, 11], ⟨36, true, (13891/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [31, 17, 45, 46, 49, 16], ⟨346, true, (88101/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [32, 18, 46, 47, 48, 14], ⟨356, true, (8393/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 19, 6, 43, 44, 42, 22], ⟨579, true, (64689/500000)⟩⟩, ⟨.polynomial 16, [3, 17, 48], ⟨37, true, (342543/1000000)⟩⟩, ⟨.polynomial 17, [19, 7, 45], ⟨14, true, (468403/1000000)⟩⟩, ⟨.polynomial 30, [56, 8, 7], ⟨15, true, (203421/500000)⟩⟩]
def state28 : List Endpoint := [⟨15, true, (203421/500000)⟩, ⟨14, true, (468403/1000000)⟩, ⟨37, true, (342543/1000000)⟩, ⟨579, true, (64689/500000)⟩, ⟨356, true, (8393/50000)⟩, ⟨346, true, (88101/500000)⟩, ⟨36, true, (13891/100000)⟩, ⟨146, false, (602561/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 31, [38, 4, 52], ⟨156, false, (123127/200000)⟩⟩, ⟨.polynomial 18, [48, 11, 24], ⟨146, true, (330807/1000000)⟩⟩, ⟨.polynomial 28, [14, 53, 4, 54, 39], ⟨36, true, (17369/125000)⟩⟩, ⟨.polynomial 32, [15, 1, 4, 55, 42], ⟨16, true, (203107/1000000)⟩⟩, ⟨.polynomial 22, [16, 51, 5, 19, 43], ⟨17, true, (24897/125000)⟩⟩, ⟨.polynomial 26, [57, 26, 56, 6, 20, 63, 48], ⟨167, true, (53071/500000)⟩⟩, ⟨.polynomial 7, [61, 63, 53, 66, 21, 65, 46], ⟨347, true, (255861/1000000)⟩⟩, ⟨.polynomial 33, [66, 59, 18, 19, 65, 60, 46], ⟨56, true, (2879/20000)⟩⟩]
def state29 : List Endpoint := [⟨56, true, (2879/20000)⟩, ⟨347, true, (255861/1000000)⟩, ⟨167, true, (53071/500000)⟩, ⟨17, true, (24897/125000)⟩, ⟨16, true, (203107/1000000)⟩, ⟨36, true, (17369/125000)⟩, ⟨146, true, (330807/1000000)⟩, ⟨156, false, (123127/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨56, true, (2879/20000)⟩, ⟨347, true, (255861/1000000)⟩, ⟨167, true, (53071/500000)⟩, ⟨17, true, (24897/125000)⟩, ⟨16, true, (203107/1000000)⟩, ⟨36, true, (17369/125000)⟩, ⟨156, false, (123127/200000)⟩, ⟨15, true, (203421/500000)⟩, ⟨579, true, (64689/500000)⟩, ⟨346, true, (88101/500000)⟩, ⟨157, true, (57391/500000)⟩, ⟨467, true, (65901/500000)⟩, ⟨13, true, (406463/1000000)⟩, ⟨137, true, (58401/200000)⟩, ⟨145, false, (153/500)⟩, ⟨137, false, (629138932963/1255000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (282305189/1575025000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 7, 8, 11, 13, 16, 18, 20, 23, 44, 45, 46, 47, 52, 53, 54, 55, 57, 59, 60, 61, 62, 63, 65, 66, 67] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 8, [30, 13, 22, 12, 28, 27, 16], ⟨47, true, (176477/1000000)⟩⟩, ⟨.polynomial 23, [30, 14, 12, 13, 0, 25, 18], ⟨67, true, (110829/1000000)⟩⟩, ⟨.polynomial 34, [9, 20, 6, 10, 2, 21, 8], ⟨79, true, (1967/15625)⟩⟩, ⟨.polynomial 29, [8, 1, 26], ⟨37, true, (342781/1000000)⟩⟩, ⟨.polynomial 24, [3, 7, 25], ⟨14, true, (468653/1000000)⟩⟩, ⟨.polynomial 25, [33, 8, 15], ⟨15, true, (203479/500000)⟩⟩, ⟨.polynomial 35, [34, 3, 14], ⟨59, true, (174133/500000)⟩⟩, ⟨.polynomial 27, [31, 30, 9], ⟨137, true, (146071/500000)⟩⟩]
def state30 : List Endpoint := [⟨137, true, (146071/500000)⟩, ⟨59, true, (174133/500000)⟩, ⟨15, true, (203479/500000)⟩, ⟨14, true, (468653/1000000)⟩, ⟨37, true, (342781/1000000)⟩, ⟨79, true, (1967/15625)⟩, ⟨67, true, (110829/1000000)⟩, ⟨47, true, (176477/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 12, [29, 19, 10], ⟨146, true, (5171/15625)⟩⟩, ⟨.polynomial 14, [3], ⟨13, true, (203479/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,1, true⟩, [27, 1, 34, 19, 0, 5], ⟨16, true, (25423/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [28, 32, 3, 12, 1, 6], ⟨17, true, (39877/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [27, 14, 35, 36, 2, 8], ⟨36, true, (8693/62500)⟩⟩]
def state31 : List Endpoint := [⟨36, true, (8693/62500)⟩, ⟨17, true, (39877/200000)⟩, ⟨16, true, (25423/125000)⟩, ⟨13, true, (203479/500000)⟩, ⟨146, true, (5171/15625)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-203479/500000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-468653/1000000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-174133/500000),[])]
def factor3 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-347/500),[])]
def factor4 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-25423/125000),[])]
def factor7 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-39877/200000),[])]
def factor8 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-146071/500000),[])]
def factor9 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-5171/15625),[])]
def factor10 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-8693/62500),[])]
def factor11 : Polynomial := [(1,[2]),(-1,[4])]
def factor12 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state31, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (203479/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((203479/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (468653/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((468653/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (174133/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((174133/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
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
  · have he := hb (⟨16, true, (25423/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((25423/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (39877/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((39877/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (146071/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((146071/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (5171/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((5171/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (8693/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((8693/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(203921/500000)), ((31/251),(260199/500000)), ((568309/1000000),(220/251)), ((34711/62500),(220/251)), ((568309/1000000),(220/251)), ((296079/500000),(220/251)), ((135051/500000),(5567/8000)), ((153193/1000000),(545551/1000000)), ((264791/1000000),(110777/200000)), ((132271/250000),(156699/200000)), ((367621/500000),1), ((31/251),(31657/55000)), ((31/251),(95831/200000)), ((755731/1000000),1)]

def box0 : Box := [((31/251),(203921/500000)), ((31/251),(260199/500000)), ((27949/50000),(220/251)), ((34711/62500),(220/251)), ((568309/1000000),(220/251)), ((296079/500000),(220/251)), ((131121/500000),(706941/1000000)), ((31/251),(138403/250000)), ((125309/500000),(110777/200000)), ((517051/1000000),(156699/200000)), ((181807/250000),1), ((31/251),(31657/55000)), ((31/251),(95831/200000)), ((755731/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(12881/31250)⟩, ⟨0,5,true,(18369/31250)⟩, ⟨1,0,false,(203921/500000)⟩, ⟨1,5,true,(296079/500000)⟩, ⟨2,12,false,(95831/200000)⟩, ⟨3,4,true,(568309/1000000)⟩, ⟨4,3,true,(34711/62500)⟩, ⟨5,13,true,(755731/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(203921/500000)), ((31/251),(260199/500000)), ((568309/1000000),(220/251)), ((34711/62500),(220/251)), ((568309/1000000),(220/251)), ((296079/500000),(220/251)), ((135051/500000),(706941/1000000)), ((140869/1000000),(545551/1000000)), ((264791/1000000),(110777/200000)), ((132271/250000),(156699/200000)), ((367621/500000),1), ((31/251),(31657/55000)), ((31/251),(95831/200000)), ((755731/1000000),1)]
def cutGroup1 : List Cut := [⟨6,6,true,(135051/500000)⟩, ⟨7,8,true,(264791/1000000)⟩, ⟨8,9,true,(528031/1000000)⟩, ⟨9,7,false,(545551/1000000)⟩, ⟨10,7,true,(140869/1000000)⟩, ⟨11,2,true,(568309/1000000)⟩, ⟨12,10,true,(367621/500000)⟩, ⟨8,9,true,(132271/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨13,6,false,(43737/62500)⟩, ⟨10,7,true,(75191/500000)⟩, ⟨13,6,false,(5567/8000)⟩, ⟨10,7,true,(153193/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state31, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP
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
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  exact coordinate_bounds p hbox hs hstate31


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHP hEHQ hAFP hAFQ hAEP
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRppmpm
