module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the BC/FS route rmmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmpmm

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

open MixedSigns.BC_FS (base)

def facts : List SFact := [Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (6,8,0) true, Bracket.fact (7,2,4) true, Bracket.fact (7,2,1) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (6,0,9) false, Bracket.fact (6,0,4) false, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) false, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) false :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (1,6,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (6,0,4) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 4, .hull 5, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .central false, .hull 3, .hull 4, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨2, .central false, .hull 4, .hull 6, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (6,8,0) true) :: (Bracket.fact (7,2,4) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,9,4) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 2, .hull 4, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩, ⟨0, .hull 3, .central false, .hull 2, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩]) ht8 (by rfl)
  let tb20 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (5,6,2) false) :: tb16
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht16 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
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
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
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
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,3) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,4,6⟩
def clause : Clause := [[(1,[23, 346]), (-1,[34, 236]), (-1,[36, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,5,6⟩
def clause : Clause := [[(1,[23, 356]), (-1,[35, 236]), (-1,[36, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 5 7 0 2 3 1
def clause : Clause := [[(-1,[23, 157]), (-1,[123, 57]), (1,[13, 257]), (-1,[12, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C8

namespace C9
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C9

namespace C10
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C10

namespace C11
def terms : SignedPoly := [((249/1000),[]), (-1,[(2,3,8)])]
def clause : Clause := [(terms.index facts).getD []]
end C11

namespace C12
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C12

namespace C13
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C13

namespace C14
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C14

namespace C15
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨3,0,2,1,6⟩
def clause : Clause := [[(1,[23, 136]), (-1,[13, 236]), (-1,[36, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (-1,[134, 57]), (1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [[(-1,[23]), (-1,[13]), (1,[12]), (1,[123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.quad (2,3,8,4) [6] false
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.quad (4,5,9,1) [7] false
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def terms : SignedPoly := earSupportTerms (0,3,4,9,1) true (3721/2500)
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 0 9 3 4 5 1
def clause : Clause := [[(-1,[345, 19]), (-1,[145, 39]), (1,[135, 49]), (-1,[134, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    signed_clause hs C8.terms (by simpa [C8.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C9.terms (by simpa [C9.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C10.terms (by
      have h := p.upper_area.1
      norm_num [C10.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C11.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 1) (by decide) hO
      change sarea (W 2) (W 3) (W 8) < 249/1000 at hcap
      norm_num [C11.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C12.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C12.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C13.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C13.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C14.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C14.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel),
    quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel),
    ear_support_clause hs 0 3 4 9 1 true (501/1000) (83/200) (38/125) (3721/2500) (by decide +kernel) (by norm_num)
      (square_floor hs (0,3,4) true (501/1000) (190743992899/759275000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (0,3,4) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (3,4,9) true (83/200) (105001787101/607420000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,4,9) true (105001787101/607420000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-105001787101/607420000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [41, 36, 40, 38, 11], ⟨13, true, (170017/1000000)⟩⟩, ⟨.polynomial 1, [42, 23, 0, 33, 5], ⟨34, true, (251287/1000000)⟩⟩, ⟨.polynomial 2, [0, 31, 39, 34, 14], ⟨346, true, (28447/250000)⟩⟩, ⟨.polynomial 3, [41, 32, 40, 34, 15], ⟨356, true, (75469/500000)⟩⟩, ⟨.polynomial 4, [42, 20, 39, 24, 11], ⟨357, true, (11961/100000)⟩⟩, ⟨.polynomial 5, [46, 21, 35, 40, 45, 0, 14], ⟨257, true, (47741/500000)⟩⟩, ⟨.polynomial 6, [35, 32, 3], ⟨234, true, (74947/250000)⟩⟩, ⟨.polynomial 7, [36, 32, 3], ⟨235, true, (168469/500000)⟩⟩]
def state0 : List Endpoint := [⟨235, true, (168469/500000)⟩, ⟨234, true, (74947/250000)⟩, ⟨257, true, (47741/500000)⟩, ⟨357, true, (11961/100000)⟩, ⟨356, true, (75469/500000)⟩, ⟨346, true, (28447/250000)⟩, ⟨34, true, (251287/1000000)⟩, ⟨13, true, (170017/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [1], ⟨123, true, (74947/250000)⟩⟩, ⟨.polynomial 9, [45], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 10, [29], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 11, [], ⟨238, false, (249/1000)⟩⟩, ⟨.polynomial 12, [], ⟨459, false, (249/1000)⟩⟩, ⟨.polynomial 13, [], ⟨19, false, (249/1000)⟩⟩, ⟨.polynomial 14, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [27, 44, 52, 54, 13, 8], ⟨346, true, (118249/1000000)⟩⟩]
def state1 : List Endpoint := [⟨346, true, (118249/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (74947/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 3,5, false⟩, [28, 45, 53, 55, 54, 8], ⟨356, true, (163371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,1, false⟩, [29, 46, 54, 56, 7, 8], ⟨136, true, (24839/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [30, 47, 55, 57, 53, 12, 13], ⟨567, true, (49621/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [25, 3, 45, 48, 10, 46], ⟨126, true, (3189/31250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [25, 3, 45, 49, 60, 10, 56], ⟨16, true, (2171/15625)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,9, true⟩, [26, 4, 46, 50, 24, 22], ⟨569, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [0, 35, 36, 3, 58, 1, 55], ⟨17, true, (125683/1000000)⟩⟩, ⟨.polynomial 15, [58, 0, 39], ⟨15, true, (311683/1000000)⟩⟩]
def state2 : List Endpoint := [⟨15, true, (311683/1000000)⟩, ⟨17, true, (125683/1000000)⟩, ⟨569, false, (659989/1000000)⟩, ⟨16, true, (2171/15625)⟩, ⟨126, true, (3189/31250)⟩, ⟨567, true, (49621/500000)⟩, ⟨136, true, (24839/200000)⟩, ⟨356, true, (163371/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 16, [53, 50, 8], ⟨234, true, (304249/1000000)⟩⟩, ⟨.polynomial 17, [54, 50, 8], ⟨235, true, (349371/1000000)⟩⟩, ⟨.polynomial 18, [55, 6, 8], ⟨123, true, (319243/1000000)⟩⟩, ⟨.polynomial 1, [68, 49, 17, 2, 31], ⟨34, true, (4813/15625)⟩⟩, ⟨.polynomial 2, [0, 57, 65, 3, 40], ⟨346, true, (65691/500000)⟩⟩, ⟨.polynomial 3, [67, 58, 66, 3, 41], ⟨356, true, (166039/1000000)⟩⟩, ⟨.polynomial 19, [20, 59, 67, 3, 42], ⟨136, true, (12837/100000)⟩⟩, ⟨.polynomial 20, [51, 70, 7, 60, 21, 56, 41], ⟨126, true, (53853/500000)⟩⟩]
def state3 : List Endpoint := [⟨126, true, (53853/500000)⟩, ⟨136, true, (12837/100000)⟩, ⟨356, true, (166039/1000000)⟩, ⟨346, true, (65691/500000)⟩, ⟨34, true, (4813/15625)⟩, ⟨123, true, (319243/1000000)⟩, ⟨235, true, (349371/1000000)⟩, ⟨234, true, (304249/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 21, [55, 0, 51, 61, 52, 58, 21], ⟨256, true, (54591/500000)⟩⟩, ⟨.polynomial 5, [74, 49, 6, 68, 73, 28, 42], ⟨257, true, (101153/1000000)⟩⟩, ⟨.polynomial 22, [6, 50, 56, 69, 24, 52, 42], ⟨357, true, (62461/500000)⟩⟩, ⟨.polynomial 23, [76, 20, 39], ⟨13, false, (62999/100000)⟩⟩, ⟨.polynomial 6, [65, 62, 7], ⟨234, true, (158691/500000)⟩⟩, ⟨.polynomial 7, [66, 4, 7], ⟨235, true, (368221/1000000)⟩⟩, ⟨.polynomial 24, [67, 6, 7], ⟨123, true, (82269/250000)⟩⟩, ⟨.polynomial 25, [27], ⟨248, true, (1/5)⟩⟩]
def state4 : List Endpoint := [⟨248, true, (1/5)⟩, ⟨123, true, (82269/250000)⟩, ⟨235, true, (368221/1000000)⟩, ⟨234, true, (158691/500000)⟩, ⟨13, false, (62999/100000)⟩, ⟨357, true, (62461/500000)⟩, ⟨257, true, (101153/1000000)⟩, ⟨256, true, (54591/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨248, true, (1/5)⟩, ⟨123, true, (82269/250000)⟩, ⟨235, true, (368221/1000000)⟩, ⟨234, true, (158691/500000)⟩, ⟨13, false, (62999/100000)⟩, ⟨357, true, (62461/500000)⟩, ⟨257, true, (101153/1000000)⟩, ⟨256, true, (54591/500000)⟩, ⟨126, true, (53853/500000)⟩, ⟨34, true, (4813/15625)⟩, ⟨15, true, (311683/1000000)⟩, ⟨17, true, (125683/1000000)⟩, ⟨569, false, (659989/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 16, 17, 18, 26, 27, 29, 40, 42, 44, 45, 48, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 68, 69, 73, 74, 75, 77, 78, 79, 80, 81] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 26, [14], ⟨149, true, (1/5)⟩⟩, ⟨.polynomial 9, [11], ⟨13, true, (311683/1000000)⟩⟩, ⟨.polynomial 9, [6], ⟨15, false, (62999/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [25, 40, 44, 46, 12, 6], ⟨346, true, (671/5000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,5, false⟩, [26, 41, 45, 47, 46, 6], ⟨356, true, (170083/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,1, false⟩, [27, 42, 46, 48, 3, 6], ⟨136, true, (137493/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [28, 43, 47, 49, 46, 12, 11], ⟨567, true, (101599/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [4, 33, 18, 47, 49, 37], ⟨357, true, (62653/500000)⟩⟩]
def state5 : List Endpoint := [⟨357, true, (62653/500000)⟩, ⟨567, true, (101599/1000000)⟩, ⟨136, true, (137493/1000000)⟩, ⟨356, true, (170083/1000000)⟩, ⟨346, true, (671/5000)⟩, ⟨15, false, (62999/100000)⟩, ⟨13, true, (311683/1000000)⟩, ⟨149, true, (1/5)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [27, 3, 15, 45, 52, 6, 18], ⟨16, true, (151717/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [21, 32, 33, 2, 19, 0, 47], ⟨17, true, (16511/125000)⟩⟩, ⟨.polynomial 15, [50, 0, 36], ⟨15, true, (39761/125000)⟩⟩, ⟨.polynomial 16, [48, 46, 7], ⟨234, true, (1601/5000)⟩⟩, ⟨.polynomial 17, [49, 19, 7], ⟨235, true, (74453/200000)⟩⟩, ⟨.polynomial 18, [50, 21, 7], ⟨123, true, (338199/1000000)⟩⟩, ⟨.polynomial 1, [59, 46, 12, 2, 32], ⟨34, true, (330631/1000000)⟩⟩, ⟨.polynomial 2, [0, 52, 56, 3, 37], ⟨346, true, (69827/500000)⟩⟩]
def state6 : List Endpoint := [⟨346, true, (69827/500000)⟩, ⟨34, true, (330631/1000000)⟩, ⟨123, true, (338199/1000000)⟩, ⟨235, true, (74453/200000)⟩, ⟨234, true, (1601/5000)⟩, ⟨15, true, (39761/125000)⟩, ⟨17, true, (16511/125000)⟩, ⟨16, true, (151717/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 3, [58, 53, 57, 3, 38], ⟨356, true, (170951/1000000)⟩⟩, ⟨.polynomial 19, [15, 54, 58, 3, 39], ⟨136, true, (139451/1000000)⟩⟩, ⟨.polynomial 20, [48, 61, 7, 55, 16, 25, 39], ⟨126, true, (14701/125000)⟩⟩, ⟨.polynomial 21, [52, 0, 48, 56, 49, 54, 34], ⟨256, true, (55439/500000)⟩⟩, ⟨.polynomial 5, [65, 46, 6, 60, 64, 12, 24], ⟨257, true, (109609/1000000)⟩⟩, ⟨.polynomial 22, [6, 47, 53, 61, 19, 49, 41], ⟨357, true, (131749/1000000)⟩⟩, ⟨.polynomial 6, [59, 57, 6], ⟨234, true, (162827/500000)⟩⟩, ⟨.polynomial 7, [60, 3, 6], ⟨235, true, (374829/1000000)⟩⟩]
def state7 : List Endpoint := [⟨235, true, (374829/1000000)⟩, ⟨234, true, (162827/500000)⟩, ⟨357, true, (131749/1000000)⟩, ⟨257, true, (109609/1000000)⟩, ⟨256, true, (55439/500000)⟩, ⟨126, true, (14701/125000)⟩, ⟨136, true, (139451/1000000)⟩, ⟨356, true, (170951/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 24, [61, 5, 6], ⟨123, true, (350059/1000000)⟩⟩, ⟨.polynomial 9, [14], ⟨13, true, (39761/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [48, 63, 67, 69, 11, 3], ⟨346, true, (5633/40000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,5, false⟩, [49, 64, 68, 70, 69, 3], ⟨356, true, (171501/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,1, false⟩, [50, 65, 69, 71, 2, 3], ⟨136, true, (14337/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [51, 66, 70, 72, 69, 8, 7], ⟨567, true, (52439/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [49, 2, 10, 67, 74, 4, 19], ⟨16, true, (19243/125000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [43, 54, 55, 1, 20, 0, 69], ⟨17, true, (26661/200000)⟩⟩]
def state8 : List Endpoint := [⟨17, true, (26661/200000)⟩, ⟨16, true, (19243/125000)⟩, ⟨567, true, (52439/500000)⟩, ⟨136, true, (14337/100000)⟩, ⟨356, true, (171501/1000000)⟩, ⟨346, true, (5633/40000)⟩, ⟨13, true, (39761/125000)⟩, ⟨123, true, (350059/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨17, true, (26661/200000)⟩, ⟨136, true, (14337/100000)⟩, ⟨356, true, (171501/1000000)⟩, ⟨346, true, (5633/40000)⟩, ⟨13, true, (39761/125000)⟩, ⟨357, true, (131749/1000000)⟩, ⟨256, true, (55439/500000)⟩, ⟨126, true, (14701/125000)⟩, ⟨15, false, (62999/100000)⟩, ⟨149, true, (1/5)⟩, ⟨248, true, (1/5)⟩, ⟨13, false, (62999/100000)⟩, ⟨569, false, (659989/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked9 : references state8 [0, 3, 4, 5, 6, 10, 12, 13, 29, 31, 32, 36, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 15, [39, 0, 25], ⟨15, true, (63861/200000)⟩⟩, ⟨.polynomial 16, [37, 35, 4], ⟨234, true, (13073/40000)⟩⟩, ⟨.polynomial 17, [38, 8, 4], ⟨235, true, (375379/1000000)⟩⟩, ⟨.polynomial 18, [39, 10, 4], ⟨123, true, (176989/500000)⟩⟩, ⟨.polynomial 1, [48, 35, 8, 2, 21], ⟨34, true, (84233/250000)⟩⟩, ⟨.polynomial 2, [0, 41, 45, 3, 26], ⟨346, true, (35607/250000)⟩⟩, ⟨.polynomial 3, [47, 42, 46, 3, 27], ⟨356, true, (171619/1000000)⟩⟩, ⟨.polynomial 19, [11, 43, 47, 3, 28], ⟨136, true, (144211/1000000)⟩⟩]
def state9 : List Endpoint := [⟨136, true, (144211/1000000)⟩, ⟨356, true, (171619/1000000)⟩, ⟨346, true, (35607/250000)⟩, ⟨34, true, (84233/250000)⟩, ⟨123, true, (176989/500000)⟩, ⟨235, true, (375379/1000000)⟩, ⟨234, true, (13073/40000)⟩, ⟨15, true, (63861/200000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 20, [37, 50, 7, 44, 12, 14, 28], ⟨126, true, (119151/1000000)⟩⟩, ⟨.polynomial 21, [41, 0, 37, 45, 38, 43, 23], ⟨256, true, (55571/500000)⟩⟩, ⟨.polynomial 5, [54, 35, 6, 49, 53, 15, 21], ⟨257, true, (11289/100000)⟩⟩, ⟨.polynomial 22, [6, 36, 42, 50, 15, 38, 30], ⟨357, true, (133319/1000000)⟩⟩, ⟨.polynomial 6, [48, 46, 6], ⟨234, true, (82107/250000)⟩⟩, ⟨.polynomial 7, [49, 3, 6], ⟨235, true, (375761/1000000)⟩⟩, ⟨.polynomial 24, [50, 5, 6], ⟨123, true, (178181/500000)⟩⟩, ⟨.polynomial 9, [14], ⟨13, true, (63861/200000)⟩⟩]
def state10 : List Endpoint := [⟨13, true, (63861/200000)⟩, ⟨123, true, (178181/500000)⟩, ⟨235, true, (375761/1000000)⟩, ⟨234, true, (82107/250000)⟩, ⟨357, true, (133319/1000000)⟩, ⟨257, true, (11289/100000)⟩, ⟨256, true, (55571/500000)⟩, ⟨126, true, (119151/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [37, 52, 56, 58, 11, 3], ⟨346, true, (35693/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,5, false⟩, [38, 53, 57, 59, 58, 3], ⟨356, true, (171701/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,1, false⟩, [39, 54, 58, 60, 2, 3], ⟨136, true, (18123/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [40, 55, 59, 61, 58, 8, 7], ⟨567, true, (105919/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [38, 2, 10, 56, 63, 4, 19], ⟨16, true, (154353/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [33, 43, 44, 1, 20, 0, 58], ⟨17, true, (66767/500000)⟩⟩, ⟨.polynomial 15, [61, 0, 47], ⟨15, true, (159767/500000)⟩⟩, ⟨.polynomial 16, [59, 57, 6], ⟨234, true, (82193/250000)⟩⟩]
def state11 : List Endpoint := [⟨234, true, (82193/250000)⟩, ⟨15, true, (159767/500000)⟩, ⟨17, true, (66767/500000)⟩, ⟨16, true, (154353/1000000)⟩, ⟨567, true, (105919/1000000)⟩, ⟨136, true, (18123/125000)⟩, ⟨356, true, (171701/1000000)⟩, ⟨346, true, (35693/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 17, [60, 14, 6], ⟨235, true, (375843/1000000)⟩⟩, ⟨.polynomial 18, [61, 16, 6], ⟨123, true, (71427/200000)⟩⟩, ⟨.polynomial 1, [70, 57, 10, 2, 43], ⟨34, true, (84619/250000)⟩⟩, ⟨.polynomial 2, [0, 63, 67, 3, 48], ⟨346, true, (143177/1000000)⟩⟩, ⟨.polynomial 3, [69, 64, 68, 3, 49], ⟨356, true, (171719/1000000)⟩⟩, ⟨.polynomial 19, [13, 65, 69, 3, 50], ⟨136, true, (2903/20000)⟩⟩, ⟨.polynomial 20, [59, 72, 7, 66, 14, 20, 50], ⟨126, true, (4777/40000)⟩⟩, ⟨.polynomial 21, [63, 0, 59, 67, 60, 65, 45], ⟨256, true, (111189/1000000)⟩⟩]
def state12 : List Endpoint := [⟨256, true, (111189/1000000)⟩, ⟨126, true, (4777/40000)⟩, ⟨136, true, (2903/20000)⟩, ⟨356, true, (171719/1000000)⟩, ⟨346, true, (143177/1000000)⟩, ⟨34, true, (84619/250000)⟩, ⟨123, true, (71427/200000)⟩, ⟨235, true, (375843/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 5, [76, 57, 6, 71, 75, 20, 43], ⟨257, true, (113587/1000000)⟩⟩, ⟨.polynomial 22, [6, 58, 64, 72, 17, 60, 52], ⟨357, true, (6683/50000)⟩⟩, ⟨.polynomial 6, [70, 68, 6], ⟨234, true, (329177/1000000)⟩⟩, ⟨.polynomial 7, [71, 3, 6], ⟨235, true, (93977/250000)⟩⟩, ⟨.polynomial 24, [72, 5, 6], ⟨123, true, (14303/40000)⟩⟩, ⟨.polynomial 9, [14], ⟨13, true, (159767/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [59, 74, 78, 80, 11, 3], ⟨346, true, (4477/31250)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,5, false⟩, [60, 75, 79, 81, 80, 3], ⟨356, true, (171733/1000000)⟩⟩]
def state13 : List Endpoint := [⟨356, true, (171733/1000000)⟩, ⟨346, true, (4477/31250)⟩, ⟨13, true, (159767/500000)⟩, ⟨123, true, (14303/40000)⟩, ⟨235, true, (93977/250000)⟩, ⟨234, true, (329177/1000000)⟩, ⟨357, true, (6683/50000)⟩, ⟨257, true, (113587/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨356, true, (171733/1000000)⟩, ⟨346, true, (4477/31250)⟩, ⟨13, true, (159767/500000)⟩, ⟨123, true, (14303/40000)⟩, ⟨357, true, (6683/50000)⟩, ⟨257, true, (113587/1000000)⟩, ⟨256, true, (111189/1000000)⟩, ⟨126, true, (4777/40000)⟩, ⟨15, true, (159767/500000)⟩, ⟨15, false, (62999/100000)⟩, ⟨149, true, (1/5)⟩, ⟨248, true, (1/5)⟩, ⟨13, false, (62999/100000)⟩, ⟨569, false, (659989/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 6, 7, 8, 9, 17, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 3,1, false⟩, [22, 37, 41, 43, 2, 3], ⟨136, true, (145293/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [23, 38, 42, 44, 41, 6, 5], ⟨567, true, (53071/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [21, 2, 8, 39, 46, 4, 10], ⟨16, true, (154429/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [16, 26, 27, 1, 11, 0, 41], ⟨17, true, (133577/1000000)⟩⟩, ⟨.polynomial 15, [44, 0, 30], ⟨15, true, (319577/1000000)⟩⟩, ⟨.polynomial 16, [42, 40, 6], ⟨234, true, (20579/62500)⟩⟩, ⟨.polynomial 17, [43, 12, 6], ⟨235, true, (187961/500000)⟩⟩, ⟨.polynomial 18, [44, 14, 6], ⟨123, true, (178859/500000)⟩⟩]
def state14 : List Endpoint := [⟨123, true, (178859/500000)⟩, ⟨235, true, (187961/500000)⟩, ⟨234, true, (20579/62500)⟩, ⟨15, true, (319577/1000000)⟩, ⟨17, true, (133577/1000000)⟩, ⟨16, true, (154429/1000000)⟩, ⟨567, true, (53071/500000)⟩, ⟨136, true, (145293/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 1, [53, 40, 10, 2, 26], ⟨34, true, (338829/1000000)⟩⟩, ⟨.polynomial 2, [0, 46, 50, 3, 31], ⟨346, true, (71679/500000)⟩⟩, ⟨.polynomial 3, [52, 47, 51, 3, 32], ⟨356, true, (21467/125000)⟩⟩, ⟨.polynomial 19, [13, 48, 52, 3, 33], ⟨136, true, (36331/250000)⟩⟩, ⟨.polynomial 20, [42, 55, 7, 49, 14, 18, 33], ⟨126, true, (29869/250000)⟩⟩, ⟨.polynomial 21, [46, 0, 42, 50, 43, 48, 28], ⟨256, true, (55599/500000)⟩⟩, ⟨.polynomial 5, [59, 40, 6, 54, 58, 18, 26], ⟨257, true, (28431/250000)⟩⟩, ⟨.polynomial 22, [6, 41, 47, 55, 17, 43, 35], ⟨357, true, (33433/250000)⟩⟩]
def state15 : List Endpoint := [⟨357, true, (33433/250000)⟩, ⟨257, true, (28431/250000)⟩, ⟨256, true, (55599/500000)⟩, ⟨126, true, (29869/250000)⟩, ⟨136, true, (36331/250000)⟩, ⟨356, true, (21467/125000)⟩, ⟨346, true, (71679/500000)⟩, ⟨34, true, (338829/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 6, [53, 51, 6], ⟨234, true, (164679/500000)⟩⟩, ⟨.polynomial 7, [54, 3, 6], ⟨235, true, (187967/500000)⟩⟩, ⟨.polynomial 24, [55, 5, 6], ⟨123, true, (1789/5000)⟩⟩, ⟨.polynomial 9, [14], ⟨13, true, (319577/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [42, 57, 61, 63, 11, 3], ⟨346, true, (143379/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,5, false⟩, [43, 58, 62, 64, 63, 3], ⟨356, true, (171739/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,1, false⟩, [44, 59, 63, 65, 2, 3], ⟨136, true, (145351/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [45, 60, 64, 66, 63, 8, 7], ⟨567, true, (106187/1000000)⟩⟩]
def state16 : List Endpoint := [⟨567, true, (106187/1000000)⟩, ⟨136, true, (145351/1000000)⟩, ⟨356, true, (171739/1000000)⟩, ⟨346, true, (143379/1000000)⟩, ⟨13, true, (319577/1000000)⟩, ⟨123, true, (1789/5000)⟩, ⟨235, true, (187967/500000)⟩, ⟨234, true, (164679/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [43, 2, 10, 61, 68, 4, 19], ⟨16, true, (154443/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [38, 48, 49, 1, 20, 0, 63], ⟨17, true, (26717/200000)⟩⟩, ⟨.polynomial 15, [66, 0, 52], ⟨15, true, (63917/200000)⟩⟩, ⟨.polynomial 16, [64, 62, 6], ⟨234, true, (329379/1000000)⟩⟩, ⟨.polynomial 18, [65, 15, 5], ⟨123, true, (357827/1000000)⟩⟩, ⟨.polynomial 1, [74, 61, 9, 1, 47], ⟨34, true, (169453/500000)⟩⟩, ⟨.polynomial 2, [0, 67, 71, 2, 52], ⟨346, true, (717/5000)⟩⟩, ⟨.polynomial 19, [11, 68, 72, 2, 53], ⟨136, true, (36339/250000)⟩⟩]
def state17 : List Endpoint := [⟨136, true, (36339/250000)⟩, ⟨346, true, (717/5000)⟩, ⟨34, true, (169453/500000)⟩, ⟨123, true, (357827/1000000)⟩, ⟨234, true, (329379/1000000)⟩, ⟨15, true, (63917/200000)⟩, ⟨17, true, (26717/200000)⟩, ⟨16, true, (154443/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨136, true, (36339/250000)⟩, ⟨346, true, (717/5000)⟩, ⟨34, true, (169453/500000)⟩, ⟨123, true, (357827/1000000)⟩, ⟨15, true, (63917/200000)⟩, ⟨356, true, (171739/1000000)⟩, ⟨13, true, (319577/1000000)⟩, ⟨357, true, (33433/250000)⟩, ⟨256, true, (55599/500000)⟩, ⟨15, false, (62999/100000)⟩, ⟨149, true, (1/5)⟩, ⟨248, true, (1/5)⟩, ⟨13, false, (62999/100000)⟩, ⟨569, false, (659989/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 5, 10, 12, 16, 18, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 20, [30, 43, 4, 37, 6, 8, 21], ⟨126, true, (23897/200000)⟩⟩, ⟨.polynomial 21, [34, 0, 30, 38, 31, 36, 16], ⟨256, true, (111199/1000000)⟩⟩, ⟨.polynomial 5, [47, 28, 5, 42, 46, 9, 14], ⟨257, true, (91/800)⟩⟩, ⟨.polynomial 22, [5, 29, 35, 43, 9, 31, 23], ⟨357, true, (66873/500000)⟩⟩, ⟨.polynomial 6, [41, 39, 5], ⟨234, true, (1647/5000)⟩⟩, ⟨.polynomial 24, [42, 4, 5], ⟨123, true, (357841/1000000)⟩⟩, ⟨.polynomial 9, [10], ⟨13, true, (63917/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [29, 44, 48, 50, 9, 2], ⟨346, true, (35851/250000)⟩⟩]
def state18 : List Endpoint := [⟨346, true, (35851/250000)⟩, ⟨13, true, (63917/200000)⟩, ⟨123, true, (357841/1000000)⟩, ⟨234, true, (1647/5000)⟩, ⟨357, true, (66873/500000)⟩, ⟨257, true, (91/800)⟩, ⟨256, true, (111199/1000000)⟩, ⟨126, true, (23897/200000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 3,1, false⟩, [30, 45, 49, 51, 1, 2], ⟨136, true, (145361/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [31, 46, 50, 52, 49, 6, 5], ⟨567, true, (21239/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [29, 15, 8, 47, 54, 3, 14], ⟨16, true, (77223/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [24, 34, 35, 1, 15, 0, 49], ⟨17, true, (66793/500000)⟩⟩, ⟨.polynomial 27, [5, 26], ⟨39, true, (6653/25000)⟩⟩, ⟨.polynomial 15, [53, 1, 39], ⟨15, true, (159793/500000)⟩⟩, ⟨.polynomial 16, [51, 49, 6], ⟨234, true, (82351/250000)⟩⟩, ⟨.polynomial 18, [52, 14, 6], ⟨123, true, (178923/500000)⟩⟩]
def state19 : List Endpoint := [⟨123, true, (178923/500000)⟩, ⟨234, true, (82351/250000)⟩, ⟨15, true, (159793/500000)⟩, ⟨39, true, (6653/25000)⟩, ⟨17, true, (66793/500000)⟩, ⟨16, true, (77223/500000)⟩, ⟨567, true, (21239/200000)⟩, ⟨136, true, (145361/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 1, [61, 48, 9, 1, 34], ⟨34, true, (169461/500000)⟩⟩, ⟨.polynomial 2, [0, 54, 58, 2, 39], ⟨346, true, (8963/62500)⟩⟩, ⟨.polynomial 19, [11, 55, 59, 2, 40], ⟨136, true, (72681/500000)⟩⟩, ⟨.polynomial 28, [52, 57, 48, 6, 51, 58, 36], ⟨49, true, (14557/62500)⟩⟩, ⟨.polynomial 20, [50, 63, 6, 57, 13, 18, 41], ⟨126, true, (119487/1000000)⟩⟩, ⟨.polynomial 21, [54, 0, 50, 58, 51, 56, 36], ⟨256, true, (139/1250)⟩⟩, ⟨.polynomial 5, [67, 48, 6, 62, 66, 18, 34], ⟨257, true, (22751/200000)⟩⟩, ⟨.polynomial 22, [6, 49, 55, 63, 16, 51, 43], ⟨357, true, (133749/1000000)⟩⟩]
def state20 : List Endpoint := [⟨357, true, (133749/1000000)⟩, ⟨257, true, (22751/200000)⟩, ⟨256, true, (139/1250)⟩, ⟨126, true, (119487/1000000)⟩, ⟨49, true, (14557/62500)⟩, ⟨136, true, (72681/500000)⟩, ⟨346, true, (8963/62500)⟩, ⟨34, true, (169461/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 6, [61, 59, 6], ⟨234, true, (5147/15625)⟩⟩, ⟨.polynomial 7, [62, 3, 30], ⟨235, true, (375939/1000000)⟩⟩, ⟨.polynomial 24, [63, 5, 7], ⟨123, true, (357849/1000000)⟩⟩, ⟨.polynomial 9, [13], ⟨13, true, (159793/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [50, 65, 69, 71, 11, 3], ⟨346, true, (143409/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,5, false⟩, [51, 66, 70, 72, 71, 3], ⟨356, true, (8587/50000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,1, false⟩, [52, 67, 71, 73, 2, 3], ⟨136, true, (145363/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [53, 68, 72, 74, 71, 8, 7], ⟨567, true, (106197/1000000)⟩⟩]
def state21 : List Endpoint := [⟨567, true, (106197/1000000)⟩, ⟨136, true, (145363/1000000)⟩, ⟨356, true, (8587/50000)⟩, ⟨346, true, (143409/1000000)⟩, ⟨13, true, (159793/500000)⟩, ⟨123, true, (357849/1000000)⟩, ⟨235, true, (375939/1000000)⟩, ⟨234, true, (5147/15625)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨567, true, (106197/1000000)⟩, ⟨136, true, (145363/1000000)⟩, ⟨356, true, (8587/50000)⟩, ⟨346, true, (143409/1000000)⟩, ⟨13, true, (159793/500000)⟩, ⟨256, true, (139/1250)⟩, ⟨126, true, (119487/1000000)⟩, ⟨49, true, (14557/62500)⟩, ⟨15, true, (159793/500000)⟩, ⟨17, true, (66793/500000)⟩, ⟨15, false, (62999/100000)⟩, ⟨149, true, (1/5)⟩, ⟨248, true, (1/5)⟩, ⟨13, false, (62999/100000)⟩, ⟨569, false, (659989/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 10, 11, 12, 18, 20, 41, 42, 43, 44, 45, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [10, 25, 9, 37, 39, 5, 6], ⟨267, true, (100769/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [19, 3, 6, 35, 41, 5, 9], ⟨16, true, (154447/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [18, 27, 28, 29, 5, 4, 3], ⟨367, true, (74151/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [17, 25, 26, 3, 11, 1, 38], ⟨17, true, (133587/1000000)⟩⟩, ⟨.polynomial 15, [41, 0, 29], ⟨15, true, (319587/1000000)⟩⟩, ⟨.polynomial 16, [39, 37, 8], ⟨234, true, (329409/1000000)⟩⟩, ⟨.polynomial 18, [40, 12, 7], ⟨123, true, (7157/20000)⟩⟩, ⟨.polynomial 29, [41, 6, 4], ⟨237, true, (342071/1000000)⟩⟩]
def state22 : List Endpoint := [⟨237, true, (342071/1000000)⟩, ⟨123, true, (7157/20000)⟩, ⟨234, true, (329409/1000000)⟩, ⟨15, true, (319587/1000000)⟩, ⟨17, true, (133587/1000000)⟩, ⟨367, true, (74151/500000)⟩, ⟨16, true, (154447/1000000)⟩, ⟨267, true, (100769/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 30, [8, 31, 30], ⟨569, true, (292197/1000000)⟩⟩, ⟨.polynomial 1, [50, 39, 13, 3, 26], ⟨34, true, (13557/40000)⟩⟩, ⟨.polynomial 2, [0, 44, 48, 4, 31], ⟨346, true, (14341/100000)⟩⟩, ⟨.polynomial 22, [1, 36, 41, 48, 15, 38, 30], ⟨357, true, (107/800)⟩⟩, ⟨.polynomial 6, [46, 44, 1], ⟨234, true, (32941/100000)⟩⟩, ⟨.polynomial 9, [8], ⟨13, true, (319587/1000000)⟩⟩, ⟨.polynomial 1, [55, 44, 0, 1, 31], ⟨34, true, (169463/500000)⟩⟩, ⟨.polynomial 2, [0, 49, 53, 2, 36], ⟨346, true, (143411/1000000)⟩⟩]
def state23 : List Endpoint := [⟨346, true, (143411/1000000)⟩, ⟨34, true, (169463/500000)⟩, ⟨13, true, (319587/1000000)⟩, ⟨234, true, (32941/100000)⟩, ⟨357, true, (107/800)⟩, ⟨346, true, (14341/100000)⟩, ⟨34, true, (13557/40000)⟩, ⟨569, true, (292197/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 20, [44, 55, 11, 50, 2, 21, 36], ⟨126, true, (1867/15625)⟩⟩, ⟨.polynomial 5, [58, 42, 10, 54, 57, 5, 30], ⟨257, true, (113757/1000000)⟩⟩, ⟨.polynomial 6, [52, 50, 2], ⟨234, true, (329411/1000000)⟩⟩, ⟨.polynomial 24, [53, 2, 20], ⟨123, true, (357851/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,1, false⟩, [41, 54, 58, 59, 6, 0], ⟨136, true, (36341/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [42, 55, 59, 60, 58, 3, 9], ⟨567, true, (53099/500000)⟩⟩]
def state24 : List Endpoint := [⟨567, true, (53099/500000)⟩, ⟨136, true, (36341/250000)⟩, ⟨123, true, (357851/1000000)⟩, ⟨234, true, (329411/1000000)⟩, ⟨257, true, (113757/1000000)⟩, ⟨126, true, (1867/15625)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-319587/1000000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-14557/62500),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-279/1000),[])]
def factor5 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-319587/1000000),[])]
def factor6 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-329411/1000000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-1/5),[])]
def factor10 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor12 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-1/5),[])]
def factor13 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-292197/1000000),[])]
def factor16 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-154447/1000000),[])]
def factor17 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-36341/250000),[])]
def factor18 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-342071/1000000),[])]
def factor19 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-133587/1000000),[])]
def factor21 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-107/800),[])]
def factor22 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-100769/1000000),[])]
def factor24 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-53099/500000),[])]
def factor25 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state24, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (319587/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((319587/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (14557/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((14557/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨15, true, (319587/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((319587/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (329411/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((329411/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (1/5)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((1/5):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (1/5)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((1/5):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (292197/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((292197/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (154447/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((154447/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (36341/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((36341/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (342071/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((342071/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (133587/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((133587/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (107/800)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((107/800):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (100769/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((100769/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (53099/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((53099/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((188147/500000),(819/1600)), ((45951/250000),(48971/125000)), ((673437/1000000),(874703/1000000)), ((475553/1000000),(28759/40000)), ((631631/1000000),(220/251)), ((367571/500000),(865741/1000000)), ((15733/50000),(462999/1000000)), ((134607/1000000),(44283/200000)), ((19447/62500),(33863/62500)), ((700089/1000000),(865741/1000000)), ((794161/1000000),1), ((134259/1000000),(31657/55000)), ((45951/250000),(433269/1000000)), ((224197/250000),1)]

def box0 : Box := [((370523/1000000),(819/1600)), ((45951/250000),(48971/125000)), ((631631/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((367571/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(370523/1000000)⟩, ⟨0,1,false,(48971/125000)⟩, ⟨0,2,true,(76029/125000)⟩, ⟨1,1,true,(45951/250000)⟩, ⟨1,5,true,(151977/250000)⟩, ⟨2,0,false,(819/1600)⟩, ⟨2,2,true,(631631/1000000)⟩, ⟨2,5,true,(367571/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((370523/1000000),(819/1600)), ((45951/250000),(48971/125000)), ((631631/1000000),(220/251)), ((475553/1000000),(220/251)), ((631631/1000000),(220/251)), ((367571/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((134259/1000000),(31657/55000)), ((45951/250000),(433269/1000000)), ((155507/200000),1)]
def cutGroup1 : List Cut := [⟨3,13,true,(610091/1000000)⟩, ⟨4,4,true,(566731/1000000)⟩, ⟨4,12,false,(433269/1000000)⟩, ⟨4,13,true,(155507/200000)⟩, ⟨5,4,true,(631631/1000000)⟩, ⟨6,12,true,(45951/250000)⟩, ⟨7,11,true,(134259/1000000)⟩, ⟨8,3,true,(475553/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((370523/1000000),(819/1600)), ((45951/250000),(48971/125000)), ((631631/1000000),(874703/1000000)), ((475553/1000000),(28759/40000)), ((631631/1000000),(220/251)), ((367571/500000),(865741/1000000)), ((31/251),(220/251)), ((134607/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((794161/1000000),1), ((134259/1000000),(31657/55000)), ((45951/250000),(433269/1000000)), ((224197/250000),1)]
def cutGroup2 : List Cut := [⟨9,10,true,(33563/62500)⟩, ⟨10,2,false,(874703/1000000)⟩, ⟨10,10,true,(794161/1000000)⟩, ⟨11,3,false,(28759/40000)⟩, ⟨12,13,true,(82267/100000)⟩, ⟨13,5,false,(865741/1000000)⟩, ⟨13,13,true,(224197/250000)⟩, ⟨14,7,true,(134607/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((370523/1000000),(819/1600)), ((45951/250000),(48971/125000)), ((631631/1000000),(874703/1000000)), ((475553/1000000),(28759/40000)), ((631631/1000000),(220/251)), ((367571/500000),(865741/1000000)), ((77969/250000),(142699/250000)), ((134607/1000000),(195437/500000)), ((269753/1000000),(92813/125000)), ((495109/1000000),(865741/1000000)), ((794161/1000000),1), ((134259/1000000),(31657/55000)), ((45951/250000),(433269/1000000)), ((224197/250000),1)]
def cutGroup3 : List Cut := [⟨15,7,false,(578171/1000000)⟩, ⟨16,6,true,(77969/250000)⟩, ⟨17,6,false,(142699/250000)⟩, ⟨17,7,false,(195437/500000)⟩, ⟨18,9,true,(495109/1000000)⟩, ⟨19,9,false,(865741/1000000)⟩, ⟨20,8,true,(269753/1000000)⟩, ⟨21,8,false,(92813/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((188147/500000),(819/1600)), ((45951/250000),(48971/125000)), ((631631/1000000),(874703/1000000)), ((475553/1000000),(28759/40000)), ((631631/1000000),(220/251)), ((367571/500000),(865741/1000000)), ((15733/50000),(142699/250000)), ((134607/1000000),(195437/500000)), ((19447/62500),(33863/62500)), ((700089/1000000),(865741/1000000)), ((794161/1000000),1), ((134259/1000000),(31657/55000)), ((45951/250000),(433269/1000000)), ((224197/250000),1)]
def cutGroup4 : List Cut := [⟨22,8,true,(69201/250000)⟩, ⟨23,6,true,(15733/50000)⟩, ⟨24,8,false,(706351/1000000)⟩, ⟨25,8,true,(19447/62500)⟩, ⟨26,9,true,(644781/1000000)⟩, ⟨27,8,false,(33863/62500)⟩, ⟨27,9,true,(700089/1000000)⟩, ⟨28,0,true,(188147/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨28,2,true,(673437/1000000)⟩, ⟨28,6,false,(462999/1000000)⟩, ⟨28,7,false,(44283/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state24, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state24, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor29.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor29 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : False := by
  have hs := signs_hold p hc hEHQ hAFP hAFQ hACP hBEP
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
  exact coordinate_false p hs hstate24

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmpmm
