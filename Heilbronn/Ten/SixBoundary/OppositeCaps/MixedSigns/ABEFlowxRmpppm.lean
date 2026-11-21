module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFRegion

/-! The scalar contradiction of the AB/EF route rmpppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rmpppm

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

open MixedSigns.AB_EF (base)

def facts : List SFact := [Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (6,5,3) false, Bracket.fact (6,5,2) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (4,6,1) false, Bracket.fact (7,2,1) false, Bracket.fact (7,2,5) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (7,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) true, Bracket.fact (3,5,7) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) true :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (4,6,0) false) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (5,6,8) true) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 5, .central false, .hull 2, false, false⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,5,3) false) :: (Bracket.fact (6,5,2) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,2) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 4, .hull 6, false, false⟩, ⟨2, .central false, .hull 3, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht8 (by rfl)
  let tb22 := (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,2) false) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: tb16
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨1, .central false, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
  exact ht22

def seeds : List Endpoint := [⟨145, false, (31657/55000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((31657/55000))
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
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,6⟩
def clause : Clause := [[(-1,[24, 126]), (1,[12, 246]), (-1,[26, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,1,6,8⟩
def clause : Clause := [[(1,[12, 268]), (-1,[26, 128]), (-1,[28, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,3,4,1,6⟩
def clause : Clause := [[(-1,[234, 126]), (1,[123, 246]), (-1,[236, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,1,7⟩
def clause : Clause := [[(1,[35, 137]), (-1,[13, 357]), (-1,[37, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [[(-1,[345, 147]), (-1,[134, 457]), (1,[347, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,3,1,7,8⟩
def clause : Clause := [[(-1,[134, 478]), (1,[347, 148]), (-1,[348, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (-1,[45, 357]), (1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 1 0 3 4 6
def clause : Clause := [[(-1,[34, 126]), (1,[346, 12]), (-1,[46, 123]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 1 0 3 6 8
def clause : Clause := [[(-1,[36, 128]), (1,[368, 12]), (-1,[68, 123]), (-1,[38, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 8 0 3 4 5
def clause : Clause := [[(1,[34, 258]), (-1,[345, 28]), (-1,[45, 238]), (-1,[35, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 7 0 2 1 6
def clause : Clause := [[(1,[12, 367]), (-1,[126, 37]), (-1,[16, 237]), (-1,[26, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def terms : SignedPoly := [(1,[(0,5,1)]),(-1,[(0,2,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := earSupportTerms (5,0,2,8,4) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨0,2,4,5,1⟩
def clause : Clause := [[(-1,[24, 15]), (1,[25, 14]), (-1,[12, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [[(1,[25, 18]), (-1,[12, 58]), (-1,[28, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (-1,[14, 347]), (1,[47, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [[(-1,[34, 478]), (-1,[47, 348]), (1,[48, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(-1,[236, 156]), (1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 0 8 3 4 5 1
def clause : Clause := [[(-1,[345, 18]), (-1,[145, 38]), (-1,[135, 48]), (1,[134, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(-1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 7 0 4 5 1
def clause : Clause := [[(1,[45, 137]), (-1,[145, 37]), (-1,[15, 347]), (-1,[14, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (1,[134, 57]), (-1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.quad (3,8,4,5) [7] true
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.quad (4,5,9,1) [7] false
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.supportPent (5,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨4,0,3,5,7⟩
def clause : Clause := [[(-1,[34, 457]), (1,[45, 347]), (-1,[47, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨6,0,2,5,1⟩
def clause : Clause := [[(-1,[26, 156]), (-1,[56, 126]), (1,[16, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (1,[136, 25]), (-1,[126, 35]), (-1,[236, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 1 7 0 3 4 5
def clause : Clause := [[(-1,[34, 157]), (-1,[345, 17]), (1,[45, 137]), (-1,[35, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [[(1,[12]), (-1,[16]), (-1,[26]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.supportPent (5,1,0,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [[(-1,[25, 478]), (-1,[258, 47]), (1,[58, 247]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨4,0,2,5,7⟩
def clause : Clause := [[(-1,[24, 457]), (1,[45, 247]), (-1,[47, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.supportPent (7,4,8,6,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨1,3,4,8,9⟩
def clause : Clause := [[(1,[134, 189]), (-1,[138, 149]), (-1,[139, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 2 6 0 3 1 7
def clause : Clause := [[(1,[13, 267]), (-1,[137, 26]), (-1,[17, 236]), (-1,[37, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 1 6 0 2 5 8
def clause : Clause := [[(1,[25, 168]), (-1,[258, 16]), (-1,[58, 126]), (-1,[28, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [[(-1,[26]), (-1,[67]), (1,[27]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    signed_clause hs C28.terms (by simpa [C28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.1) (by decide +kernel),
    signed_clause hs C29.terms (by
      have h := p.upper_area.1
      norm_num [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C30.terms (by
      have h := p.upper_area.2
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C31.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C32.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 5 0 2 8 4 true (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,0,2) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,2,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (3,8,4,5) [7] true (by decide +kernel),
    quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel),
    support_pent_clause p.domain hs (5,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,1,0,8,4) true (by decide +kernel) (by decide +kernel),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,4,8,6,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [12, 47, 38], ⟨246, false, (63/125)⟩⟩, ⟨.polynomial 1, [3, 19, 17], ⟨347, false, (194791/500000)⟩⟩, ⟨.polynomial 2, [51, 25, 49, 28, 12], ⟨246, true, (75469/500000)⟩⟩, ⟨.polynomial 3, [51, 28, 49, 29, 15], ⟨128, true, (3269/15625)⟩⟩, ⟨.polynomial 4, [51, 0, 50, 27, 14], ⟨268, true, (104761/1000000)⟩⟩, ⟨.polynomial 5, [37, 28, 35, 31, 4], ⟨123, true, (3819/40000)⟩⟩, ⟨.polynomial 6, [50, 26, 46, 28, 15], ⟨358, true, (17471/125000)⟩⟩, ⟨.polynomial 7, [50, 25, 48, 26, 15], ⟨137, true, (164701/1000000)⟩⟩]
def state0 : List Endpoint := [⟨137, true, (164701/1000000)⟩, ⟨358, true, (17471/125000)⟩, ⟨123, true, (3819/40000)⟩, ⟨268, true, (104761/1000000)⟩, ⟨128, true, (3269/15625)⟩, ⟨246, true, (75469/500000)⟩, ⟨347, false, (194791/500000)⟩, ⟨246, false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [51, 1, 48, 27, 16], ⟨138, true, (44897/250000)⟩⟩, ⟨.polynomial 9, [36, 24, 35, 25, 9], ⟨247, true, (22731/200000)⟩⟩, ⟨.polynomial 10, [32, 25, 31, 26, 10], ⟨347, true, (22731/200000)⟩⟩, ⟨.polynomial 11, [32, 25, 31, 26, 9], ⟨148, true, (30879/250000)⟩⟩, ⟨.polynomial 12, [56, 28, 51, 30, 14], ⟨57, true, (22731/200000)⟩⟩, ⟨.polynomial 13, [32, 29, 31, 30, 15], ⟨157, true, (22731/200000)⟩⟩, ⟨.polynomial 14, [36, 50, 31, 56, 33, 52, 15], ⟨56, true, (104239/1000000)⟩⟩, ⟨.polynomial 15, [60, 38, 53, 9, 57, 41, 25], ⟨346, true, (6857/40000)⟩⟩]
def state1 : List Endpoint := [⟨346, true, (6857/40000)⟩, ⟨56, true, (104239/1000000)⟩, ⟨157, true, (22731/200000)⟩, ⟨57, true, (22731/200000)⟩, ⟨148, true, (30879/250000)⟩, ⟨347, true, (22731/200000)⟩, ⟨247, true, (22731/200000)⟩, ⟨138, true, (44897/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [58, 12, 49, 10, 56, 39, 26], ⟨368, true, (125247/1000000)⟩⟩, ⟨.polynomial 17, [39, 63, 56, 45, 61, 42, 26], ⟨258, true, (85341/500000)⟩⟩, ⟨.polynomial 18, [41, 59, 54, 47, 65, 10, 28], ⟨367, true, (28791/250000)⟩⟩, ⟨.polynomial 19, [66, 57, 16], ⟨24, true, (168469/500000)⟩⟩, ⟨.polynomial 20, [67, 53, 15], ⟨28, true, (290761/1000000)⟩⟩, ⟨.polynomial 21, [63, 59, 5], ⟨34, true, (14297/40000)⟩⟩, ⟨.polynomial 22, [64, 56, 3], ⟨37, true, (75291/250000)⟩⟩, ⟨.polynomial 23, [65, 56, 6], ⟨38, true, (311247/1000000)⟩⟩]
def state2 : List Endpoint := [⟨38, true, (311247/1000000)⟩, ⟨37, true, (75291/250000)⟩, ⟨34, true, (14297/40000)⟩, ⟨28, true, (290761/1000000)⟩, ⟨24, true, (168469/500000)⟩, ⟨367, true, (28791/250000)⟩, ⟨258, true, (85341/500000)⟩, ⟨368, true, (125247/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [61, 11, 40], ⟨45, true, (59931/200000)⟩⟩, ⟨.polynomial 25, [15, 49, 41], ⟨245, true, (59931/200000)⟩⟩, ⟨.polynomial 26, [15, 44, 42], ⟨345, true, (59931/200000)⟩⟩, ⟨.polynomial 27, [43, 42, 13], ⟨145, true, (59931/200000)⟩⟩, ⟨.polynomial 28, [76], ⟨15, true, (279/1000)⟩⟩, ⟨.polynomial 29, [1], ⟨134, false, (140069/200000)⟩⟩, ⟨.polynomial 30, [3], ⟨135, false, (140069/200000)⟩⟩, ⟨.polynomial 31, [], ⟨458, false, (249/1000)⟩⟩]
def state3 : List Endpoint := [⟨458, false, (249/1000)⟩, ⟨135, false, (140069/200000)⟩, ⟨134, false, (140069/200000)⟩, ⟨15, true, (279/1000)⟩, ⟨145, true, (59931/200000)⟩, ⟨345, true, (59931/200000)⟩, ⟨245, true, (59931/200000)⟩, ⟨45, true, (59931/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [], ⟨459, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [43, 56, 69, 80, 13, 59], ⟨246, true, (163371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,8, false⟩, [44, 57, 70, 81, 13, 30], ⟨268, true, (26821/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [45, 58, 71, 82, 13, 67, 56], ⟨346, true, (44171/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [46, 59, 72, 83, 80, 67, 55], ⟨356, true, (23523/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [47, 60, 73, 84, 14, 66, 29], ⟨367, true, (153053/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [48, 61, 74, 85, 14, 66, 29], ⟨368, true, (158411/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [48, 3, 77, 81, 10, 58, 11], ⟨156, true, (297401/1000000)⟩⟩]
def state4 : List Endpoint := [⟨156, true, (297401/1000000)⟩, ⟨368, true, (158411/1000000)⟩, ⟨367, true, (153053/1000000)⟩, ⟨356, true, (23523/100000)⟩, ⟨346, true, (44171/200000)⟩, ⟨268, true, (26821/250000)⟩, ⟨246, true, (163371/1000000)⟩, ⟨459, false, (249/1000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 2,4, true⟩, [46, 1, 73, 82, 52, 72, 65], ⟨246, false, (436973/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [47, 2, 74, 83, 52, 72, 23], ⟨256, false, (212211/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [44, 58, 60, 31, 86, 17], ⟨57, true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [45, 59, 61, 32, 62, 15], ⟨157, true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [44, 0, 59, 60, 82, 29, 80], ⟨67, true, (18963/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [45, 1, 60, 61, 77, 76, 39], ⟨237, true, (93399/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [46, 2, 61, 62, 20, 72], ⟨247, true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [47, 3, 62, 63, 20, 68], ⟨347, true, (1828/15625)⟩⟩]
def state5 : List Endpoint := [⟨347, true, (1828/15625)⟩, ⟨247, true, (1828/15625)⟩, ⟨237, true, (93399/1000000)⟩, ⟨67, true, (18963/200000)⟩, ⟨157, true, (1828/15625)⟩, ⟨57, true, (1828/15625)⟩, ⟨256, false, (212211/500000)⟩, ⟨246, false, (436973/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨347, true, (1828/15625)⟩, ⟨247, true, (1828/15625)⟩, ⟨237, true, (93399/1000000)⟩, ⟨67, true, (18963/200000)⟩, ⟨157, true, (1828/15625)⟩, ⟨57, true, (1828/15625)⟩, ⟨256, false, (212211/500000)⟩, ⟨246, false, (436973/1000000)⟩, ⟨156, true, (297401/1000000)⟩, ⟨368, true, (158411/1000000)⟩, ⟨367, true, (153053/1000000)⟩, ⟨356, true, (23523/100000)⟩, ⟨346, true, (44171/200000)⟩, ⟨268, true, (26821/250000)⟩, ⟨246, true, (163371/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨135, false, (140069/200000)⟩, ⟨134, false, (140069/200000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (59931/200000)⟩, ⟨56, true, (104239/1000000)⟩, ⟨148, true, (30879/250000)⟩, ⟨347, false, (194791/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 33, 36, 46, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 71, 72, 73, 74, 76, 78, 80, 81, 83, 84, 85, 86, 90, 91, 95, 96, 98] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 33, [20, 16], ⟨58, true, (129657/500000)⟩⟩, ⟨.polynomial 0, [59, 56, 15], ⟨24, true, (349371/1000000)⟩⟩, ⟨.polynomial 34, [60, 53, 15], ⟨28, true, (73321/250000)⟩⟩, ⟨.polynomial 35, [59, 58, 15], ⟨34, true, (81371/200000)⟩⟩, ⟨.polynomial 36, [60, 25, 15], ⟨35, true, (432469/1000000)⟩⟩, ⟨.polynomial 37, [61, 8, 15], ⟨37, true, (85217/250000)⟩⟩, ⟨.polynomial 38, [62, 57, 15], ⟨38, true, (344411/1000000)⟩⟩, ⟨.polynomial 39, [61, 12, 46], ⟨45, true, (18937/62500)⟩⟩]
def state6 : List Endpoint := [⟨45, true, (18937/62500)⟩, ⟨38, true, (344411/1000000)⟩, ⟨37, true, (85217/250000)⟩, ⟨35, true, (432469/1000000)⟩, ⟨34, true, (81371/200000)⟩, ⟨28, true, (73321/250000)⟩, ⟨24, true, (349371/1000000)⟩, ⟨58, true, (129657/500000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 40, [9, 53, 47], ⟨245, true, (18937/62500)⟩⟩, ⟨.polynomial 1, [9, 49, 48], ⟨345, true, (18937/62500)⟩⟩, ⟨.polynomial 41, [49, 48, 14], ⟨145, true, (18937/62500)⟩⟩, ⟨.polynomial 42, [9, 30, 70, 3, 45], ⟨14, true, (263781/1000000)⟩⟩, ⟨.polynomial 43, [71, 11, 9, 31, 46], ⟨18, true, (223441/1000000)⟩⟩, ⟨.polynomial 2, [11, 57, 71, 60, 46], ⟨246, true, (166039/1000000)⟩⟩, ⟨.polynomial 5, [64, 58, 63, 61, 21], ⟨123, true, (2753/25000)⟩⟩, ⟨.polynomial 6, [10, 57, 8, 5, 47], ⟨358, true, (21531/125000)⟩⟩]
def state7 : List Endpoint := [⟨358, true, (21531/125000)⟩, ⟨123, true, (2753/25000)⟩, ⟨246, true, (166039/1000000)⟩, ⟨18, true, (223441/1000000)⟩, ⟨14, true, (263781/1000000)⟩, ⟨145, true, (18937/62500)⟩, ⟨345, true, (18937/62500)⟩, ⟨245, true, (18937/62500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 8, [73, 0, 9, 57, 47], ⟨138, true, (277/1250)⟩⟩, ⟨.polynomial 44, [67, 58, 2, 7, 35], ⟨235, true, (13/125)⟩⟩, ⟨.polynomial 45, [14, 56, 6, 18, 36], ⟨47, true, (98091/1000000)⟩⟩, ⟨.polynomial 46, [15, 56, 0, 61, 42], ⟨48, true, (120539/1000000)⟩⟩, ⟨.polynomial 9, [11, 58, 67, 59, 44], ⟨247, true, (117531/1000000)⟩⟩, ⟨.polynomial 10, [11, 59, 64, 60, 45], ⟨347, true, (117531/1000000)⟩⟩, ⟨.polynomial 13, [63, 61, 62, 11, 47], ⟨157, true, (117531/1000000)⟩⟩, ⟨.polynomial 47, [80, 12, 42, 66, 40], ⟨14, true, (144891/500000)⟩⟩]
def state8 : List Endpoint := [⟨14, true, (144891/500000)⟩, ⟨157, true, (117531/1000000)⟩, ⟨347, true, (117531/1000000)⟩, ⟨247, true, (117531/1000000)⟩, ⟨48, true, (120539/1000000)⟩, ⟨47, true, (98091/1000000)⟩, ⟨235, true, (13/125)⟩, ⟨138, true, (277/1250)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 48, [73, 32, 68, 35, 30], ⟨136, true, (11671/100000)⟩⟩, ⟨.polynomial 14, [15, 78, 14, 81, 66, 80, 43], ⟨56, true, (34207/250000)⟩⟩, ⟨.polynomial 49, [16, 13, 15, 19, 67, 6, 44], ⟨58, true, (318719/1000000)⟩⟩, ⟨.polynomial 50, [22, 71, 68, 85, 46, 76, 57], ⟨256, true, (160059/1000000)⟩⟩, ⟨.polynomial 51, [12, 86, 1, 77, 21, 0, 59], ⟨268, true, (114987/1000000)⟩⟩, ⟨.polynomial 52, [18, 23, 48, 7, 5, 69, 57], ⟨137, true, (118131/500000)⟩⟩, ⟨.polynomial 53, [25, 68, 49, 8, 87, 69, 47], ⟨47, true, (70649/500000)⟩⟩, ⟨.polynomial 54, [27, 8, 7, 71, 88, 70, 49], ⟨57, true, (143807/1000000)⟩⟩]
def state9 : List Endpoint := [⟨57, true, (143807/1000000)⟩, ⟨47, true, (70649/500000)⟩, ⟨137, true, (118131/500000)⟩, ⟨268, true, (114987/1000000)⟩, ⟨256, true, (160059/1000000)⟩, ⟨58, true, (318719/1000000)⟩, ⟨56, true, (34207/250000)⟩, ⟨136, true, (11671/100000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨57, true, (143807/1000000)⟩, ⟨47, true, (70649/500000)⟩, ⟨137, true, (118131/500000)⟩, ⟨268, true, (114987/1000000)⟩, ⟨56, true, (34207/250000)⟩, ⟨136, true, (11671/100000)⟩, ⟨14, true, (144891/500000)⟩, ⟨157, true, (117531/1000000)⟩, ⟨347, true, (117531/1000000)⟩, ⟨247, true, (117531/1000000)⟩, ⟨235, true, (13/125)⟩, ⟨138, true, (277/1250)⟩, ⟨123, true, (2753/25000)⟩, ⟨246, true, (166039/1000000)⟩, ⟨38, true, (344411/1000000)⟩, ⟨37, true, (85217/250000)⟩, ⟨34, true, (81371/200000)⟩, ⟨237, true, (93399/1000000)⟩, ⟨356, true, (23523/100000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨148, true, (30879/250000)⟩, ⟨347, false, (194791/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 14, 15, 17, 18, 25, 26, 28, 34, 43, 47, 48, 51, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 90, 91, 92] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 19, [56, 54, 13], ⟨24, true, (352039/1000000)⟩⟩, ⟨.polynomial 20, [57, 52, 4], ⟨28, true, (300987/1000000)⟩⟩, ⟨.polynomial 55, [57, 6, 20], ⟨35, true, (232529/500000)⟩⟩, ⟨.polynomial 56, [58, 56, 8], ⟨13, true, (30271/100000)⟩⟩, ⟨.polynomial 24, [5, 4, 43], ⟨45, true, (75621/200000)⟩⟩, ⟨.polynomial 25, [14, 50, 44], ⟨245, true, (303531/1000000)⟩⟩, ⟨.polynomial 26, [14, 46, 45], ⟨345, true, (303531/1000000)⟩⟩, ⟨.polynomial 27, [46, 45, 14], ⟨145, true, (303531/1000000)⟩⟩]
def state10 : List Endpoint := [⟨145, true, (303531/1000000)⟩, ⟨345, true, (303531/1000000)⟩, ⟨245, true, (303531/1000000)⟩, ⟨45, true, (75621/200000)⟩, ⟨13, true, (30271/100000)⟩, ⟨35, true, (232529/500000)⟩, ⟨28, true, (300987/1000000)⟩, ⟨24, true, (352039/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [28], ⟨358, true, (1/5)⟩⟩, ⟨.polynomial 58, [28], ⟨149, true, (1/5)⟩⟩, ⟨.polynomial 59, [4, 30], ⟨258, true, (229651/1000000)⟩⟩, ⟨.polynomial 29, [3], ⟨134, false, (696469/1000000)⟩⟩, ⟨.polynomial 30, [5], ⟨135, false, (696469/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [46, 57, 66, 69, 12, 60], ⟨246, true, (166611/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [47, 58, 67, 70, 30, 64, 57], ⟨346, true, (115731/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [48, 59, 68, 71, 12, 25, 56], ⟨356, true, (25023/100000)⟩⟩]
def state11 : List Endpoint := [⟨356, true, (25023/100000)⟩, ⟨346, true, (115731/500000)⟩, ⟨246, true, (166611/1000000)⟩, ⟨135, false, (696469/1000000)⟩, ⟨134, false, (696469/1000000)⟩, ⟨258, true, (229651/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [49, 60, 69, 72, 31, 33, 18], ⟨367, true, (44289/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [50, 61, 70, 73, 31, 65, 28], ⟨368, true, (87271/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [50, 3, 72, 73, 39, 59, 10], ⟨156, true, (29783/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [48, 1, 70, 74, 53, 29, 8], ⟨256, false, (103279/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [45, 59, 60, 28, 16, 26, 41], ⟨17, true, (284573/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [46, 60, 61, 29, 62, 13], ⟨157, true, (58809/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [46, 0, 60, 61, 76, 26, 75], ⟨67, true, (100081/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [47, 1, 61, 62, 73, 33, 35], ⟨237, true, (97543/1000000)⟩⟩]
def state12 : List Endpoint := [⟨237, true, (97543/1000000)⟩, ⟨67, true, (100081/1000000)⟩, ⟨157, true, (58809/500000)⟩, ⟨17, true, (284573/1000000)⟩, ⟨256, false, (103279/250000)⟩, ⟨156, true, (29783/100000)⟩, ⟨368, true, (87271/500000)⟩, ⟨367, true, (44289/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [48, 2, 62, 63, 18, 71], ⟨247, true, (58809/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [49, 3, 63, 64, 18, 68], ⟨347, true, (58809/500000)⟩⟩, ⟨.polynomial 33, [21, 46], ⟨58, true, (327203/1000000)⟩⟩, ⟨.polynomial 0, [83, 81, 13], ⟨24, true, (352611/1000000)⟩⟩, ⟨.polynomial 35, [83, 82, 13], ⟨34, true, (208731/500000)⟩⟩, ⟨.polynomial 36, [84, 33, 13], ⟨35, true, (240029/500000)⟩⟩, ⟨.polynomial 37, [85, 7, 13], ⟨37, true, (370237/1000000)⟩⟩, ⟨.polynomial 38, [86, 82, 13], ⟨38, true, (180271/500000)⟩⟩]
def state13 : List Endpoint := [⟨38, true, (180271/500000)⟩, ⟨37, true, (370237/1000000)⟩, ⟨35, true, (240029/500000)⟩, ⟨34, true, (208731/500000)⟩, ⟨24, true, (352611/1000000)⟩, ⟨58, true, (327203/1000000)⟩, ⟨347, true, (58809/500000)⟩, ⟨247, true, (58809/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 40, [7, 77, 71], ⟨245, true, (151809/500000)⟩⟩, ⟨.polynomial 1, [7, 73, 72], ⟨345, true, (151809/500000)⟩⟩, ⟨.polynomial 41, [73, 72, 12], ⟨145, true, (151809/500000)⟩⟩, ⟨.polynomial 43, [92, 8, 33, 56, 69], ⟨18, true, (254007/1000000)⟩⟩, ⟨.polynomial 2, [8, 80, 92, 83, 69], ⟨246, true, (83367/500000)⟩⟩, ⟨.polynomial 60, [95, 28, 7, 85, 66], ⟨235, true, (2747/25000)⟩⟩, ⟨.polynomial 8, [34, 29, 6, 79, 69], ⟨138, true, (48731/200000)⟩⟩, ⟨.polynomial 61, [10, 78, 40, 5, 67], ⟨347, true, (118441/1000000)⟩⟩]
def state14 : List Endpoint := [⟨347, true, (118441/1000000)⟩, ⟨138, true, (48731/200000)⟩, ⟨235, true, (2747/25000)⟩, ⟨246, true, (83367/500000)⟩, ⟨18, true, (254007/1000000)⟩, ⟨145, true, (151809/500000)⟩, ⟨345, true, (151809/500000)⟩, ⟨245, true, (151809/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨347, true, (118441/1000000)⟩, ⟨138, true, (48731/200000)⟩, ⟨235, true, (2747/25000)⟩, ⟨246, true, (83367/500000)⟩, ⟨18, true, (254007/1000000)⟩, ⟨145, true, (151809/500000)⟩, ⟨345, true, (151809/500000)⟩, ⟨245, true, (151809/500000)⟩, ⟨38, true, (180271/500000)⟩, ⟨37, true, (370237/1000000)⟩, ⟨35, true, (240029/500000)⟩, ⟨34, true, (208731/500000)⟩, ⟨237, true, (97543/1000000)⟩, ⟨17, true, (284573/1000000)⟩, ⟨256, false, (103279/250000)⟩, ⟨156, true, (29783/100000)⟩, ⟨356, true, (25023/100000)⟩, ⟨135, false, (696469/1000000)⟩, ⟨134, false, (696469/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨13, true, (30271/100000)⟩, ⟨47, true, (70649/500000)⟩, ⟨56, true, (34207/250000)⟩, ⟨123, true, (2753/25000)⟩, ⟨458, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨148, true, (30879/250000)⟩, ⟨347, false, (194791/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 19, 20, 21, 24, 27, 28, 30, 31, 36, 41, 44, 52, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 98] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 46, [11, 42, 22, 47, 28], ⟨48, true, (26677/200000)⟩⟩, ⟨.polynomial 9, [8, 44, 53, 45, 30], ⟨247, true, (1838/15625)⟩⟩, ⟨.polynomial 13, [48, 46, 47, 7, 32], ⟨157, true, (1838/15625)⟩⟩, ⟨.polynomial 47, [24, 8, 29, 51, 20], ⟨14, true, (301981/1000000)⟩⟩, ⟨.polynomial 62, [64, 19, 27, 53, 18], ⟨16, true, (97849/1000000)⟩⟩, ⟨.polynomial 63, [29, 28, 54, 15, 59, 31, 44], ⟨136, true, (7759/62500)⟩⟩, ⟨.polynomial 14, [12, 1, 11, 65, 52, 64, 24], ⟨56, true, (139871/1000000)⟩⟩, ⟨.polynomial 49, [13, 11, 12, 15, 53, 6, 25], ⟨58, true, (87297/250000)⟩⟩]
def state15 : List Endpoint := [⟨58, true, (87297/250000)⟩, ⟨56, true, (139871/1000000)⟩, ⟨136, true, (7759/62500)⟩, ⟨16, true, (97849/1000000)⟩, ⟨14, true, (301981/1000000)⟩, ⟨157, true, (1838/15625)⟩, ⟨247, true, (1838/15625)⟩, ⟨48, true, (26677/200000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 50, [18, 57, 54, 68, 34, 62, 43], ⟨256, true, (33353/200000)⟩⟩, ⟨.polynomial 51, [29, 69, 1, 63, 17, 0, 45], ⟨268, true, (126869/1000000)⟩⟩, ⟨.polynomial 53, [20, 53, 36, 10, 31, 54, 27], ⟨47, true, (15197/100000)⟩⟩, ⟨.polynomial 64, [21, 53, 31, 0, 19, 55, 42], ⟨347, true, (30967/250000)⟩⟩, ⟨.polynomial 54, [23, 9, 8, 57, 33, 56, 30], ⟨57, true, (151253/1000000)⟩⟩, ⟨.polynomial 65, [24, 10, 19, 26, 23, 56, 46], ⟨137, true, (65273/250000)⟩⟩, ⟨.polynomial 19, [74, 72, 17], ⟨24, true, (176367/500000)⟩⟩, ⟨.polynomial 66, [75, 10, 64], ⟨12, true, (283849/1000000)⟩⟩]
def state16 : List Endpoint := [⟨12, true, (283849/1000000)⟩, ⟨24, true, (176367/500000)⟩, ⟨137, true, (65273/250000)⟩, ⟨57, true, (151253/1000000)⟩, ⟨347, true, (30967/250000)⟩, ⟨47, true, (15197/100000)⟩, ⟨268, true, (126869/1000000)⟩, ⟨256, true, (33353/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 20, [76, 72, 6], ⟨28, true, (312869/1000000)⟩⟩, ⟨.polynomial 55, [76, 10, 33], ⟨35, true, (483101/1000000)⟩⟩, ⟨.polynomial 56, [77, 13, 12], ⟨13, true, (314993/1000000)⟩⟩, ⟨.polynomial 25, [17, 69, 63], ⟨245, true, (18977/62500)⟩⟩, ⟨.polynomial 26, [8, 65, 64], ⟨345, true, (77467/250000)⟩⟩, ⟨.polynomial 27, [65, 64, 18], ⟨145, true, (18977/62500)⟩⟩, ⟨.polynomial 59, [2, 47], ⟨258, true, (229727/1000000)⟩⟩, ⟨.polynomial 28, [7], ⟨15, true, (283849/1000000)⟩⟩]
def state17 : List Endpoint := [⟨15, true, (283849/1000000)⟩, ⟨258, true, (229727/1000000)⟩, ⟨145, true, (18977/62500)⟩, ⟨345, true, (77467/250000)⟩, ⟨245, true, (18977/62500)⟩, ⟨13, true, (314993/1000000)⟩, ⟨35, true, (483101/1000000)⟩, ⟨28, true, (312869/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 29, [2], ⟨134, false, (43523/62500)⟩⟩, ⟨.polynomial 30, [4], ⟨135, false, (172533/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [64, 75, 21, 86, 11, 78], ⟨246, true, (4169/25000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [65, 76, 22, 87, 38, 82, 75], ⟨346, true, (116869/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [66, 77, 23, 88, 10, 30, 74], ⟨356, true, (128729/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [67, 78, 24, 89, 38, 41, 15], ⟨367, true, (191151/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [68, 79, 25, 90, 38, 83, 31], ⟨368, true, (11421/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [68, 3, 89, 90, 7, 77, 9], ⟨156, true, (18851/62500)⟩⟩]
def state18 : List Endpoint := [⟨156, true, (18851/62500)⟩, ⟨368, true, (11421/62500)⟩, ⟨367, true, (191151/1000000)⟩, ⟨356, true, (128729/500000)⟩, ⟨346, true, (116869/500000)⟩, ⟨246, true, (4169/25000)⟩, ⟨135, false, (172533/250000)⟩, ⟨134, false, (43523/62500)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [66, 1, 88, 91, 71, 34, 9], ⟨256, false, (206077/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, false⟩, [66, 77, 20, 22, 44, 12], ⟨347, true, (124513/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [64, 78, 79, 0, 15, 30, 10], ⟨17, true, (29181/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [65, 79, 80, 1, 81, 13], ⟨157, true, (23527/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [65, 0, 79, 80, 94, 29, 31], ⟨67, true, (25339/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [66, 1, 80, 81, 92, 39, 61], ⟨237, true, (98493/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [67, 2, 81, 82, 18, 90], ⟨247, true, (23527/200000)⟩⟩, ⟨.polynomial 0, [99, 97, 12], ⟨24, true, (8819/25000)⟩⟩]
def state19 : List Endpoint := [⟨24, true, (8819/25000)⟩, ⟨247, true, (23527/200000)⟩, ⟨237, true, (98493/1000000)⟩, ⟨67, true, (25339/250000)⟩, ⟨157, true, (23527/200000)⟩, ⟨17, true, (29181/100000)⟩, ⟨347, true, (124513/1000000)⟩, ⟨256, false, (206077/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨24, true, (8819/25000)⟩, ⟨247, true, (23527/200000)⟩, ⟨237, true, (98493/1000000)⟩, ⟨67, true, (25339/250000)⟩, ⟨157, true, (23527/200000)⟩, ⟨17, true, (29181/100000)⟩, ⟨347, true, (124513/1000000)⟩, ⟨256, false, (206077/500000)⟩, ⟨156, true, (18851/62500)⟩, ⟨368, true, (11421/62500)⟩, ⟨367, true, (191151/1000000)⟩, ⟨356, true, (128729/500000)⟩, ⟨346, true, (116869/500000)⟩, ⟨135, false, (172533/250000)⟩, ⟨134, false, (43523/62500)⟩, ⟨15, true, (283849/1000000)⟩, ⟨13, true, (314993/1000000)⟩, ⟨28, true, (312869/1000000)⟩, ⟨12, true, (283849/1000000)⟩, ⟨47, true, (15197/100000)⟩, ⟨58, true, (87297/250000)⟩, ⟨56, true, (139871/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨123, true, (2753/25000)⟩, ⟨458, false, (249/1000)⟩, ⟨148, true, (30879/250000)⟩, ⟨347, false, (194791/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 21, 23, 24, 29, 32, 33, 59, 60, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 35, [58, 57, 12], ⟨34, true, (209869/500000)⟩⟩, ⟨.polynomial 36, [59, 22, 12], ⟨35, true, (490329/1000000)⟩⟩, ⟨.polynomial 37, [60, 5, 12], ⟨37, true, (385507/1000000)⟩⟩, ⟨.polynomial 38, [61, 58, 12], ⟨38, true, (11523/31250)⟩⟩, ⟨.polynomial 40, [5, 53, 47], ⟨245, true, (60727/200000)⟩⟩, ⟨.polynomial 1, [11, 49, 48], ⟨345, true, (310513/1000000)⟩⟩, ⟨.polynomial 41, [49, 48, 10], ⟨145, true, (60727/200000)⟩⟩, ⟨.polynomial 43, [25, 27, 24, 22, 45], ⟨18, true, (272353/1000000)⟩⟩]
def state20 : List Endpoint := [⟨18, true, (272353/1000000)⟩, ⟨145, true, (60727/200000)⟩, ⟨345, true, (310513/1000000)⟩, ⟨245, true, (60727/200000)⟩, ⟨38, true, (11523/31250)⟩, ⟨37, true, (385507/1000000)⟩, ⟨35, true, (490329/1000000)⟩, ⟨34, true, (209869/500000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 2, [8, 56, 67, 59, 45], ⟨246, true, (83383/500000)⟩⟩, ⟨.polynomial 60, [69, 32, 7, 61, 42], ⟨235, true, (5577/50000)⟩⟩, ⟨.polynomial 8, [26, 33, 6, 55, 45], ⟨138, true, (10017/40000)⟩⟩, ⟨.polynomial 61, [10, 54, 30, 5, 43], ⟨347, true, (62481/500000)⟩⟩, ⟨.polynomial 46, [11, 53, 31, 58, 39], ⟨48, true, (34119/250000)⟩⟩, ⟨.polynomial 47, [29, 6, 28, 60, 26], ⟨14, true, (78287/250000)⟩⟩, ⟨.polynomial 62, [73, 22, 35, 62, 21], ⟨16, true, (49809/500000)⟩⟩, ⟨.polynomial 63, [39, 36, 63, 13, 68, 30, 53], ⟨136, true, (31667/250000)⟩⟩]
def state21 : List Endpoint := [⟨136, true, (31667/250000)⟩, ⟨16, true, (49809/500000)⟩, ⟨14, true, (78287/250000)⟩, ⟨48, true, (34119/250000)⟩, ⟨347, true, (62481/500000)⟩, ⟨138, true, (10017/40000)⟩, ⟨235, true, (5577/50000)⟩, ⟨246, true, (83383/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 14, [10, 1, 9, 74, 61, 73, 30], ⟨56, true, (141651/1000000)⟩⟩, ⟨.polynomial 49, [11, 9, 10, 13, 62, 4, 31], ⟨58, true, (1827/5000)⟩⟩, ⟨.polynomial 50, [16, 66, 63, 77, 33, 71, 52], ⟨256, true, (33779/200000)⟩⟩, ⟨.polynomial 51, [42, 78, 1, 72, 15, 0, 54], ⟨268, true, (32761/250000)⟩⟩, ⟨.polynomial 53, [18, 62, 35, 8, 36, 63, 33], ⟨47, true, (159919/1000000)⟩⟩, ⟨.polynomial 64, [19, 62, 44, 0, 17, 64, 51], ⟨347, true, (127641/1000000)⟩⟩, ⟨.polynomial 54, [21, 26, 8, 66, 38, 65, 36], ⟨57, true, (154793/1000000)⟩⟩, ⟨.polynomial 65, [22, 27, 17, 28, 21, 65, 55], ⟨137, true, (268967/1000000)⟩⟩]
def state22 : List Endpoint := [⟨137, true, (268967/1000000)⟩, ⟨57, true, (154793/1000000)⟩, ⟨347, true, (127641/1000000)⟩, ⟨47, true, (159919/1000000)⟩, ⟨268, true, (32761/250000)⟩, ⟨256, true, (33779/200000)⟩, ⟨58, true, (1827/5000)⟩, ⟨56, true, (141651/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 19, [83, 81, 15], ⟨24, true, (176383/500000)⟩⟩, ⟨.polynomial 67, [84, 8, 6], ⟨25, true, (201773/500000)⟩⟩, ⟨.polynomial 66, [85, 11, 74], ⟨12, true, (142809/500000)⟩⟩, ⟨.polynomial 20, [86, 82, 7], ⟨28, true, (79261/250000)⟩⟩, ⟨.polynomial 55, [86, 11, 39], ⟨35, true, (492109/1000000)⟩⟩, ⟨.polynomial 56, [87, 14, 13], ⟨13, true, (159643/500000)⟩⟩, ⟨.polynomial 26, [8, 74, 73], ⟨345, true, (313641/1000000)⟩⟩, ⟨.polynomial 68, [24, 56], ⟨158, true, (229729/1000000)⟩⟩]
def state23 : List Endpoint := [⟨158, true, (229729/1000000)⟩, ⟨345, true, (313641/1000000)⟩, ⟨13, true, (159643/500000)⟩, ⟨35, true, (492109/1000000)⟩, ⟨28, true, (79261/250000)⟩, ⟨12, true, (142809/500000)⟩, ⟨25, true, (201773/500000)⟩, ⟨24, true, (176383/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 59, [27, 57], ⟨258, true, (229729/1000000)⟩⟩, ⟨.polynomial 28, [6], ⟨15, true, (142809/500000)⟩⟩, ⟨.polynomial 29, [27], ⟨134, false, (139273/200000)⟩⟩, ⟨.polynomial 30, [4], ⟨135, false, (686359/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [73, 84, 21, 95, 11, 87], ⟨246, true, (166767/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [74, 85, 22, 96, 36, 91, 84], ⟨346, true, (117113/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [75, 86, 23, 97, 9, 28, 83], ⟨356, true, (260339/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [76, 87, 24, 98, 36, 41, 15], ⟨367, true, (9833/50000)⟩⟩]
def state24 : List Endpoint := [⟨367, true, (9833/50000)⟩, ⟨356, true, (260339/1000000)⟩, ⟨346, true, (117113/500000)⟩, ⟨246, true, (166767/1000000)⟩, ⟨135, false, (686359/1000000)⟩, ⟨134, false, (139273/200000)⟩, ⟨15, true, (142809/500000)⟩, ⟨258, true, (229729/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨367, true, (9833/50000)⟩, ⟨356, true, (260339/1000000)⟩, ⟨346, true, (117113/500000)⟩, ⟨246, true, (166767/1000000)⟩, ⟨135, false, (686359/1000000)⟩, ⟨134, false, (139273/200000)⟩, ⟨15, true, (142809/500000)⟩, ⟨258, true, (229729/1000000)⟩, ⟨158, true, (229729/1000000)⟩, ⟨345, true, (313641/1000000)⟩, ⟨13, true, (159643/500000)⟩, ⟨28, true, (79261/250000)⟩, ⟨12, true, (142809/500000)⟩, ⟨25, true, (201773/500000)⟩, ⟨57, true, (154793/1000000)⟩, ⟨47, true, (159919/1000000)⟩, ⟨58, true, (1827/5000)⟩, ⟨56, true, (141651/1000000)⟩, ⟨16, true, (49809/500000)⟩, ⟨14, true, (78287/250000)⟩, ⟨138, true, (10017/40000)⟩, ⟨235, true, (5577/50000)⟩, ⟨145, true, (60727/200000)⟩, ⟨38, true, (11523/31250)⟩, ⟨34, true, (209869/500000)⟩, ⟨157, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨123, true, (2753/25000)⟩, ⟨458, false, (249/1000)⟩, ⟨148, true, (30879/250000)⟩, ⟨347, false, (194791/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 17, 19, 22, 23, 25, 26, 29, 30, 33, 36, 39, 44, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [41, 52, 18, 62, 23, 55, 20], ⟨368, true, (185947/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [41, 3, 61, 62, 7, 50, 23], ⟨156, true, (302993/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [39, 1, 60, 63, 44, 23, 9], ⟨256, false, (82377/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, false⟩, [39, 50, 17, 18, 27, 12], ⟨347, true, (8079/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [37, 51, 52, 0, 14, 23, 10], ⟨17, true, (147753/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [37, 30, 51, 52, 65, 22, 23], ⟨67, true, (10193/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [38, 31, 52, 53, 63, 27, 34], ⟨237, true, (98761/1000000)⟩⟩, ⟨.polynomial 0, [69, 67, 10], ⟨24, true, (352767/1000000)⟩⟩]
def state25 : List Endpoint := [⟨24, true, (352767/1000000)⟩, ⟨237, true, (98761/1000000)⟩, ⟨67, true, (10193/100000)⟩, ⟨17, true, (147753/500000)⟩, ⟨347, true, (8079/62500)⟩, ⟨256, false, (82377/200000)⟩, ⟨156, true, (302993/1000000)⟩, ⟨368, true, (185947/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 35, [69, 68, 10], ⟨34, true, (210113/500000)⟩⟩, ⟨.polynomial 36, [70, 26, 10], ⟨35, true, (49499/100000)⟩⟩, ⟨.polynomial 37, [71, 4, 10], ⟨37, true, (39159/100000)⟩⟩, ⟨.polynomial 38, [72, 69, 10], ⟨38, true, (371947/1000000)⟩⟩, ⟨.polynomial 1, [8, 60, 59], ⟨345, true, (4926/15625)⟩⟩, ⟨.polynomial 43, [25, 29, 24, 19, 55], ⟨18, true, (28249/100000)⟩⟩, ⟨.polynomial 60, [77, 41, 4, 69, 51], ⟨235, true, (112293/1000000)⟩⟩, ⟨.polynomial 8, [25, 42, 3, 64, 54], ⟨138, true, (1581/6250)⟩⟩]
def state26 : List Endpoint := [⟨138, true, (1581/6250)⟩, ⟨235, true, (112293/1000000)⟩, ⟨18, true, (28249/100000)⟩, ⟨345, true, (4926/15625)⟩, ⟨38, true, (371947/1000000)⟩, ⟨37, true, (39159/100000)⟩, ⟨35, true, (49499/100000)⟩, ⟨34, true, (210113/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 61, [7, 63, 31, 3, 52], ⟨347, true, (64853/500000)⟩⟩, ⟨.polynomial 46, [8, 62, 32, 67, 48], ⟨48, true, (13849/100000)⟩⟩, ⟨.polynomial 47, [28, 40, 24, 69, 22], ⟨14, true, (158931/500000)⟩⟩, ⟨.polynomial 62, [81, 17, 36, 71, 16], ⟨16, true, (25099/250000)⟩⟩, ⟨.polynomial 63, [48, 37, 72, 10, 76, 26, 62], ⟨136, true, (127819/1000000)⟩⟩, ⟨.polynomial 14, [8, 1, 43, 82, 70, 81, 26], ⟨56, true, (35671/250000)⟩⟩, ⟨.polynomial 49, [9, 8, 44, 10, 71, 4, 27], ⟨58, true, (374477/1000000)⟩⟩, ⟨.polynomial 50, [13, 75, 72, 85, 29, 79, 61], ⟨256, true, (169801/1000000)⟩⟩]
def state27 : List Endpoint := [⟨256, true, (169801/1000000)⟩, ⟨58, true, (374477/1000000)⟩, ⟨56, true, (35671/250000)⟩, ⟨136, true, (127819/1000000)⟩, ⟨16, true, (25099/250000)⟩, ⟨14, true, (158931/500000)⟩, ⟨48, true, (13849/100000)⟩, ⟨347, true, (64853/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 51, [51, 86, 1, 80, 12, 0, 63], ⟨268, true, (13301/100000)⟩⟩, ⟨.polynomial 69, [38, 70, 32, 40, 36, 72, 59], ⟨247, true, (29593/250000)⟩⟩, ⟨.polynomial 53, [16, 72, 32, 9, 36, 73, 30], ⟨47, true, (164307/1000000)⟩⟩, ⟨.polynomial 54, [18, 52, 8, 75, 37, 74, 32], ⟨57, true, (156079/1000000)⟩⟩, ⟨.polynomial 65, [19, 53, 15, 23, 18, 74, 64], ⟨137, true, (8543/31250)⟩⟩, ⟨.polynomial 66, [91, 9, 81], ⟨12, true, (71599/250000)⟩⟩, ⟨.polynomial 20, [92, 88, 5], ⟨28, true, (31901/100000)⟩⟩, ⟨.polynomial 55, [92, 9, 32], ⟨35, true, (496023/1000000)⟩⟩]
def state28 : List Endpoint := [⟨35, true, (496023/1000000)⟩, ⟨28, true, (31901/100000)⟩, ⟨12, true, (71599/250000)⟩, ⟨137, true, (8543/31250)⟩, ⟨57, true, (156079/1000000)⟩, ⟨47, true, (164307/1000000)⟩, ⟨247, true, (29593/250000)⟩, ⟨268, true, (13301/100000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨35, true, (496023/1000000)⟩, ⟨28, true, (31901/100000)⟩, ⟨12, true, (71599/250000)⟩, ⟨137, true, (8543/31250)⟩, ⟨57, true, (156079/1000000)⟩, ⟨47, true, (164307/1000000)⟩, ⟨247, true, (29593/250000)⟩, ⟨58, true, (374477/1000000)⟩, ⟨56, true, (35671/250000)⟩, ⟨136, true, (127819/1000000)⟩, ⟨16, true, (25099/250000)⟩, ⟨14, true, (158931/500000)⟩, ⟨347, true, (64853/500000)⟩, ⟨138, true, (1581/6250)⟩, ⟨235, true, (112293/1000000)⟩, ⟨38, true, (371947/1000000)⟩, ⟨37, true, (39159/100000)⟩, ⟨34, true, (210113/500000)⟩, ⟨24, true, (352767/1000000)⟩, ⟨237, true, (98761/1000000)⟩, ⟨134, false, (139273/200000)⟩, ⟨158, true, (229729/1000000)⟩, ⟨145, true, (60727/200000)⟩, ⟨157, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨123, true, (2753/25000)⟩, ⟨458, false, (249/1000)⟩, ⟨148, true, (30879/250000)⟩, ⟨347, false, (194791/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 15, 16, 17, 20, 21, 23, 24, 25, 37, 40, 54, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 56, [58, 10, 9], ⟨13, true, (64243/200000)⟩⟩, ⟨.polynomial 25, [7, 51, 45], ⟨245, true, (76093/250000)⟩⟩, ⟨.polynomial 26, [14, 47, 46], ⟨345, true, (157853/500000)⟩⟩, ⟨.polynomial 59, [1, 30], ⟨258, true, (230287/1000000)⟩⟩, ⟨.polynomial 28, [6], ⟨15, true, (71599/250000)⟩⟩, ⟨.polynomial 30, [2], ⟨135, false, (342147/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [44, 55, 16, 65, 23, 60, 54], ⟨346, true, (234331/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [45, 56, 17, 66, 7, 21, 53], ⟨356, true, (261609/1000000)⟩⟩]
def state29 : List Endpoint := [⟨356, true, (261609/1000000)⟩, ⟨346, true, (234331/1000000)⟩, ⟨135, false, (342147/500000)⟩, ⟨15, true, (71599/250000)⟩, ⟨258, true, (230287/1000000)⟩, ⟨345, true, (157853/500000)⟩, ⟨245, true, (76093/250000)⟩, ⟨13, true, (64243/200000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [46, 57, 18, 67, 24, 27, 11], ⟨367, true, (24883/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [47, 58, 19, 68, 24, 61, 22], ⟨368, true, (9359/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [47, 3, 67, 68, 5, 56, 32], ⟨156, true, (303599/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [45, 1, 66, 69, 50, 25, 7], ⟨256, false, (205837/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, false⟩, [45, 56, 16, 17, 30, 10], ⟨247, true, (4801/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, false⟩, [46, 57, 17, 18, 30, 10], ⟨347, true, (16477/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [45, 58, 59, 0, 13, 25, 9], ⟨17, true, (148553/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [45, 38, 58, 59, 72, 23, 25], ⟨67, true, (51111/500000)⟩⟩]
def state30 : List Endpoint := [⟨67, true, (51111/500000)⟩, ⟨17, true, (148553/500000)⟩, ⟨347, true, (16477/125000)⟩, ⟨247, true, (4801/40000)⟩, ⟨256, false, (205837/500000)⟩, ⟨156, true, (303599/1000000)⟩, ⟨368, true, (9359/50000)⟩, ⟨367, true, (24883/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [46, 39, 59, 60, 70, 30, 42], ⟨237, true, (98883/1000000)⟩⟩, ⟨.polynomial 35, [75, 74, 10], ⟨34, true, (420331/1000000)⟩⟩, ⟨.polynomial 36, [76, 26, 10], ⟨35, true, (497293/1000000)⟩⟩, ⟨.polynomial 37, [77, 3, 10], ⟨37, true, (197143/500000)⟩⟩, ⟨.polynomial 38, [78, 75, 10], ⟨38, true, (18659/50000)⟩⟩, ⟨.polynomial 40, [8, 71, 65], ⟨245, true, (12241/40000)⟩⟩, ⟨.polynomial 1, [8, 67, 66], ⟨345, true, (39727/125000)⟩⟩, ⟨.polynomial 43, [25, 30, 24, 18, 62], ⟨18, true, (287843/1000000)⟩⟩]
def state31 : List Endpoint := [⟨18, true, (287843/1000000)⟩, ⟨345, true, (39727/125000)⟩, ⟨245, true, (12241/40000)⟩, ⟨38, true, (18659/50000)⟩, ⟨37, true, (197143/500000)⟩, ⟨35, true, (497293/1000000)⟩, ⟨34, true, (420331/1000000)⟩, ⟨237, true, (98883/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 60, [84, 49, 5, 76, 58], ⟨235, true, (22533/200000)⟩⟩, ⟨.polynomial 8, [24, 50, 4, 71, 61], ⟨138, true, (253997/1000000)⟩⟩, ⟨.polynomial 70, [44, 70, 31, 4, 59], ⟨247, true, (120419/1000000)⟩⟩, ⟨.polynomial 61, [9, 71, 32, 4, 60], ⟨347, true, (132333/1000000)⟩⟩, ⟨.polynomial 46, [10, 70, 33, 75, 57], ⟨48, true, (139563/1000000)⟩⟩, ⟨.polynomial 47, [28, 51, 24, 77, 23], ⟨14, true, (2001/6250)⟩⟩, ⟨.polynomial 62, [89, 19, 38, 79, 18], ⟨16, true, (50409/500000)⟩⟩, ⟨.polynomial 63, [57, 39, 80, 12, 84, 26, 70], ⟨136, true, (128399/1000000)⟩⟩]
def state32 : List Endpoint := [⟨136, true, (128399/1000000)⟩, ⟨16, true, (50409/500000)⟩, ⟨14, true, (2001/6250)⟩, ⟨48, true, (139563/1000000)⟩, ⟨347, true, (132333/1000000)⟩, ⟨247, true, (120419/1000000)⟩, ⟨138, true, (253997/1000000)⟩, ⟨235, true, (22533/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 14, [9, 1, 54, 90, 78, 89, 52], ⟨56, true, (35811/250000)⟩⟩, ⟨.polynomial 49, [10, 9, 55, 12, 79, 4, 53], ⟨58, true, (189573/500000)⟩⟩, ⟨.polynomial 50, [15, 83, 80, 93, 29, 87, 69], ⟨256, true, (34047/200000)⟩⟩, ⟨.polynomial 51, [60, 94, 1, 88, 14, 0, 71], ⟨268, true, (13393/100000)⟩⟩, ⟨.polynomial 53, [17, 79, 31, 8, 35, 80, 30], ⟨47, true, (1333/8000)⟩⟩, ⟨.polynomial 54, [19, 60, 7, 82, 36, 81, 57], ⟨57, true, (156661/1000000)⟩⟩, ⟨.polynomial 65, [20, 61, 15, 23, 19, 81, 71], ⟨137, true, (137767/500000)⟩⟩, ⟨.polynomial 66, [98, 8, 88], ⟨12, true, (143409/500000)⟩⟩]
def state33 : List Endpoint := [⟨12, true, (143409/500000)⟩, ⟨137, true, (137767/500000)⟩, ⟨57, true, (156661/1000000)⟩, ⟨47, true, (1333/8000)⟩, ⟨268, true, (13393/100000)⟩, ⟨256, true, (34047/200000)⟩, ⟨58, true, (189573/500000)⟩, ⟨56, true, (35811/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨12, true, (143409/500000)⟩, ⟨137, true, (137767/500000)⟩, ⟨57, true, (156661/1000000)⟩, ⟨47, true, (1333/8000)⟩, ⟨268, true, (13393/100000)⟩, ⟨58, true, (189573/500000)⟩, ⟨56, true, (35811/250000)⟩, ⟨136, true, (128399/1000000)⟩, ⟨16, true, (50409/500000)⟩, ⟨14, true, (2001/6250)⟩, ⟨347, true, (132333/1000000)⟩, ⟨247, true, (120419/1000000)⟩, ⟨138, true, (253997/1000000)⟩, ⟨235, true, (22533/200000)⟩, ⟨38, true, (18659/50000)⟩, ⟨37, true, (197143/500000)⟩, ⟨34, true, (420331/1000000)⟩, ⟨237, true, (98883/1000000)⟩, ⟨356, true, (261609/1000000)⟩, ⟨24, true, (352767/1000000)⟩, ⟨134, false, (139273/200000)⟩, ⟨158, true, (229729/1000000)⟩, ⟨145, true, (60727/200000)⟩, ⟨157, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨123, true, (2753/25000)⟩, ⟨458, false, (249/1000)⟩, ⟨148, true, (30879/250000)⟩, ⟨347, false, (194791/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 19, 20, 22, 23, 32, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 20, [59, 55, 4], ⟨28, true, (31993/100000)⟩⟩, ⟨.polynomial 55, [59, 7, 19], ⟨35, true, (497853/1000000)⟩⟩, ⟨.polynomial 56, [60, 10, 9], ⟨13, true, (322217/1000000)⟩⟩, ⟨.polynomial 25, [14, 53, 47], ⟨245, true, (306419/1000000)⟩⟩, ⟨.polynomial 26, [14, 49, 48], ⟨345, true, (318333/1000000)⟩⟩, ⟨.polynomial 59, [1, 32], ⟨258, true, (57959/250000)⟩⟩, ⟨.polynomial 28, [6], ⟨15, true, (143409/500000)⟩⟩, ⟨.polynomial 30, [2], ⟨135, false, (681667/1000000)⟩⟩]
def state34 : List Endpoint := [⟨135, false, (681667/1000000)⟩, ⟨15, true, (143409/500000)⟩, ⟨258, true, (57959/250000)⟩, ⟨345, true, (318333/1000000)⟩, ⟨245, true, (306419/1000000)⟩, ⟨13, true, (322217/1000000)⟩, ⟨35, true, (497853/1000000)⟩, ⟨28, true, (31993/100000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [46, 57, 16, 67, 24, 62, 56], ⟨346, true, (234353/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [47, 58, 17, 68, 7, 22, 55], ⟨356, true, (131107/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [48, 59, 18, 69, 25, 27, 11], ⟨367, true, (12511/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [49, 60, 19, 70, 25, 63, 23], ⟨368, true, (187667/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [49, 3, 69, 70, 5, 58, 34], ⟨156, true, (303927/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [47, 1, 68, 71, 52, 26, 7], ⟨256, false, (411363/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, false⟩, [47, 58, 16, 17, 33, 10], ⟨247, true, (60771/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, false⟩, [48, 59, 17, 18, 31, 10], ⟨347, true, (66763/500000)⟩⟩]
def state35 : List Endpoint := [⟨347, true, (66763/500000)⟩, ⟨247, true, (60771/500000)⟩, ⟨256, false, (411363/1000000)⟩, ⟨156, true, (303927/1000000)⟩, ⟨368, true, (187667/1000000)⟩, ⟨367, true, (12511/62500)⟩, ⟨356, true, (131107/500000)⟩, ⟨346, true, (234353/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [47, 60, 61, 0, 13, 25, 9], ⟨17, true, (74481/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [47, 40, 60, 61, 74, 23, 25], ⟨67, true, (102381/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [48, 41, 61, 62, 72, 31, 44], ⟨237, true, (98943/1000000)⟩⟩, ⟨.polynomial 35, [77, 76, 10], ⟨34, true, (420353/1000000)⟩⟩, ⟨.polynomial 36, [78, 26, 10], ⟨35, true, (249229/500000)⟩⟩, ⟨.polynomial 37, [79, 3, 10], ⟨37, true, (395557/1000000)⟩⟩, ⟨.polynomial 38, [80, 77, 10], ⟨38, true, (373667/1000000)⟩⟩, ⟨.polynomial 40, [8, 73, 67], ⟨245, true, (153771/500000)⟩⟩]
def state36 : List Endpoint := [⟨245, true, (153771/500000)⟩, ⟨38, true, (373667/1000000)⟩, ⟨37, true, (395557/1000000)⟩, ⟨35, true, (249229/500000)⟩, ⟨34, true, (420353/1000000)⟩, ⟨237, true, (98943/1000000)⟩, ⟨67, true, (102381/1000000)⟩, ⟨17, true, (74481/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 1, [8, 69, 68], ⟨345, true, (159763/500000)⟩⟩, ⟨.polynomial 43, [25, 30, 24, 18, 64], ⟨18, true, (29059/100000)⟩⟩, ⟨.polynomial 60, [86, 51, 5, 78, 60], ⟨235, true, (112853/1000000)⟩⟩, ⟨.polynomial 8, [24, 52, 4, 73, 63], ⟨138, true, (127231/500000)⟩⟩, ⟨.polynomial 70, [47, 72, 31, 4, 61], ⟨247, true, (121813/1000000)⟩⟩, ⟨.polynomial 61, [9, 73, 32, 4, 62], ⟨347, true, (133817/1000000)⟩⟩, ⟨.polynomial 46, [10, 72, 33, 77, 59], ⟨48, true, (140121/1000000)⟩⟩, ⟨.polynomial 47, [28, 53, 24, 79, 23], ⟨14, true, (322103/1000000)⟩⟩]
def state37 : List Endpoint := [⟨14, true, (322103/1000000)⟩, ⟨48, true, (140121/1000000)⟩, ⟨347, true, (133817/1000000)⟩, ⟨247, true, (121813/1000000)⟩, ⟨138, true, (127231/500000)⟩, ⟨235, true, (112853/1000000)⟩, ⟨18, true, (29059/100000)⟩, ⟨345, true, (159763/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 62, [91, 19, 38, 81, 18], ⟨16, true, (20219/200000)⟩⟩, ⟨.polynomial 63, [59, 39, 82, 12, 86, 26, 72], ⟨136, true, (64351/500000)⟩⟩, ⟨.polynomial 14, [9, 1, 56, 92, 80, 91, 54], ⟨56, true, (143619/1000000)⟩⟩, ⟨.polynomial 49, [10, 9, 57, 12, 81, 4, 55], ⟨58, true, (190833/500000)⟩⟩, ⟨.polynomial 50, [15, 85, 82, 95, 29, 89, 71], ⟨256, true, (170459/1000000)⟩⟩, ⟨.polynomial 51, [62, 96, 1, 90, 14, 0, 73], ⟨268, true, (134387/1000000)⟩⟩, ⟨.polynomial 53, [17, 81, 31, 8, 35, 82, 30], ⟨47, true, (168269/1000000)⟩⟩, ⟨.polynomial 54, [19, 62, 7, 84, 36, 83, 59], ⟨57, true, (78529/500000)⟩⟩]
def state38 : List Endpoint := [⟨57, true, (78529/500000)⟩, ⟨47, true, (168269/1000000)⟩, ⟨268, true, (134387/1000000)⟩, ⟨256, true, (170459/1000000)⟩, ⟨58, true, (190833/500000)⟩, ⟨56, true, (143619/1000000)⟩, ⟨136, true, (64351/500000)⟩, ⟨16, true, (20219/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨57, true, (78529/500000)⟩, ⟨47, true, (168269/1000000)⟩, ⟨268, true, (134387/1000000)⟩, ⟨58, true, (190833/500000)⟩, ⟨56, true, (143619/1000000)⟩, ⟨136, true, (64351/500000)⟩, ⟨16, true, (20219/200000)⟩, ⟨14, true, (322103/1000000)⟩, ⟨347, true, (133817/1000000)⟩, ⟨247, true, (121813/1000000)⟩, ⟨138, true, (127231/500000)⟩, ⟨235, true, (112853/1000000)⟩, ⟨345, true, (159763/500000)⟩, ⟨38, true, (373667/1000000)⟩, ⟨37, true, (395557/1000000)⟩, ⟨35, true, (249229/500000)⟩, ⟨34, true, (420353/1000000)⟩, ⟨237, true, (98943/1000000)⟩, ⟨17, true, (74481/250000)⟩, ⟨356, true, (131107/500000)⟩, ⟨24, true, (352767/1000000)⟩, ⟨134, false, (139273/200000)⟩, ⟨158, true, (229729/1000000)⟩, ⟨145, true, (60727/200000)⟩, ⟨157, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨123, true, (2753/25000)⟩, ⟨458, false, (249/1000)⟩, ⟨148, true, (30879/250000)⟩, ⟨347, false, (194791/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 23, 30, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 65, [16, 24, 12, 18, 15, 44, 34], ⟨137, true, (27681/100000)⟩⟩, ⟨.polynomial 66, [61, 7, 51], ⟨12, true, (57419/200000)⟩⟩, ⟨.polynomial 20, [62, 58, 4], ⟨28, true, (320387/1000000)⟩⟩, ⟨.polynomial 55, [62, 7, 22], ⟨35, true, (498833/1000000)⟩⟩, ⟨.polynomial 56, [63, 10, 9], ⟨13, true, (322797/1000000)⟩⟩, ⟨.polynomial 25, [14, 56, 50], ⟨245, true, (307813/1000000)⟩⟩, ⟨.polynomial 26, [14, 52, 51], ⟨345, true, (319817/1000000)⟩⟩, ⟨.polynomial 59, [1, 35], ⟨258, true, (23289/100000)⟩⟩]
def state39 : List Endpoint := [⟨258, true, (23289/100000)⟩, ⟨345, true, (319817/1000000)⟩, ⟨245, true, (307813/1000000)⟩, ⟨13, true, (322797/1000000)⟩, ⟨35, true, (498833/1000000)⟩, ⟨28, true, (320387/1000000)⟩, ⟨12, true, (57419/200000)⟩, ⟨137, true, (27681/100000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 28, [6], ⟨15, true, (57419/200000)⟩⟩, ⟨.polynomial 30, [2], ⟨135, false, (680183/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [49, 60, 16, 70, 26, 65, 59], ⟨346, true, (117179/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [50, 61, 17, 71, 7, 22, 58], ⟨356, true, (262531/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [51, 62, 18, 72, 26, 29, 11], ⟨367, true, (50189/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [52, 63, 19, 73, 26, 66, 23], ⟨368, true, (187871/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [52, 3, 72, 73, 5, 61, 37], ⟨156, true, (304143/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [50, 1, 71, 74, 55, 26, 7], ⟨256, false, (205581/500000)⟩⟩]
def state40 : List Endpoint := [⟨256, false, (205581/500000)⟩, ⟨156, true, (304143/1000000)⟩, ⟨368, true, (187871/1000000)⟩, ⟨367, true, (50189/250000)⟩, ⟨356, true, (262531/1000000)⟩, ⟨346, true, (117179/500000)⟩, ⟨135, false, (680183/1000000)⟩, ⟨15, true, (57419/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,4, false⟩, [50, 61, 16, 17, 36, 10], ⟨247, true, (30653/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, false⟩, [51, 62, 17, 18, 33, 10], ⟨347, true, (134649/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [50, 63, 64, 0, 13, 25, 9], ⟨17, true, (7463/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [50, 43, 63, 64, 77, 23, 25], ⟨67, true, (51243/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [51, 44, 64, 65, 75, 31, 47], ⟨237, true, (98973/1000000)⟩⟩, ⟨.polynomial 35, [80, 79, 10], ⟨34, true, (210179/500000)⟩⟩, ⟨.polynomial 36, [81, 26, 10], ⟨35, true, (9983/20000)⟩⟩, ⟨.polynomial 37, [82, 3, 10], ⟨37, true, (198121/500000)⟩⟩]
def state41 : List Endpoint := [⟨37, true, (198121/500000)⟩, ⟨35, true, (9983/20000)⟩, ⟨34, true, (210179/500000)⟩, ⟨237, true, (98973/1000000)⟩, ⟨67, true, (51243/500000)⟩, ⟨17, true, (7463/25000)⟩, ⟨347, true, (134649/1000000)⟩, ⟨247, true, (30653/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 38, [83, 80, 10], ⟨38, true, (373871/1000000)⟩⟩, ⟨.polynomial 40, [8, 76, 70], ⟨245, true, (77153/250000)⟩⟩, ⟨.polynomial 1, [8, 72, 71], ⟨345, true, (320649/1000000)⟩⟩, ⟨.polynomial 43, [25, 30, 24, 18, 67], ⟨18, true, (29211/100000)⟩⟩, ⟨.polynomial 60, [89, 54, 5, 81, 63], ⟨235, true, (22593/200000)⟩⟩, ⟨.polynomial 8, [24, 55, 4, 76, 66], ⟨138, true, (254693/1000000)⟩⟩, ⟨.polynomial 70, [50, 75, 31, 4, 64], ⟨247, true, (122807/1000000)⟩⟩, ⟨.polynomial 61, [9, 76, 32, 4, 65], ⟨347, true, (134853/1000000)⟩⟩]
def state42 : List Endpoint := [⟨347, true, (134853/1000000)⟩, ⟨247, true, (122807/1000000)⟩, ⟨138, true, (254693/1000000)⟩, ⟨235, true, (22593/200000)⟩, ⟨18, true, (29211/100000)⟩, ⟨345, true, (320649/1000000)⟩, ⟨245, true, (77153/250000)⟩, ⟨38, true, (373871/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨347, true, (134853/1000000)⟩, ⟨247, true, (122807/1000000)⟩, ⟨138, true, (254693/1000000)⟩, ⟨235, true, (22593/200000)⟩, ⟨18, true, (29211/100000)⟩, ⟨345, true, (320649/1000000)⟩, ⟨38, true, (373871/1000000)⟩, ⟨37, true, (198121/500000)⟩, ⟨35, true, (9983/20000)⟩, ⟨34, true, (210179/500000)⟩, ⟨237, true, (98973/1000000)⟩, ⟨17, true, (7463/25000)⟩, ⟨256, false, (205581/500000)⟩, ⟨156, true, (304143/1000000)⟩, ⟨356, true, (262531/1000000)⟩, ⟨135, false, (680183/1000000)⟩, ⟨15, true, (57419/200000)⟩, ⟨13, true, (322797/1000000)⟩, ⟨47, true, (168269/1000000)⟩, ⟨56, true, (143619/1000000)⟩, ⟨24, true, (352767/1000000)⟩, ⟨134, false, (139273/200000)⟩, ⟨158, true, (229729/1000000)⟩, ⟨145, true, (60727/200000)⟩, ⟨157, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨123, true, (2753/25000)⟩, ⟨458, false, (249/1000)⟩, ⟨148, true, (30879/250000)⟩, ⟨347, false, (194791/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 16, 17, 20, 22, 23, 27, 33, 36, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 46, [9, 43, 18, 48, 30], ⟨48, true, (28103/200000)⟩⟩, ⟨.polynomial 47, [18, 24, 17, 50, 16], ⟨14, true, (323237/1000000)⟩⟩, ⟨.polynomial 62, [62, 15, 21, 52, 14], ⟨16, true, (50639/500000)⟩⟩, ⟨.polynomial 63, [30, 22, 53, 11, 57, 19, 43], ⟨136, true, (32223/250000)⟩⟩, ⟨.polynomial 14, [9, 1, 27, 63, 51, 62, 25], ⟨56, true, (71933/500000)⟩⟩, ⟨.polynomial 49, [10, 9, 28, 11, 52, 4, 26], ⟨58, true, (95791/250000)⟩⟩, ⟨.polynomial 50, [14, 56, 53, 66, 22, 60, 42], ⟨256, true, (42649/250000)⟩⟩, ⟨.polynomial 51, [33, 67, 1, 61, 13, 0, 44], ⟨268, true, (33661/250000)⟩⟩]
def state43 : List Endpoint := [⟨268, true, (33661/250000)⟩, ⟨256, true, (42649/250000)⟩, ⟨58, true, (95791/250000)⟩, ⟨56, true, (71933/500000)⟩, ⟨136, true, (32223/250000)⟩, ⟨16, true, (50639/500000)⟩, ⟨14, true, (323237/1000000)⟩, ⟨48, true, (28103/200000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 53, [16, 52, 24, 8, 25, 53, 23], ⟨47, true, (84651/500000)⟩⟩, ⟨.polynomial 54, [18, 33, 7, 55, 26, 54, 30], ⟨57, true, (19661/125000)⟩⟩, ⟨.polynomial 65, [19, 34, 15, 21, 18, 54, 44], ⟨137, true, (138833/500000)⟩⟩, ⟨.polynomial 66, [71, 8, 61], ⟨12, true, (143639/500000)⟩⟩, ⟨.polynomial 20, [72, 68, 4], ⟨28, true, (80161/250000)⟩⟩, ⟨.polynomial 55, [72, 8, 27], ⟨35, true, (499397/1000000)⟩⟩, ⟨.polynomial 56, [73, 11, 10], ⟨13, true, (32317/100000)⟩⟩, ⟨.polynomial 25, [16, 66, 60], ⟨245, true, (308807/1000000)⟩⟩]
def state44 : List Endpoint := [⟨245, true, (308807/1000000)⟩, ⟨13, true, (32317/100000)⟩, ⟨35, true, (499397/1000000)⟩, ⟨28, true, (80161/250000)⟩, ⟨12, true, (143639/500000)⟩, ⟨137, true, (138833/500000)⟩, ⟨57, true, (19661/125000)⟩, ⟨47, true, (84651/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 26, [16, 62, 61], ⟨345, true, (320853/1000000)⟩⟩, ⟨.polynomial 59, [1, 45], ⟨258, true, (116821/500000)⟩⟩, ⟨.polynomial 28, [6], ⟨15, true, (143639/500000)⟩⟩, ⟨.polynomial 30, [2], ⟨135, false, (679147/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,4, false⟩, [59, 70, 17, 80, 61, 18], ⟨46, false, (324521/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,5, false⟩, [60, 71, 18, 81, 61, 2], ⟨56, false, (332237/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [61, 72, 19, 82, 31, 77, 71], ⟨346, true, (234359/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [62, 73, 20, 83, 9, 26, 70], ⟨356, true, (65679/250000)⟩⟩]
def state45 : List Endpoint := [⟨356, true, (65679/250000)⟩, ⟨346, true, (234359/1000000)⟩, ⟨56, false, (332237/1000000)⟩, ⟨46, false, (324521/1000000)⟩, ⟨135, false, (679147/1000000)⟩, ⟨15, true, (143639/500000)⟩, ⟨258, true, (116821/500000)⟩, ⟨345, true, (320853/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [63, 74, 21, 84, 31, 34, 13], ⟨367, true, (12569/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [64, 75, 22, 85, 31, 78, 27], ⟨368, true, (37593/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [64, 3, 84, 85, 7, 73, 49], ⟨156, true, (60857/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [62, 1, 83, 86, 67, 30, 9], ⟨256, false, (411023/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, false⟩, [62, 73, 18, 19, 48, 12], ⟨247, true, (123317/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, false⟩, [63, 74, 19, 20, 38, 12], ⟨347, true, (135383/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [62, 75, 76, 0, 15, 28, 11], ⟨17, true, (298887/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,6, true⟩, [63, 76, 77, 1, 90, 10, 9], ⟨67, false, (262283/1000000)⟩⟩]
def state46 : List Endpoint := [⟨67, false, (262283/1000000)⟩, ⟨17, true, (298887/1000000)⟩, ⟨347, true, (135383/1000000)⟩, ⟨247, true, (123317/1000000)⟩, ⟨256, false, (411023/1000000)⟩, ⟨156, true, (60857/200000)⟩, ⟨368, true, (37593/200000)⟩, ⟨367, true, (12569/62500)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨67, false, (262283/1000000)⟩, ⟨17, true, (298887/1000000)⟩, ⟨347, true, (135383/1000000)⟩, ⟨247, true, (123317/1000000)⟩, ⟨256, false, (411023/1000000)⟩, ⟨156, true, (60857/200000)⟩, ⟨368, true, (37593/200000)⟩, ⟨367, true, (12569/62500)⟩, ⟨356, true, (65679/250000)⟩, ⟨346, true, (234359/1000000)⟩, ⟨135, false, (679147/1000000)⟩, ⟨15, true, (143639/500000)⟩, ⟨13, true, (32317/100000)⟩, ⟨28, true, (80161/250000)⟩, ⟨12, true, (143639/500000)⟩, ⟨47, true, (84651/500000)⟩, ⟨58, true, (95791/250000)⟩, ⟨56, true, (71933/500000)⟩, ⟨16, true, (50639/500000)⟩, ⟨235, true, (22593/200000)⟩, ⟨24, true, (352767/1000000)⟩, ⟨134, false, (139273/200000)⟩, ⟨158, true, (229729/1000000)⟩, ⟨145, true, (60727/200000)⟩, ⟨157, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨123, true, (2753/25000)⟩, ⟨458, false, (249/1000)⟩, ⟨148, true, (30879/250000)⟩, ⟨347, false, (194791/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 17, 19, 20, 23, 26, 27, 29, 35, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [31, 24, 43, 44, 57, 17, 18], ⟨67, true, (25639/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [32, 25, 44, 45, 55, 20, 28], ⟨237, true, (6187/62500)⟩⟩, ⟨.polynomial 35, [60, 59, 11], ⟨34, true, (420359/1000000)⟩⟩, ⟨.polynomial 36, [61, 20, 11], ⟨35, true, (249791/500000)⟩⟩, ⟨.polynomial 37, [62, 3, 11], ⟨37, true, (19833/50000)⟩⟩, ⟨.polynomial 38, [63, 60, 11], ⟨38, true, (74793/200000)⟩⟩, ⟨.polynomial 40, [9, 56, 50], ⟨245, true, (309317/1000000)⟩⟩, ⟨.polynomial 1, [9, 52, 51], ⟨345, true, (321383/1000000)⟩⟩]
def state47 : List Endpoint := [⟨345, true, (321383/1000000)⟩, ⟨245, true, (309317/1000000)⟩, ⟨38, true, (74793/200000)⟩, ⟨37, true, (19833/50000)⟩, ⟨35, true, (249791/500000)⟩, ⟨34, true, (420359/1000000)⟩, ⟨237, true, (6187/62500)⟩, ⟨67, true, (25639/250000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 43, [22, 24, 21, 19, 48], ⟨18, true, (146513/500000)⟩⟩, ⟨.polynomial 60, [69, 35, 5, 61, 44], ⟨235, true, (22607/200000)⟩⟩, ⟨.polynomial 8, [22, 36, 4, 56, 47], ⟨138, true, (254823/1000000)⟩⟩, ⟨.polynomial 70, [31, 55, 26, 4, 45], ⟨247, true, (61721/500000)⟩⟩, ⟨.polynomial 61, [9, 56, 27, 4, 46], ⟨347, true, (135513/1000000)⟩⟩, ⟨.polynomial 46, [10, 55, 28, 60, 43], ⟨48, true, (70381/500000)⟩⟩, ⟨.polynomial 47, [26, 37, 25, 62, 24], ⟨14, true, (324011/1000000)⟩⟩, ⟨.polynomial 62, [74, 20, 32, 64, 19], ⟨16, true, (507/5000)⟩⟩]
def state48 : List Endpoint := [⟨16, true, (507/5000)⟩, ⟨14, true, (324011/1000000)⟩, ⟨48, true, (70381/500000)⟩, ⟨347, true, (135513/1000000)⟩, ⟨247, true, (61721/500000)⟩, ⟨138, true, (254823/1000000)⟩, ⟨235, true, (22607/200000)⟩, ⟨18, true, (146513/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 63, [43, 33, 65, 12, 69, 27, 56], ⟨136, true, (25803/200000)⟩⟩, ⟨.polynomial 14, [9, 1, 40, 75, 63, 74, 38], ⟨56, true, (144029/1000000)⟩⟩, ⟨.polynomial 49, [10, 9, 41, 12, 64, 4, 39], ⟨58, true, (192043/500000)⟩⟩, ⟨.polynomial 50, [15, 68, 65, 78, 30, 72, 55], ⟨256, true, (85341/500000)⟩⟩, ⟨.polynomial 51, [46, 79, 1, 73, 14, 0, 57], ⟨268, true, (134797/1000000)⟩⟩, ⟨.polynomial 53, [17, 64, 32, 8, 33, 65, 31], ⟨47, true, (84993/500000)⟩⟩, ⟨.polynomial 54, [19, 46, 7, 67, 34, 66, 43], ⟨57, true, (157441/1000000)⟩⟩, ⟨.polynomial 65, [20, 47, 15, 24, 19, 66, 57], ⟨137, true, (278213/1000000)⟩⟩]
def state49 : List Endpoint := [⟨137, true, (278213/1000000)⟩, ⟨57, true, (157441/1000000)⟩, ⟨47, true, (84993/500000)⟩, ⟨268, true, (134797/1000000)⟩, ⟨256, true, (85341/500000)⟩, ⟨58, true, (192043/500000)⟩, ⟨56, true, (144029/1000000)⟩, ⟨136, true, (25803/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 66, [83, 8, 73], ⟨12, true, (1437/5000)⟩⟩, ⟨.polynomial 20, [84, 80, 4], ⟨28, true, (320797/1000000)⟩⟩, ⟨.polynomial 55, [84, 8, 34], ⟨35, true, (99949/200000)⟩⟩, ⟨.polynomial 56, [85, 11, 10], ⟨13, true, (64683/200000)⟩⟩, ⟨.polynomial 25, [16, 78, 72], ⟨245, true, (154721/500000)⟩⟩, ⟨.polynomial 26, [16, 74, 73], ⟨345, true, (321513/1000000)⟩⟩, ⟨.polynomial 71, [8, 30], ⟨467, true, (126403/1000000)⟩⟩, ⟨.polynomial 59, [2, 59], ⟨258, true, (234123/1000000)⟩⟩]
def state50 : List Endpoint := [⟨258, true, (234123/1000000)⟩, ⟨467, true, (126403/1000000)⟩, ⟨345, true, (321513/1000000)⟩, ⟨245, true, (154721/500000)⟩, ⟨13, true, (64683/200000)⟩, ⟨35, true, (99949/200000)⟩, ⟨28, true, (320797/1000000)⟩, ⟨12, true, (1437/5000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 28, [7], ⟨15, true, (1437/5000)⟩⟩, ⟨.polynomial 30, [3], ⟨135, false, (678487/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [73, 83, 18, 93, 7, 24, 80], ⟨356, true, (262831/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [74, 84, 19, 94, 30, 33, 11], ⟨367, true, (100661/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [75, 85, 20, 95, 30, 88, 25], ⟨368, true, (188013/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [76, 86, 21, 96, 14, 87, 61], ⟨567, true, (112113/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [76, 47, 95, 96, 5, 84, 61], ⟨156, true, (15219/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [74, 2, 94, 97, 79, 29, 7], ⟨256, false, (205467/500000)⟩⟩]
def state51 : List Endpoint := [⟨256, false, (205467/500000)⟩, ⟨156, true, (15219/50000)⟩, ⟨567, true, (112113/1000000)⟩, ⟨368, true, (188013/1000000)⟩, ⟨367, true, (100661/500000)⟩, ⟨356, true, (262831/1000000)⟩, ⟨135, false, (678487/1000000)⟩, ⟨15, true, (1437/5000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨256, false, (205467/500000)⟩, ⟨156, true, (15219/50000)⟩, ⟨567, true, (112113/1000000)⟩, ⟨368, true, (188013/1000000)⟩, ⟨367, true, (100661/500000)⟩, ⟨356, true, (262831/1000000)⟩, ⟨135, false, (678487/1000000)⟩, ⟨15, true, (1437/5000)⟩, ⟨258, true, (234123/1000000)⟩, ⟨467, true, (126403/1000000)⟩, ⟨345, true, (321513/1000000)⟩, ⟨245, true, (154721/500000)⟩, ⟨13, true, (64683/200000)⟩, ⟨28, true, (320797/1000000)⟩, ⟨12, true, (1437/5000)⟩, ⟨137, true, (278213/1000000)⟩, ⟨57, true, (157441/1000000)⟩, ⟨47, true, (84993/500000)⟩, ⟨58, true, (192043/500000)⟩, ⟨56, true, (144029/1000000)⟩, ⟨16, true, (507/5000)⟩, ⟨14, true, (324011/1000000)⟩, ⟨34, true, (420359/1000000)⟩, ⟨346, true, (234359/1000000)⟩, ⟨24, true, (352767/1000000)⟩, ⟨134, false, (139273/200000)⟩, ⟨158, true, (229729/1000000)⟩, ⟨145, true, (60727/200000)⟩, ⟨157, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨123, true, (2753/25000)⟩, ⟨458, false, (249/1000)⟩, ⟨148, true, (30879/250000)⟩, ⟨347, false, (194791/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 21, 22, 24, 25, 37, 49, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,4, false⟩, [38, 47, 16, 17, 24, 11], ⟨247, true, (123779/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, false⟩, [39, 48, 17, 18, 23, 11], ⟨347, true, (135863/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [38, 49, 50, 0, 14, 23, 9], ⟨17, true, (149567/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [38, 31, 49, 50, 62, 22, 23], ⟨67, true, (51301/500000)⟩⟩, ⟨.polynomial 36, [64, 23, 9], ⟨35, true, (24993/50000)⟩⟩, ⟨.polynomial 37, [65, 1, 9], ⟨37, true, (99231/250000)⟩⟩, ⟨.polynomial 38, [66, 63, 9], ⟨38, true, (374013/1000000)⟩⟩, ⟨.polynomial 40, [6, 60, 54], ⟨245, true, (309779/1000000)⟩⟩]
def state52 : List Endpoint := [⟨245, true, (309779/1000000)⟩, ⟨38, true, (374013/1000000)⟩, ⟨37, true, (99231/250000)⟩, ⟨35, true, (24993/50000)⟩, ⟨67, true, (51301/500000)⟩, ⟨17, true, (149567/500000)⟩, ⟨347, true, (135863/1000000)⟩, ⟨247, true, (123779/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 1, [6, 56, 55], ⟨345, true, (321863/1000000)⟩⟩, ⟨.polynomial 72, [56, 18, 11], ⟨456, true, (82879/250000)⟩⟩, ⟨.polynomial 43, [24, 28, 23, 17, 53], ⟨18, true, (293599/1000000)⟩⟩, ⟨.polynomial 8, [23, 41, 4, 60, 51], ⟨138, true, (127451/500000)⟩⟩, ⟨.polynomial 70, [36, 59, 29, 4, 50], ⟨247, true, (61931/500000)⟩⟩, ⟨.polynomial 61, [35, 60, 30, 4, 51], ⟨347, true, (2719/20000)⟩⟩, ⟨.polynomial 46, [36, 59, 31, 64, 48], ⟨48, true, (5637/40000)⟩⟩, ⟨.polynomial 47, [27, 42, 22, 66, 21], ⟨14, true, (324513/1000000)⟩⟩]
def state53 : List Endpoint := [⟨14, true, (324513/1000000)⟩, ⟨48, true, (5637/40000)⟩, ⟨347, true, (2719/20000)⟩, ⟨247, true, (61931/500000)⟩, ⟨138, true, (127451/500000)⟩, ⟨18, true, (293599/1000000)⟩, ⟨456, true, (82879/250000)⟩, ⟨345, true, (321863/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 73, [28, 45, 74, 67, 53], ⟨139, true, (1729/12500)⟩⟩, ⟨.polynomial 74, [5, 46, 0, 50, 42], ⟨189, true, (97743/1000000)⟩⟩, ⟨.polynomial 62, [79, 19, 37, 70, 18], ⟨16, true, (101481/1000000)⟩⟩, ⟨.polynomial 63, [50, 38, 71, 14, 75, 26, 62], ⟨136, true, (25819/200000)⟩⟩, ⟨.polynomial 49, [11, 9, 47, 13, 69, 5, 45], ⟨58, true, (384673/1000000)⟩⟩, ⟨.polynomial 75, [36, 82, 18, 77, 15, 73, 60], ⟨267, true, (27457/200000)⟩⟩, ⟨.polynomial 53, [17, 68, 29, 8, 34, 69, 28], ⟨47, true, (170433/1000000)⟩⟩, ⟨.polynomial 54, [45, 51, 7, 71, 35, 70, 48], ⟨57, true, (157541/1000000)⟩⟩]
def state54 : List Endpoint := [⟨57, true, (157541/1000000)⟩, ⟨47, true, (170433/1000000)⟩, ⟨267, true, (27457/200000)⟩, ⟨58, true, (384673/1000000)⟩, ⟨136, true, (25819/200000)⟩, ⟨16, true, (101481/1000000)⟩, ⟨189, true, (97743/1000000)⟩, ⟨139, true, (1729/12500)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨57, true, (157541/1000000)⟩, ⟨47, true, (170433/1000000)⟩, ⟨267, true, (27457/200000)⟩, ⟨58, true, (384673/1000000)⟩, ⟨136, true, (25819/200000)⟩, ⟨16, true, (101481/1000000)⟩, ⟨189, true, (97743/1000000)⟩, ⟨14, true, (324513/1000000)⟩, ⟨48, true, (5637/40000)⟩, ⟨347, true, (2719/20000)⟩, ⟨247, true, (61931/500000)⟩, ⟨456, true, (82879/250000)⟩, ⟨38, true, (374013/1000000)⟩, ⟨67, true, (51301/500000)⟩, ⟨156, true, (15219/50000)⟩, ⟨258, true, (234123/1000000)⟩, ⟨28, true, (320797/1000000)⟩, ⟨34, true, (420359/1000000)⟩, ⟨346, true, (234359/1000000)⟩, ⟨134, false, (139273/200000)⟩, ⟨158, true, (229729/1000000)⟩, ⟨145, true, (60727/200000)⟩, ⟨157, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨458, false, (249/1000)⟩, ⟨148, true, (30879/250000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 14, 17, 20, 25, 32, 37, 46, 47, 49, 50, 51, 52, 53, 56, 57, 59, 60, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 76, [15, 5, 3, 39, 16, 14, 31], ⟨168, true, (227793/1000000)⟩⟩, ⟨.polynomial 66, [48, 6, 40], ⟨12, true, (287481/1000000)⟩⟩, ⟨.polynomial 77, [49, 15, 4], ⟨27, true, (332887/1000000)⟩⟩, ⟨.polynomial 56, [49, 8, 7], ⟨13, true, (40447/125000)⟩⟩, ⟨.polynomial 25, [14, 44, 39], ⟨245, true, (154931/500000)⟩⟩, ⟨.polynomial 26, [14, 41, 40], ⟨345, true, (6439/20000)⟩⟩, ⟨.polynomial 59, [1, 30], ⟨258, true, (234441/1000000)⟩⟩, ⟨.polynomial 28, [5], ⟨15, true, (287481/1000000)⟩⟩]
def state55 : List Endpoint := [⟨15, true, (287481/1000000)⟩, ⟨258, true, (234441/1000000)⟩, ⟨345, true, (6439/20000)⟩, ⟨245, true, (154931/500000)⟩, ⟨13, true, (40447/125000)⟩, ⟨27, true, (332887/1000000)⟩, ⟨12, true, (287481/1000000)⟩, ⟨168, true, (227793/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 30, [2], ⟨135, false, (13561/20000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,8, true⟩, [39, 48, 14, 56, 17, 50, 34], ⟨468, true, (109831/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [40, 49, 15, 57, 13, 3, 30], ⟨568, true, (3301/12500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [40, 29, 56, 57, 3, 48, 32], ⟨156, true, (304443/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, false⟩, [40, 47, 12, 13, 29, 6], ⟨347, true, (6809/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [40, 48, 49, 0, 9, 20, 5], ⟨17, true, (9353/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [40, 36, 48, 49, 4, 3, 13], ⟨678, true, (153813/1000000)⟩⟩]
def state56 : List Endpoint := [⟨678, true, (153813/1000000)⟩, ⟨17, true, (9353/31250)⟩, ⟨347, true, (6809/50000)⟩, ⟨156, true, (304443/1000000)⟩, ⟨568, true, (3301/12500)⟩, ⟨468, true, (109831/1000000)⟩, ⟨135, false, (13561/20000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-287481/1000000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-374013/1000000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-420359/1000000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-40447/125000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-5637/40000),[])]
def factor5 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-384673/1000000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [((13561/20000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor10 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((139273/200000),[])]
def factor11 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((13561/20000),[])]
def factor12 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-97743/1000000),[])]
def factor13 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-1/5),[])]
def factor14 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-109831/1000000),[])]
def factor17 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((167121/250000),[]), (1,[3, 6])]
def factor18 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-101481/1000000),[])]
def factor19 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-25819/200000),[])]
def factor20 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-332887/1000000),[])]
def factor21 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-9353/31250),[])]
def factor23 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-304443/1000000),[])]
def factor24 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-153813/1000000),[])]
def factor25 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4]), (-1,[1]), ((-21/250),[])]
def factor33 : Polynomial := [(1,[4]),(-1,[3])]
def factor34 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation35
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation35
def factor35 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation36
def rel : Relation := Relation.quad (3,8,4,5) [7] false
end CoordinateRelation36
def factor36 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
namespace CoordinateRelation37
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation37
def factor37 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]
def factor38 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state56, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨12, true, (287481/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((287481/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (374013/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((374013/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨34, true, (420359/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((420359/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (40447/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((40447/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (5637/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((5637/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (384673/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((384673/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (6439/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((6439/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (139273/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((139273/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (13561/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((13561/20000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (97743/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((97743/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (1/5)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((1/5):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (109831/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((109831/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨456, true, (82879/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((82879/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (101481/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((101481/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (25819/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((25819/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨27, true, (332887/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((332887/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (9353/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((9353/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (304443/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((304443/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (153813/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((153813/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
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
  · have he := p.projected_budgets.2.t8
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_bounds.overlap_rational.2.2.1
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation35.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation35.rel.index facts true).getD [] = (CoordinateRelation35.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation35.rel.terms) hs (by decide +kernel) hr
    unfold factor35
    norm_num [CoordinateRelation35.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation36.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation36.rel.index facts true).getD [] = (CoordinateRelation36.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation36.rel.terms) hs (by decide +kernel) hr
    unfold factor36
    norm_num [CoordinateRelation36.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation37.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation37.rel.index facts true).getD [] = (CoordinateRelation37.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation37.rel.terms) hs (by decide +kernel) hr
    unfold factor37
    norm_num [CoordinateRelation37.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((51307/200000),(377033/1000000)), ((190893/500000),(497647/1000000)), ((19639/31250),(744309/1000000)), ((310109/500000),(366837/500000)), ((310109/500000),(716521/1000000)), ((2181/3125),(9913/12500)), ((138961/1000000),(64481/200000)), ((8559/40000),(187743/500000)), ((133027/250000),(808551/1000000)), ((676033/1000000),(220/251)), ((903697/1000000),1), ((369917/1000000),(126937/250000)), ((72677/500000),(207233/500000)), ((55409/62500),1)]

def box0 : Box := [((31/251),(377033/1000000)), ((190893/500000),(31657/55000)), ((214861/500000),(220/251)), ((255421/500000),(220/251)), ((23343/55000),(220/251)), ((622967/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((279097/500000),1), ((369917/1000000),(31657/55000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(377033/1000000)⟩, ⟨0,1,true,(190893/500000)⟩, ⟨0,5,true,(622967/1000000)⟩, ⟨1,11,true,(369917/1000000)⟩, ⟨2,3,true,(13327/31250)⟩, ⟨3,2,true,(214861/500000)⟩, ⟨4,3,true,(255421/500000)⟩, ⟨5,10,true,(279097/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(377033/1000000)), ((190893/500000),(31657/55000)), ((543361/1000000),(163283/200000)), ((286789/500000),(758049/1000000)), ((23343/55000),(97273/125000)), ((622967/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((421093/500000),1), ((369917/1000000),(31657/55000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup1 : List Cut := [⟨6,2,true,(543361/1000000)⟩, ⟨7,3,true,(10407/20000)⟩, ⟨7,10,true,(374401/500000)⟩, ⟨8,2,false,(163283/200000)⟩, ⟨8,3,true,(286789/500000)⟩, ⟨8,10,true,(421093/500000)⟩, ⟨9,4,false,(97273/125000)⟩, ⟨10,3,false,(758049/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(377033/1000000)), ((190893/500000),(31657/55000)), ((543361/1000000),(163283/200000)), ((286789/500000),(758049/1000000)), ((23343/55000),(759567/1000000)), ((622967/1000000),(213447/250000)), ((31/251),(765187/1000000)), ((8559/40000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((421093/500000),1), ((369917/1000000),(31657/55000)), ((31/251),(102581/200000)), ((80671/100000),1)]
def cutGroup2 : List Cut := [⟨11,4,false,(759567/1000000)⟩, ⟨12,13,true,(566081/1000000)⟩, ⟨13,13,true,(794539/1000000)⟩, ⟨14,5,false,(213447/250000)⟩, ⟨14,12,false,(102581/200000)⟩, ⟨14,13,true,(80671/100000)⟩, ⟨15,7,true,(8559/40000)⟩, ⟨16,6,false,(765187/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(377033/1000000)), ((190893/500000),(31657/55000)), ((543361/1000000),(163283/200000)), ((286789/500000),(758049/1000000)), ((23343/55000),(759567/1000000)), ((622967/1000000),(213447/250000)), ((138961/1000000),(115151/250000)), ((8559/40000),(541641/1000000)), ((102459/250000),(808551/1000000)), ((381237/1000000),(220/251)), ((421093/500000),1), ((369917/1000000),(31657/55000)), ((31/251),(102581/200000)), ((80671/100000),1)]
def cutGroup3 : List Cut := [⟨17,7,false,(749263/1000000)⟩, ⟨18,6,true,(138961/1000000)⟩, ⟨19,6,false,(115151/250000)⟩, ⟨19,7,false,(275171/500000)⟩, ⟨20,9,true,(381237/1000000)⟩, ⟨21,8,false,(808551/1000000)⟩, ⟨22,8,true,(102459/250000)⟩, ⟨23,7,false,(541641/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((8559/40000),(377033/1000000)), ((190893/500000),(569753/1000000)), ((19639/31250),(163283/200000)), ((286789/500000),(758049/1000000)), ((23343/55000),(759567/1000000)), ((622967/1000000),(213447/250000)), ((138961/1000000),(64481/200000)), ((8559/40000),(187743/500000)), ((133027/250000),(808551/1000000)), ((676033/1000000),(220/251)), ((421093/500000),1), ((369917/1000000),(31657/55000)), ((31/251),(102581/200000)), ((80671/100000),1)]
def cutGroup4 : List Cut := [⟨24,9,true,(441669/1000000)⟩, ⟨25,9,true,(676033/1000000)⟩, ⟨26,7,false,(187743/500000)⟩, ⟨27,6,false,(64481/200000)⟩, ⟨28,8,true,(133027/250000)⟩, ⟨29,0,true,(8559/40000)⟩, ⟨29,1,false,(569753/1000000)⟩, ⟨29,2,true,(19639/31250)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((8559/40000),(377033/1000000)), ((190893/500000),(509267/1000000)), ((19639/31250),(760391/1000000)), ((310109/500000),(758049/1000000)), ((310109/500000),(759567/1000000)), ((2181/3125),(213447/250000)), ((138961/1000000),(64481/200000)), ((8559/40000),(187743/500000)), ((133027/250000),(808551/1000000)), ((676033/1000000),(220/251)), ((421093/500000),1), ((369917/1000000),(126937/250000)), ((72677/500000),(102581/200000)), ((80671/100000),1)]
def cutGroup5 : List Cut := [⟨30,2,false,(760391/1000000)⟩, ⟨30,3,true,(310109/500000)⟩, ⟨30,11,false,(126937/250000)⟩, ⟨31,12,true,(72677/500000)⟩, ⟨32,4,true,(232893/500000)⟩, ⟨33,4,true,(310109/500000)⟩, ⟨34,1,false,(509267/1000000)⟩, ⟨35,5,true,(2181/3125)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((51307/200000),(377033/1000000)), ((190893/500000),(509267/1000000)), ((19639/31250),(744309/1000000)), ((310109/500000),(366837/500000)), ((310109/500000),(716521/1000000)), ((2181/3125),(9913/12500)), ((138961/1000000),(64481/200000)), ((8559/40000),(187743/500000)), ((133027/250000),(808551/1000000)), ((676033/1000000),(220/251)), ((903697/1000000),1), ((369917/1000000),(126937/250000)), ((72677/500000),(207233/500000)), ((55409/62500),1)]
def cutGroup6 : List Cut := [⟨36,2,false,(744309/1000000)⟩, ⟨36,4,false,(716521/1000000)⟩, ⟨36,10,true,(903697/1000000)⟩, ⟨37,3,false,(366837/500000)⟩, ⟨37,5,false,(9913/12500)⟩, ⟨37,12,false,(207233/500000)⟩, ⟨37,13,true,(55409/62500)⟩, ⟨38,0,true,(51307/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨38,1,false,(497647/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state56, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  have hbox := refineBox_sound hbox hf cutCheck7
  exact hbox

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state56, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor0.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor0 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hEHQ hACP hAPR hBHP hCFQ
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hkept6 := retain_endpoints hstate5 retainChecked6
  have hstate6 := replayWithCorners_sound hs hx hr hkept6 checked6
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
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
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
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  exact coordinate_false p hs hstate56

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rmpppm
