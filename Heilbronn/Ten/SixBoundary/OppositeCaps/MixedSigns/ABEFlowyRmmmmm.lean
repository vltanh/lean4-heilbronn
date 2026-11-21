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

/-! The scalar contradiction of the AB/EF route rmmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmmmmm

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

def facts : List SFact := [Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (5,6,2) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (6,8,0) true, Bracket.fact (4,6,1) false, Bracket.fact (4,6,0) false, Bracket.fact (4,6,9) false, Bracket.fact (7,2,1) false, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (5,6,3) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (4,6,0) false) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (5,6,3) true) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨2, .central false, .hull 3, .hull 6, false, true⟩, ⟨2, .hull 6, .central true, .hull 3, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central false, .hull 3, false, false⟩, ⟨0, .hull 4, .central false, .hull 2, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (6,8,0) true) :: (Bracket.fact (4,6,1) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨0, .hull 3, .central false, .hull 2, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 2, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩]) ht8 (by rfl)
  let tb22 := (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,2) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,2) false) :: tb16
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩]) ht16 (by rfl)
  exact ht22

def seeds : List Endpoint := [⟨145, false, (31657/55000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (279/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    cap_seed hs (3,4,5) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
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
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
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
    cap_seed hs (0,2,3) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,6⟩
def clause : Clause := [[(1,[23, 56]), (-1,[25, 36]), (-1,[26, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,6,9⟩
def clause : Clause := [[(1,[23, 69]), (-1,[26, 39]), (-1,[29, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(-1,[35, 16]), (1,[13, 56]), (-1,[36, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [[(-1,[345, 147]), (-1,[134, 457]), (1,[347, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (-1,[45, 357]), (1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,3,1,7,9⟩
def clause : Clause := [[(-1,[135, 579]), (-1,[357, 159]), (1,[359, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (1,[124, 137]), (-1,[127, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 3 2 5 1 6
def clause : Clause := [[(-1,[125, 36]), (1,[156, 23]), (-1,[126, 35]), (-1,[256, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 1 6 9
def clause : Clause := [[(-1,[126, 39]), (1,[169, 23]), (-1,[269, 13]), (-1,[129, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (-1,[124, 36]), (1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 9 2 4 5 1
def clause : Clause := [[(-1,[245, 19]), (-1,[145, 29]), (1,[125, 49]), (-1,[124, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 1 7 0 2 3 6
def clause : Clause := [[(1,[23, 167]), (-1,[236, 17]), (-1,[36, 127]), (-1,[26, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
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
def terms : SignedPoly := [(1,[(2,3,4)]),(-1,[(0,2,3)])]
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
def terms : SignedPoly := earSupportTerms (4,3,0,9,5) false (1229881/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(-1,[235, 157]), (-1,[125, 357]), (1,[257, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨5,2,1,7,9⟩
def clause : Clause := [[(-1,[125, 579]), (-1,[257, 159]), (1,[259, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [[(-1,[36, 146]), (1,[46, 136]), (-1,[16, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 0 4 2 5 1 9
def clause : Clause := [[(1,[125, 49]), (-1,[159, 24]), (-1,[129, 45]), (-1,[259, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 0 9 2 3 4 1
def clause : Clause := [[(-1,[234, 19]), (-1,[134, 29]), (1,[124, 39]), (-1,[123, 49])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [[(-1,[134, 269]), (-1,[149, 236]), (1,[139, 246]), (-1,[349, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(-1,[235, 147]), (1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 1 7 2 3 4 5
def clause : Clause := [[(-1,[234, 157]), (-1,[345, 127]), (1,[245, 137]), (-1,[235, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.quad (4,5,9,1) [7] false
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.supportPent (4,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def terms : SignedPoly := earSupportTerms (4,2,0,9,5) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [[(-1,[23, 249]), (1,[24, 239]), (-1,[29, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨5,2,4,1,7⟩
def clause : Clause := [[(1,[245, 157]), (-1,[125, 457]), (-1,[257, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨6,0,2,3,4⟩
def clause : Clause := [[(-1,[26, 346]), (-1,[36, 246]), (1,[46, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (1,[136, 24]), (-1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 2 9 3 4 5 1
def clause : Clause := [[(-1,[345, 129]), (-1,[145, 239]), (1,[135, 249]), (-1,[134, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 3 7 2 4 5 1
def clause : Clause := [[(1,[245, 137]), (-1,[145, 237]), (-1,[125, 347]), (-1,[124, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,2,3,6)
def clause : Clause := [[(1,[23]), (-1,[36]), (-1,[26]), (-1,[236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (1,[249, 57]), (-1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(-1,[25, 457]), (-1,[45, 257]), (1,[57, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.supportPent (7,5,9,6,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 0 6 2 3 1 7
def clause : Clause := [[(1,[123, 67]), (-1,[137, 26]), (-1,[127, 36]), (-1,[237, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [[(-1,[26]), (-1,[67]), (1,[27]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.supportPent (5,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C76

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    signed_clause hs C28.terms (by simpa [C28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.1) (by decide +kernel),
    signed_clause hs C29.terms (by
      have h := p.upper_area.1
      norm_num [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C30.terms (by
      have h := p.upper_area.2
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C31.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C32.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 4 3 0 9 5 false (501/1000) (38/125) (38/125) (1229881/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (4,3,0) false (501/1000) (190743992899/759275000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (4,3,0) false (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 3 0 true
              [(1,[0, 2]), (-1,[2, 3]), (-1,[0])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (3,0,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,0,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel),
    support_pent_clause p.domain hs (4,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 4 2 0 9 5 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,2,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,2,0) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,0,9) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,5,9,6,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 46, 28], ⟨56, false, (63/125)⟩⟩, ⟨.polynomial 1, [1, 17, 16], ⟨157, false, (194791/500000)⟩⟩, ⟨.polynomial 2, [50, 45, 48, 46, 14], ⟨56, true, (75469/500000)⟩⟩, ⟨.polynomial 3, [52, 41, 48, 47, 13], ⟨39, true, (3269/15625)⟩⟩, ⟨.polynomial 4, [50, 0, 49, 47, 16], ⟨69, true, (104761/1000000)⟩⟩, ⟨.polynomial 5, [49, 42, 48, 44, 4], ⟨13, true, (3819/40000)⟩⟩, ⟨.polynomial 6, [40, 26, 38, 27, 7], ⟨234, true, (11851/125000)⟩⟩, ⟨.polynomial 7, [29, 22, 28, 23, 7], ⟨347, true, (22731/200000)⟩⟩]
def state0 : List Endpoint := [⟨347, true, (22731/200000)⟩, ⟨234, true, (11851/125000)⟩, ⟨13, true, (3819/40000)⟩, ⟨69, true, (104761/1000000)⟩, ⟨39, true, (3269/15625)⟩, ⟨56, true, (75469/500000)⟩, ⟨157, false, (194791/500000)⟩, ⟨56, false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [52, 24, 50, 26, 11], ⟨57, true, (22731/200000)⟩⟩, ⟨.polynomial 9, [28, 25, 27, 26, 12], ⟨157, true, (22731/200000)⟩⟩, ⟨.polynomial 10, [29, 23, 28, 24, 8], ⟨359, true, (30879/250000)⟩⟩, ⟨.polynomial 11, [45, 26, 37, 32, 18], ⟨137, true, (164701/1000000)⟩⟩, ⟨.polynomial 12, [46, 26, 37, 31, 17], ⟨139, true, (85997/500000)⟩⟩, ⟨.polynomial 13, [42, 56, 40, 57, 41, 7, 25], ⟨156, true, (6857/40000)⟩⟩, ⟨.polynomial 14, [41, 10, 37, 8, 39, 57, 26], ⟨169, true, (125247/1000000)⟩⟩, ⟨.polynomial 15, [8, 52, 36, 61, 45, 58, 24], ⟨46, true, (13297/100000)⟩⟩]
def state1 : List Endpoint := [⟨46, true, (13297/100000)⟩, ⟨169, true, (125247/1000000)⟩, ⟨156, true, (6857/40000)⟩, ⟨139, true, (85997/500000)⟩, ⟨137, true, (164701/1000000)⟩, ⟨359, true, (30879/250000)⟩, ⟨157, true, (22731/200000)⟩, ⟨57, true, (22731/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [47, 51, 33, 61, 46, 54, 21], ⟨49, true, (85341/500000)⟩⟩, ⟨.polynomial 17, [39, 44, 34, 50, 38, 45, 19], ⟨246, true, (104239/1000000)⟩⟩, ⟨.polynomial 18, [51, 54, 61, 44, 64, 6, 30], ⟨167, true, (28791/250000)⟩⟩, ⟨.polynomial 19, [65, 3, 1], ⟨24, true, (330209/1000000)⟩⟩, ⟨.polynomial 20, [66, 17, 48], ⟨25, true, (168469/500000)⟩⟩, ⟨.polynomial 21, [67, 16, 44], ⟨29, true, (290761/1000000)⟩⟩, ⟨.polynomial 22, [62, 13, 38], ⟨45, true, (59931/200000)⟩⟩, ⟨.polynomial 23, [51, 50, 9], ⟨125, true, (14297/40000)⟩⟩]
def state2 : List Endpoint := [⟨125, true, (14297/40000)⟩, ⟨45, true, (59931/200000)⟩, ⟨29, true, (290761/1000000)⟩, ⟨25, true, (168469/500000)⟩, ⟨24, true, (330209/1000000)⟩, ⟨167, true, (28791/250000)⟩, ⟨246, true, (104239/1000000)⟩, ⟨49, true, (85341/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [51, 48, 5], ⟨127, true, (75291/250000)⟩⟩, ⟨.polynomial 25, [52, 48, 10], ⟨129, true, (311247/1000000)⟩⟩, ⟨.polynomial 26, [18, 44, 42], ⟨345, true, (59931/200000)⟩⟩, ⟨.polynomial 27, [43, 42, 17], ⟨145, true, (59931/200000)⟩⟩, ⟨.polynomial 28, [77], ⟨234, true, (279/1000)⟩⟩, ⟨.polynomial 29, [1], ⟨134, false, (140069/200000)⟩⟩, ⟨.polynomial 30, [3], ⟨135, false, (140069/200000)⟩⟩, ⟨.polynomial 31, [], ⟨458, false, (249/1000)⟩⟩]
def state3 : List Endpoint := [⟨458, false, (249/1000)⟩, ⟨135, false, (140069/200000)⟩, ⟨134, false, (140069/200000)⟩, ⟨234, true, (279/1000)⟩, ⟨145, true, (59931/200000)⟩, ⟨345, true, (59931/200000)⟩, ⟨129, true, (311247/1000000)⟩, ⟨127, true, (75291/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [], ⟨459, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [45, 66, 76, 79, 12, 77], ⟨56, true, (163371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,9, true⟩, [46, 67, 77, 80, 12, 30], ⟨69, true, (26821/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,4, true⟩, [47, 68, 78, 81, 46, 6], ⟨246, false, (334013/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [48, 69, 79, 82, 77, 66, 57], ⟨146, true, (23523/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [49, 70, 80, 83, 76, 13, 56], ⟨156, true, (44171/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [50, 71, 81, 84, 74, 13, 26], ⟨167, true, (153053/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [51, 72, 82, 85, 74, 13, 26], ⟨169, true, (156781/1000000)⟩⟩]
def state4 : List Endpoint := [⟨169, true, (156781/1000000)⟩, ⟨167, true, (153053/1000000)⟩, ⟨156, true, (44171/200000)⟩, ⟨146, true, (23523/100000)⟩, ⟨246, false, (334013/1000000)⟩, ⟨69, true, (26821/250000)⟩, ⟨56, true, (163371/1000000)⟩, ⟨459, false, (249/1000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨169, true, (156781/1000000)⟩, ⟨167, true, (153053/1000000)⟩, ⟨156, true, (44171/200000)⟩, ⟨146, true, (23523/100000)⟩, ⟨246, false, (334013/1000000)⟩, ⟨69, true, (26821/250000)⟩, ⟨56, true, (163371/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨135, false, (140069/200000)⟩, ⟨134, false, (140069/200000)⟩, ⟨234, true, (279/1000)⟩, ⟨145, true, (59931/200000)⟩, ⟨345, true, (59931/200000)⟩, ⟨45, true, (59931/200000)⟩, ⟨24, true, (330209/1000000)⟩, ⟨246, true, (104239/1000000)⟩, ⟨49, true, (85341/500000)⟩, ⟨359, true, (30879/250000)⟩, ⟨347, true, (22731/200000)⟩, ⟨13, true, (3819/40000)⟩, ⟨157, false, (194791/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 20, 22, 23, 29, 32, 34, 38, 40, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 63, 67, 68, 72, 73, 74, 75, 77, 78, 79, 80, 81, 83, 84, 86, 87, 89] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [25, 2, 42, 43, 11, 13, 40], ⟨346, true, (297401/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,4, false⟩, [25, 1, 42, 43, 32, 53, 18], ⟨46, false, (212211/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,5, false⟩, [26, 2, 43, 44, 32, 52, 51], ⟨56, false, (436973/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [26, 39, 40, 22, 57, 17], ⟨57, true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [27, 40, 41, 23, 24, 56, 54], ⟨17, true, (93399/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [28, 41, 42, 24, 50, 21, 48], ⟨267, true, (18963/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [29, 42, 43, 25, 44, 18], ⟨157, true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [29, 0, 42, 43, 20, 47], ⟨347, true, (1828/15625)⟩⟩]
def state5 : List Endpoint := [⟨347, true, (1828/15625)⟩, ⟨157, true, (1828/15625)⟩, ⟨267, true, (18963/200000)⟩, ⟨17, true, (93399/1000000)⟩, ⟨57, true, (1828/15625)⟩, ⟨56, false, (436973/1000000)⟩, ⟨46, false, (212211/500000)⟩, ⟨346, true, (297401/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 33, [21, 15], ⟨349, true, (238987/1000000)⟩⟩, ⟨.polynomial 0, [64, 15, 52], ⟨25, true, (349371/1000000)⟩⟩, ⟨.polynomial 34, [65, 15, 51], ⟨29, true, (73321/250000)⟩⟩, ⟨.polynomial 35, [62, 7, 47], ⟨45, true, (18937/62500)⟩⟩, ⟨.polynomial 36, [28, 54, 15], ⟨124, true, (432469/1000000)⟩⟩, ⟨.polynomial 37, [56, 55, 15], ⟨125, true, (81371/200000)⟩⟩, ⟨.polynomial 38, [56, 8, 15], ⟨127, true, (85217/250000)⟩⟩, ⟨.polynomial 39, [57, 56, 15], ⟨129, true, (342781/1000000)⟩⟩]
def state6 : List Endpoint := [⟨129, true, (342781/1000000)⟩, ⟨127, true, (85217/250000)⟩, ⟨125, true, (81371/200000)⟩, ⟨124, true, (432469/1000000)⟩, ⟨45, true, (18937/62500)⟩, ⟨29, true, (73321/250000)⟩, ⟨25, true, (349371/1000000)⟩, ⟨349, true, (238987/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 40, [8, 53, 52], ⟨345, true, (18937/62500)⟩⟩, ⟨.polynomial 1, [53, 52, 10], ⟨145, true, (18937/62500)⟩⟩, ⟨.polynomial 2, [8, 71, 73, 72, 50], ⟨56, true, (166039/1000000)⟩⟩, ⟨.polynomial 3, [76, 68, 8, 73, 49], ⟨39, true, (109001/500000)⟩⟩, ⟨.polynomial 4, [75, 0, 9, 73, 52], ⟨69, true, (109711/1000000)⟩⟩, ⟨.polynomial 5, [75, 69, 74, 71, 18], ⟨13, true, (2753/25000)⟩⟩, ⟨.polynomial 41, [33, 60, 68, 5, 32], ⟨235, true, (144891/500000)⟩⟩, ⟨.polynomial 7, [6, 58, 63, 59, 45], ⟨347, true, (117531/1000000)⟩⟩]
def state7 : List Endpoint := [⟨347, true, (117531/1000000)⟩, ⟨235, true, (144891/500000)⟩, ⟨13, true, (2753/25000)⟩, ⟨69, true, (109711/1000000)⟩, ⟨39, true, (109001/500000)⟩, ⟨56, true, (166039/1000000)⟩, ⟨145, true, (18937/62500)⟩, ⟨345, true, (18937/62500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 8, [78, 60, 12, 61, 47], ⟨57, true, (117531/1000000)⟩⟩, ⟨.polynomial 42, [2, 18, 11, 62, 34], ⟨257, true, (51217/500000)⟩⟩, ⟨.polynomial 43, [12, 59, 0, 60, 47], ⟨259, true, (15197/125000)⟩⟩, ⟨.polynomial 9, [65, 63, 64, 9, 50], ⟨157, true, (117531/1000000)⟩⟩, ⟨.polynomial 44, [6, 10, 78, 68, 37], ⟨14, true, (13/125)⟩⟩, ⟨.polynomial 45, [16, 63, 13, 11, 54], ⟨149, true, (8583/50000)⟩⟩, ⟨.polynomial 46, [83, 33, 78, 29, 28], ⟨136, true, (11671/100000)⟩⟩, ⟨.polynomial 47, [65, 46, 15, 19, 4, 2, 56], ⟨49, true, (175393/1000000)⟩⟩]
def state8 : List Endpoint := [⟨49, true, (175393/1000000)⟩, ⟨136, true, (11671/100000)⟩, ⟨149, true, (8583/50000)⟩, ⟨14, true, (13/125)⟩, ⟨157, true, (117531/1000000)⟩, ⟨259, true, (15197/125000)⟩, ⟨257, true, (51217/500000)⟩, ⟨57, true, (117531/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 48, [43, 79, 72, 21, 78, 0, 59], ⟨39, true, (227447/1000000)⟩⟩, ⟨.polynomial 17, [16, 75, 15, 78, 73, 76, 42], ⟨246, true, (34207/250000)⟩⟩, ⟨.polynomial 49, [74, 75, 4, 79, 25, 76, 38], ⟨139, true, (232509/1000000)⟩⟩, ⟨.polynomial 50, [12, 70, 21, 11, 81, 71, 44], ⟨247, true, (143807/1000000)⟩⟩, ⟨.polynomial 51, [47, 8, 23, 73, 82, 72, 46], ⟨257, true, (70649/500000)⟩⟩, ⟨.polynomial 52, [48, 9, 20, 22, 14, 72, 65], ⟨137, true, (118131/500000)⟩⟩, ⟨.polynomial 20, [93, 19, 81], ⟨25, true, (352039/1000000)⟩⟩, ⟨.polynomial 21, [94, 18, 80], ⟨29, true, (295711/1000000)⟩⟩]
def state9 : List Endpoint := [⟨29, true, (295711/1000000)⟩, ⟨25, true, (352039/1000000)⟩, ⟨137, true, (118131/500000)⟩, ⟨257, true, (70649/500000)⟩, ⟨247, true, (143807/1000000)⟩, ⟨139, true, (232509/1000000)⟩, ⟨246, true, (34207/250000)⟩, ⟨39, true, (227447/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨29, true, (295711/1000000)⟩, ⟨25, true, (352039/1000000)⟩, ⟨137, true, (118131/500000)⟩, ⟨257, true, (70649/500000)⟩, ⟨247, true, (143807/1000000)⟩, ⟨139, true, (232509/1000000)⟩, ⟨246, true, (34207/250000)⟩, ⟨39, true, (227447/1000000)⟩, ⟨136, true, (11671/100000)⟩, ⟨14, true, (13/125)⟩, ⟨157, true, (117531/1000000)⟩, ⟨57, true, (117531/1000000)⟩, ⟨347, true, (117531/1000000)⟩, ⟨235, true, (144891/500000)⟩, ⟨13, true, (2753/25000)⟩, ⟨129, true, (342781/1000000)⟩, ⟨127, true, (85217/250000)⟩, ⟨125, true, (81371/200000)⟩, ⟨17, true, (93399/1000000)⟩, ⟨146, true, (23523/100000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨359, true, (30879/250000)⟩, ⟨157, false, (194791/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 15, 16, 17, 18, 24, 25, 26, 35, 43, 47, 48, 51, 58, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 22, [53, 11, 39], ⟨45, true, (303531/1000000)⟩⟩, ⟨.polynomial 53, [49, 46, 9], ⟨123, true, (30271/100000)⟩⟩, ⟨.polynomial 54, [6, 5, 41], ⟨245, true, (75621/200000)⟩⟩, ⟨.polynomial 55, [9, 48, 22], ⟨124, true, (232529/500000)⟩⟩, ⟨.polynomial 26, [16, 44, 43], ⟨345, true, (303531/1000000)⟩⟩, ⟨.polynomial 27, [44, 43, 15], ⟨145, true, (303531/1000000)⟩⟩, ⟨.polynomial 56, [26], ⟨149, true, (1/5)⟩⟩, ⟨.polynomial 57, [6, 27], ⟨49, true, (229651/1000000)⟩⟩]
def state10 : List Endpoint := [⟨49, true, (229651/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨145, true, (303531/1000000)⟩, ⟨345, true, (303531/1000000)⟩, ⟨124, true, (232529/500000)⟩, ⟨245, true, (75621/200000)⟩, ⟨123, true, (30271/100000)⟩, ⟨45, true, (303531/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 29, [2], ⟨134, false, (696469/1000000)⟩⟩, ⟨.polynomial 30, [4], ⟨135, false, (696469/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [45, 58, 64, 66, 11, 65], ⟨56, true, (166611/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,9, true⟩, [46, 59, 65, 67, 11, 18], ⟨69, true, (56129/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [47, 60, 66, 68, 21, 8, 55], ⟨146, true, (25023/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [48, 61, 67, 69, 65, 30, 54], ⟨156, true, (115731/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [49, 62, 68, 70, 32, 30, 16], ⟨167, true, (44289/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [50, 63, 69, 71, 64, 30, 20], ⟨169, true, (176533/1000000)⟩⟩]
def state11 : List Endpoint := [⟨169, true, (176533/1000000)⟩, ⟨167, true, (44289/250000)⟩, ⟨156, true, (115731/500000)⟩, ⟨146, true, (25023/100000)⟩, ⟨69, true, (56129/500000)⟩, ⟨56, true, (166611/1000000)⟩, ⟨135, false, (696469/1000000)⟩, ⟨134, false, (696469/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [44, 2, 61, 62, 38, 11, 59], ⟨346, true, (29783/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,4, false⟩, [44, 1, 61, 62, 51, 26, 9], ⟨46, false, (103279/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [44, 57, 58, 30, 73, 17], ⟨57, true, (58809/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [45, 58, 59, 31, 33, 28, 71], ⟨17, true, (97543/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [46, 59, 60, 32, 68, 26, 66], ⟨267, true, (100081/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [47, 60, 61, 33, 62, 15], ⟨157, true, (58809/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [47, 0, 60, 61, 44, 35, 20], ⟨237, true, (284573/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [48, 1, 61, 62, 18, 66], ⟨347, true, (58809/500000)⟩⟩]
def state12 : List Endpoint := [⟨347, true, (58809/500000)⟩, ⟨237, true, (284573/1000000)⟩, ⟨157, true, (58809/500000)⟩, ⟨267, true, (100081/1000000)⟩, ⟨17, true, (97543/1000000)⟩, ⟨57, true, (58809/500000)⟩, ⟨46, false, (103279/250000)⟩, ⟨346, true, (29783/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 58, [21, 44], ⟨249, true, (327203/1000000)⟩⟩, ⟨.polynomial 0, [81, 14, 71], ⟨25, true, (352611/1000000)⟩⟩, ⟨.polynomial 34, [82, 14, 70], ⟨29, true, (149129/500000)⟩⟩, ⟨.polynomial 35, [80, 8, 66], ⟨45, true, (151809/500000)⟩⟩, ⟨.polynomial 36, [34, 73, 15], ⟨124, true, (240029/500000)⟩⟩, ⟨.polynomial 37, [75, 74, 15], ⟨125, true, (208731/500000)⟩⟩, ⟨.polynomial 38, [75, 9, 15], ⟨127, true, (370237/1000000)⟩⟩, ⟨.polynomial 39, [76, 75, 15], ⟨129, true, (362533/1000000)⟩⟩]
def state13 : List Endpoint := [⟨129, true, (362533/1000000)⟩, ⟨127, true, (370237/1000000)⟩, ⟨125, true, (208731/500000)⟩, ⟨124, true, (240029/500000)⟩, ⟨45, true, (151809/500000)⟩, ⟨29, true, (149129/500000)⟩, ⟨25, true, (352611/1000000)⟩, ⟨249, true, (327203/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 40, [8, 72, 71], ⟨345, true, (151809/500000)⟩⟩, ⟨.polynomial 1, [72, 71, 11], ⟨145, true, (151809/500000)⟩⟩, ⟨.polynomial 2, [8, 88, 90, 89, 69], ⟨56, true, (83367/500000)⟩⟩, ⟨.polynomial 59, [93, 10, 8, 57, 69], ⟨239, true, (252903/1000000)⟩⟩, ⟨.polynomial 41, [58, 77, 34, 3, 27], ⟨235, true, (301981/1000000)⟩⟩, ⟨.polynomial 7, [4, 75, 80, 76, 62], ⟨347, true, (1838/15625)⟩⟩, ⟨.polynomial 8, [93, 77, 10, 78, 64], ⟨57, true, (1838/15625)⟩⟩, ⟨.polynomial 60, [9, 78, 42, 5, 70], ⟨157, true, (118441/1000000)⟩⟩]
def state14 : List Endpoint := [⟨157, true, (118441/1000000)⟩, ⟨57, true, (1838/15625)⟩, ⟨347, true, (1838/15625)⟩, ⟨235, true, (301981/1000000)⟩, ⟨239, true, (252903/1000000)⟩, ⟨56, true, (83367/500000)⟩, ⟨145, true, (151809/500000)⟩, ⟨345, true, (151809/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨157, true, (118441/1000000)⟩, ⟨57, true, (1838/15625)⟩, ⟨347, true, (1838/15625)⟩, ⟨235, true, (301981/1000000)⟩, ⟨239, true, (252903/1000000)⟩, ⟨56, true, (83367/500000)⟩, ⟨145, true, (151809/500000)⟩, ⟨345, true, (151809/500000)⟩, ⟨129, true, (362533/1000000)⟩, ⟨127, true, (370237/1000000)⟩, ⟨125, true, (208731/500000)⟩, ⟨124, true, (240029/500000)⟩, ⟨249, true, (327203/1000000)⟩, ⟨237, true, (284573/1000000)⟩, ⟨17, true, (97543/1000000)⟩, ⟨46, false, (103279/250000)⟩, ⟨346, true, (29783/100000)⟩, ⟨146, true, (25023/100000)⟩, ⟨135, false, (696469/1000000)⟩, ⟨134, false, (696469/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨123, true, (30271/100000)⟩, ⟨257, true, (70649/500000)⟩, ⟨246, true, (34207/250000)⟩, ⟨13, true, (2753/25000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨359, true, (30879/250000)⟩, ⟨157, false, (194791/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 17, 20, 22, 23, 27, 30, 31, 33, 38, 43, 46, 54, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 43, [10, 41, 22, 42, 29], ⟨259, true, (26677/200000)⟩⟩, ⟨.polynomial 61, [62, 21, 54, 12, 33], ⟨14, true, (2747/25000)⟩⟩, ⟨.polynomial 62, [23, 22, 10, 50, 37], ⟨139, true, (244619/1000000)⟩⟩, ⟨.polynomial 63, [63, 19, 61, 26, 18], ⟨236, true, (97849/1000000)⟩⟩, ⟨.polynomial 15, [31, 58, 52, 64, 15, 62, 41], ⟨46, true, (33353/200000)⟩⟩, ⟨.polynomial 64, [25, 65, 13, 0, 17, 59, 40], ⟨69, true, (24983/200000)⟩⟩, ⟨.polynomial 65, [30, 29, 60, 33, 64, 17, 45], ⟨136, true, (7759/62500)⟩⟩, ⟨.polynomial 17, [14, 57, 13, 3, 55, 58, 25], ⟨246, true, (139871/1000000)⟩⟩]
def state15 : List Endpoint := [⟨246, true, (139871/1000000)⟩, ⟨136, true, (7759/62500)⟩, ⟨69, true, (24983/200000)⟩, ⟨46, true, (33353/200000)⟩, ⟨236, true, (97849/1000000)⟩, ⟨139, true, (244619/1000000)⟩, ⟨14, true, (2747/25000)⟩, ⟨259, true, (26677/200000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 66, [15, 16, 14, 12, 56, 7, 26], ⟨249, true, (13983/40000)⟩⟩, ⟨.polynomial 67, [15, 22, 19, 11, 20, 54, 45], ⟨137, true, (65273/250000)⟩⟩, ⟨.polynomial 50, [13, 53, 20, 12, 31, 54, 28], ⟨247, true, (151253/1000000)⟩⟩, ⟨.polynomial 51, [38, 11, 22, 56, 32, 55, 30], ⟨257, true, (15197/100000)⟩⟩, ⟨.polynomial 68, [23, 53, 32, 0, 20, 56, 46], ⟨157, true, (124079/1000000)⟩⟩, ⟨.polynomial 69, [73, 71, 9], ⟨23, true, (283849/1000000)⟩⟩, ⟨.polynomial 20, [74, 19, 65], ⟨25, true, (176367/500000)⟩⟩, ⟨.polynomial 21, [75, 9, 64], ⟨29, true, (62183/200000)⟩⟩]
def state16 : List Endpoint := [⟨29, true, (62183/200000)⟩, ⟨25, true, (176367/500000)⟩, ⟨23, true, (283849/1000000)⟩, ⟨157, true, (124079/1000000)⟩, ⟨257, true, (15197/100000)⟩, ⟨247, true, (151253/1000000)⟩, ⟨137, true, (65273/250000)⟩, ⟨249, true, (13983/40000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 22, [73, 17, 60], ⟨45, true, (18977/62500)⟩⟩, ⟨.polynomial 53, [13, 67, 10], ⟨123, true, (314993/1000000)⟩⟩, ⟨.polynomial 55, [10, 68, 35], ⟨124, true, (483101/1000000)⟩⟩, ⟨.polynomial 26, [21, 64, 63], ⟨345, true, (18977/62500)⟩⟩, ⟨.polynomial 27, [64, 63, 7], ⟨145, true, (310079/1000000)⟩⟩, ⟨.polynomial 57, [4, 46], ⟨49, true, (229727/1000000)⟩⟩, ⟨.polynomial 28, [8], ⟨234, true, (283849/1000000)⟩⟩, ⟨.polynomial 29, [2], ⟨134, false, (689921/1000000)⟩⟩]
def state17 : List Endpoint := [⟨134, false, (689921/1000000)⟩, ⟨234, true, (283849/1000000)⟩, ⟨49, true, (229727/1000000)⟩, ⟨145, true, (310079/1000000)⟩, ⟨345, true, (18977/62500)⟩, ⟨124, true, (483101/1000000)⟩, ⟨123, true, (314993/1000000)⟩, ⟨45, true, (18977/62500)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 30, [4], ⟨135, false, (43523/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [65, 21, 83, 85, 10, 84], ⟨56, true, (4169/25000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [66, 22, 84, 86, 24, 7, 74], ⟨146, true, (128729/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [67, 23, 85, 87, 83, 37, 73], ⟨156, true, (116869/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [68, 24, 86, 88, 42, 37, 18], ⟨167, true, (191151/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [69, 25, 87, 89, 82, 37, 26], ⟨169, true, (18337/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [66, 74, 18, 19, 40, 9], ⟨157, true, (1557/12500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [64, 3, 81, 82, 8, 11, 79], ⟨346, true, (18851/62500)⟩⟩]
def state18 : List Endpoint := [⟨346, true, (18851/62500)⟩, ⟨157, true, (1557/12500)⟩, ⟨169, true, (18337/100000)⟩, ⟨167, true, (191151/1000000)⟩, ⟨156, true, (116869/500000)⟩, ⟨146, true, (128729/500000)⟩, ⟨56, true, (4169/25000)⟩, ⟨135, false, (43523/62500)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨346, true, (18851/62500)⟩, ⟨157, true, (1557/12500)⟩, ⟨169, true, (18337/100000)⟩, ⟨167, true, (191151/1000000)⟩, ⟨156, true, (116869/500000)⟩, ⟨146, true, (128729/500000)⟩, ⟨56, true, (4169/25000)⟩, ⟨135, false, (43523/62500)⟩, ⟨134, false, (689921/1000000)⟩, ⟨234, true, (283849/1000000)⟩, ⟨49, true, (229727/1000000)⟩, ⟨345, true, (18977/62500)⟩, ⟨123, true, (314993/1000000)⟩, ⟨45, true, (18977/62500)⟩, ⟨29, true, (62183/200000)⟩, ⟨23, true, (283849/1000000)⟩, ⟨257, true, (15197/100000)⟩, ⟨249, true, (13983/40000)⟩, ⟨246, true, (139871/1000000)⟩, ⟨236, true, (97849/1000000)⟩, ⟨14, true, (2747/25000)⟩, ⟨347, true, (1838/15625)⟩, ⟨235, true, (301981/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨13, true, (2753/25000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨359, true, (30879/250000)⟩, ⟨157, false, (194791/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 23, 24, 28, 30, 34, 35, 52, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 0,4, false⟩, [31, 2, 48, 49, 38, 20, 10], ⟨46, false, (206077/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [31, 44, 45, 22, 59, 14], ⟨57, true, (23527/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [32, 45, 46, 23, 26, 22, 57], ⟨17, true, (98493/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [33, 46, 47, 24, 22, 21, 53], ⟨267, true, (25339/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [33, 5, 46, 47, 13, 26, 16], ⟨237, true, (29181/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [34, 6, 47, 48, 16, 52], ⟨347, true, (23527/200000)⟩⟩, ⟨.polynomial 0, [65, 12, 56], ⟨25, true, (8819/25000)⟩⟩, ⟨.polynomial 35, [63, 5, 50], ⟨45, true, (60727/200000)⟩⟩]
def state19 : List Endpoint := [⟨45, true, (60727/200000)⟩, ⟨25, true, (8819/25000)⟩, ⟨347, true, (23527/200000)⟩, ⟨237, true, (29181/100000)⟩, ⟨267, true, (25339/250000)⟩, ⟨17, true, (98493/1000000)⟩, ⟨57, true, (23527/200000)⟩, ⟨46, false, (206077/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 36, [26, 57, 13], ⟨124, true, (490329/1000000)⟩⟩, ⟨.polynomial 37, [59, 58, 13], ⟨125, true, (209869/500000)⟩⟩, ⟨.polynomial 38, [59, 6, 13], ⟨127, true, (385507/1000000)⟩⟩, ⟨.polynomial 39, [60, 59, 13], ⟨129, true, (36937/100000)⟩⟩, ⟨.polynomial 40, [6, 56, 55], ⟨345, true, (60727/200000)⟩⟩, ⟨.polynomial 1, [56, 55, 14], ⟨145, true, (1941/6250)⟩⟩, ⟨.polynomial 2, [7, 71, 73, 72, 53], ⟨56, true, (83383/500000)⟩⟩, ⟨.polynomial 59, [30, 32, 29, 24, 53], ⟨239, true, (271709/1000000)⟩⟩]
def state20 : List Endpoint := [⟨239, true, (271709/1000000)⟩, ⟨56, true, (83383/500000)⟩, ⟨145, true, (1941/6250)⟩, ⟨345, true, (60727/200000)⟩, ⟨129, true, (36937/100000)⟩, ⟨127, true, (385507/1000000)⟩, ⟨125, true, (209869/500000)⟩, ⟨124, true, (490329/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 41, [25, 61, 28, 3, 24], ⟨235, true, (313243/1000000)⟩⟩, ⟨.polynomial 60, [7, 60, 33, 3, 52], ⟨157, true, (124973/1000000)⟩⟩, ⟨.polynomial 43, [8, 58, 34, 59, 46], ⟨259, true, (34119/250000)⟩⟩, ⟨.polynomial 61, [79, 42, 71, 10, 50], ⟨14, true, (5577/50000)⟩⟩, ⟨.polynomial 62, [32, 43, 8, 67, 54], ⟨139, true, (62683/250000)⟩⟩, ⟨.polynomial 63, [80, 21, 78, 39, 20], ⟨236, true, (49809/500000)⟩⟩, ⟨.polynomial 15, [31, 75, 69, 81, 13, 79, 58], ⟨46, true, (33779/200000)⟩⟩, ⟨.polynomial 64, [46, 82, 11, 0, 40, 76, 57], ⟨69, true, (129487/1000000)⟩⟩]
def state21 : List Endpoint := [⟨69, true, (129487/1000000)⟩, ⟨46, true, (33779/200000)⟩, ⟨236, true, (49809/500000)⟩, ⟨139, true, (62683/250000)⟩, ⟨14, true, (5577/50000)⟩, ⟨259, true, (34119/250000)⟩, ⟨157, true, (124973/1000000)⟩, ⟨235, true, (313243/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 65, [48, 42, 77, 33, 81, 15, 62], ⟨136, true, (31667/250000)⟩⟩, ⟨.polynomial 17, [12, 74, 11, 3, 72, 75, 32], ⟨246, true, (70829/500000)⟩⟩, ⟨.polynomial 66, [13, 14, 12, 10, 73, 7, 33], ⟨249, true, (11419/31250)⟩⟩, ⟨.polynomial 67, [13, 22, 17, 21, 18, 71, 62], ⟨137, true, (134493/500000)⟩⟩, ⟨.polynomial 50, [11, 70, 18, 22, 40, 71, 35], ⟨247, true, (30961/200000)⟩⟩, ⟨.polynomial 51, [38, 11, 20, 73, 41, 72, 37], ⟨257, true, (39993/250000)⟩⟩, ⟨.polynomial 68, [21, 70, 53, 0, 18, 73, 63], ⟨157, true, (3193/25000)⟩⟩, ⟨.polynomial 69, [90, 88, 9], ⟨23, true, (142809/500000)⟩⟩]
def state22 : List Endpoint := [⟨23, true, (142809/500000)⟩, ⟨157, true, (3193/25000)⟩, ⟨257, true, (39993/250000)⟩, ⟨247, true, (30961/200000)⟩, ⟨137, true, (134493/500000)⟩, ⟨249, true, (11419/31250)⟩, ⟨246, true, (70829/500000)⟩, ⟨136, true, (31667/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨23, true, (142809/500000)⟩, ⟨157, true, (3193/25000)⟩, ⟨257, true, (39993/250000)⟩, ⟨247, true, (30961/200000)⟩, ⟨137, true, (134493/500000)⟩, ⟨249, true, (11419/31250)⟩, ⟨246, true, (70829/500000)⟩, ⟨136, true, (31667/250000)⟩, ⟨69, true, (129487/1000000)⟩, ⟨46, true, (33779/200000)⟩, ⟨236, true, (49809/500000)⟩, ⟨139, true, (62683/250000)⟩, ⟨14, true, (5577/50000)⟩, ⟨235, true, (313243/1000000)⟩, ⟨56, true, (83383/500000)⟩, ⟨345, true, (60727/200000)⟩, ⟨129, true, (36937/100000)⟩, ⟨127, true, (385507/1000000)⟩, ⟨125, true, (209869/500000)⟩, ⟨45, true, (60727/200000)⟩, ⟨347, true, (23527/200000)⟩, ⟨17, true, (98493/1000000)⟩, ⟨146, true, (128729/500000)⟩, ⟨149, true, (1/5)⟩, ⟨13, true, (2753/25000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨359, true, (30879/250000)⟩, ⟨157, false, (194791/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 19, 20, 21, 22, 24, 26, 29, 37, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 19, [59, 9, 6], ⟨24, true, (403553/1000000)⟩⟩, ⟨.polynomial 20, [60, 15, 51], ⟨25, true, (176383/500000)⟩⟩, ⟨.polynomial 21, [61, 10, 50], ⟨29, true, (315487/1000000)⟩⟩, ⟨.polynomial 53, [13, 52, 10], ⟨123, true, (159643/500000)⟩⟩, ⟨.polynomial 55, [10, 53, 26], ⟨124, true, (123029/250000)⟩⟩, ⟨.polynomial 27, [48, 47, 6], ⟨145, true, (7843/25000)⟩⟩, ⟨.polynomial 57, [25, 31], ⟨49, true, (229729/1000000)⟩⟩, ⟨.polynomial 28, [7], ⟨234, true, (142809/500000)⟩⟩]
def state23 : List Endpoint := [⟨234, true, (142809/500000)⟩, ⟨49, true, (229729/1000000)⟩, ⟨145, true, (7843/25000)⟩, ⟨124, true, (123029/250000)⟩, ⟨123, true, (159643/500000)⟩, ⟨29, true, (315487/1000000)⟩, ⟨25, true, (176383/500000)⟩, ⟨24, true, (403553/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 29, [2], ⟨134, false, (17157/25000)⟩⟩, ⟨.polynomial 30, [24], ⟨135, false, (139273/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [49, 20, 67, 69, 8, 68], ⟨56, true, (166767/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [50, 21, 68, 70, 23, 6, 58], ⟨146, true, (13017/50000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [51, 22, 69, 71, 67, 30, 57], ⟨156, true, (117113/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [52, 23, 70, 72, 34, 30, 17], ⟨167, true, (24583/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [53, 24, 71, 73, 66, 30, 25], ⟨169, true, (186149/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [50, 58, 17, 18, 33, 9], ⟨157, true, (129307/1000000)⟩⟩]
def state24 : List Endpoint := [⟨157, true, (129307/1000000)⟩, ⟨169, true, (186149/1000000)⟩, ⟨167, true, (24583/125000)⟩, ⟨156, true, (117113/500000)⟩, ⟨146, true, (13017/50000)⟩, ⟨56, true, (166767/1000000)⟩, ⟨135, false, (139273/200000)⟩, ⟨134, false, (17157/25000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [48, 3, 65, 66, 8, 31, 63], ⟨346, true, (302993/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,4, false⟩, [48, 2, 65, 66, 55, 29, 10], ⟨46, false, (82377/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [48, 61, 62, 38, 42, 30, 73], ⟨17, true, (98761/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [49, 62, 63, 39, 29, 25, 69], ⟨267, true, (101931/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [49, 4, 62, 63, 12, 33, 16], ⟨237, true, (295521/1000000)⟩⟩, ⟨.polynomial 0, [80, 10, 71], ⟨25, true, (352767/1000000)⟩⟩, ⟨.polynomial 36, [28, 71, 10], ⟨124, true, (247499/500000)⟩⟩, ⟨.polynomial 37, [73, 72, 10], ⟨125, true, (210113/500000)⟩⟩]
def state25 : List Endpoint := [⟨125, true, (210113/500000)⟩, ⟨124, true, (247499/500000)⟩, ⟨25, true, (352767/1000000)⟩, ⟨237, true, (295521/1000000)⟩, ⟨267, true, (101931/1000000)⟩, ⟨17, true, (98761/1000000)⟩, ⟨46, false, (82377/200000)⟩, ⟨346, true, (302993/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 38, [73, 4, 10], ⟨127, true, (78319/200000)⟩⟩, ⟨.polynomial 39, [74, 73, 10], ⟨129, true, (372149/1000000)⟩⟩, ⟨.polynomial 1, [69, 68, 10], ⟨145, true, (315307/1000000)⟩⟩, ⟨.polynomial 59, [27, 32, 24, 19, 65], ⟨239, true, (281849/1000000)⟩⟩, ⟨.polynomial 41, [20, 73, 24, 43, 19], ⟨235, true, (317899/1000000)⟩⟩, ⟨.polynomial 60, [5, 72, 31, 2, 64], ⟨157, true, (129741/1000000)⟩⟩, ⟨.polynomial 43, [6, 70, 32, 71, 58], ⟨259, true, (138503/1000000)⟩⟩, ⟨.polynomial 61, [91, 54, 83, 8, 62], ⟨14, true, (56147/500000)⟩⟩]
def state26 : List Endpoint := [⟨14, true, (56147/500000)⟩, ⟨259, true, (138503/1000000)⟩, ⟨157, true, (129741/1000000)⟩, ⟨235, true, (317899/1000000)⟩, ⟨239, true, (281849/1000000)⟩, ⟨145, true, (315307/1000000)⟩, ⟨129, true, (372149/1000000)⟩, ⟨127, true, (78319/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 62, [28, 55, 6, 79, 66], ⟨139, true, (126529/500000)⟩⟩, ⟨.polynomial 63, [92, 16, 90, 39, 15], ⟨236, true, (50199/500000)⟩⟩, ⟨.polynomial 15, [26, 87, 81, 93, 11, 91, 70], ⟨46, true, (84901/500000)⟩⟩, ⟨.polynomial 64, [58, 94, 9, 0, 40, 88, 69], ⟨69, true, (16511/125000)⟩⟩, ⟨.polynomial 65, [60, 42, 89, 28, 93, 13, 74], ⟨136, true, (127821/1000000)⟩⟩, ⟨.polynomial 17, [52, 86, 10, 3, 84, 87, 27], ⟨246, true, (142691/1000000)⟩⟩, ⟨.polynomial 66, [53, 12, 11, 10, 85, 7, 28], ⟨249, true, (3743/10000)⟩⟩, ⟨.polynomial 67, [12, 18, 15, 59, 16, 83, 74], ⟨137, true, (136701/500000)⟩⟩]
def state27 : List Endpoint := [⟨137, true, (136701/500000)⟩, ⟨249, true, (3743/10000)⟩, ⟨246, true, (142691/1000000)⟩, ⟨136, true, (127821/1000000)⟩, ⟨69, true, (16511/125000)⟩, ⟨46, true, (84901/500000)⟩, ⟨236, true, (50199/500000)⟩, ⟨139, true, (126529/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨137, true, (136701/500000)⟩, ⟨249, true, (3743/10000)⟩, ⟨246, true, (142691/1000000)⟩, ⟨136, true, (127821/1000000)⟩, ⟨69, true, (16511/125000)⟩, ⟨236, true, (50199/500000)⟩, ⟨139, true, (126529/500000)⟩, ⟨14, true, (56147/500000)⟩, ⟨157, true, (129741/1000000)⟩, ⟨235, true, (317899/1000000)⟩, ⟨129, true, (372149/1000000)⟩, ⟨127, true, (78319/200000)⟩, ⟨125, true, (210113/500000)⟩, ⟨124, true, (247499/500000)⟩, ⟨25, true, (352767/1000000)⟩, ⟨17, true, (98761/1000000)⟩, ⟨146, true, (13017/50000)⟩, ⟨135, false, (139273/200000)⟩, ⟨134, false, (17157/25000)⟩, ⟨234, true, (142809/500000)⟩, ⟨49, true, (229729/1000000)⟩, ⟨123, true, (159643/500000)⟩, ⟨29, true, (315487/1000000)⟩, ⟨24, true, (403553/1000000)⟩, ⟨257, true, (39993/250000)⟩, ⟨345, true, (60727/200000)⟩, ⟨347, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨13, true, (2753/25000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨359, true, (30879/250000)⟩, ⟨157, false, (194791/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 14, 15, 16, 17, 18, 21, 28, 30, 31, 32, 33, 36, 37, 39, 42, 55, 60, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 50, [9, 46, 12, 26, 21, 47, 17], ⟨247, true, (39021/250000)⟩⟩, ⟨.polynomial 70, [24, 45, 21, 25, 23, 48, 38], ⟨57, true, (59111/500000)⟩⟩, ⟨.polynomial 51, [21, 10, 15, 50, 23, 49, 20], ⟨257, true, (82171/500000)⟩⟩, ⟨.polynomial 69, [65, 64, 8], ⟨23, true, (143199/500000)⟩⟩, ⟨.polynomial 21, [66, 8, 56], ⟨29, true, (39761/125000)⟩⟩, ⟨.polynomial 22, [65, 3, 52], ⟨45, true, (152111/500000)⟩⟩, ⟨.polynomial 53, [11, 59, 9], ⟨123, true, (321219/1000000)⟩⟩, ⟨.polynomial 55, [9, 60, 23], ⟨124, true, (496031/1000000)⟩⟩]
def state28 : List Endpoint := [⟨124, true, (496031/1000000)⟩, ⟨123, true, (321219/1000000)⟩, ⟨45, true, (152111/500000)⟩, ⟨29, true, (39761/125000)⟩, ⟨23, true, (143199/500000)⟩, ⟨257, true, (82171/500000)⟩, ⟨57, true, (59111/500000)⟩, ⟨247, true, (39021/250000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 27, [55, 54, 16], ⟨145, true, (315741/1000000)⟩⟩, ⟨.polynomial 57, [3, 38], ⟨49, true, (230173/1000000)⟩⟩, ⟨.polynomial 28, [6], ⟨234, true, (143199/500000)⟩⟩, ⟨.polynomial 29, [2], ⟨134, false, (684259/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [55, 17, 73, 74, 19, 4, 63], ⟨146, true, (261611/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [56, 18, 74, 75, 72, 25, 62], ⟨156, true, (234331/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [57, 19, 75, 76, 29, 25, 14], ⟨167, true, (199071/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [58, 20, 76, 77, 71, 25, 21], ⟨169, true, (46811/250000)⟩⟩]
def state29 : List Endpoint := [⟨169, true, (46811/250000)⟩, ⟨167, true, (199071/1000000)⟩, ⟨156, true, (234331/1000000)⟩, ⟨146, true, (261611/1000000)⟩, ⟨134, false, (684259/1000000)⟩, ⟨234, true, (143199/500000)⟩, ⟨49, true, (230173/1000000)⟩, ⟨145, true, (315741/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,5, true⟩, [55, 63, 13, 15, 30, 10], ⟨57, true, (24001/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [56, 64, 14, 16, 29, 8], ⟨157, true, (131841/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [54, 4, 71, 72, 7, 43, 69], ⟨346, true, (759/2500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,4, false⟩, [54, 3, 71, 72, 61, 26, 9], ⟨46, false, (102923/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [54, 67, 68, 46, 48, 27, 79], ⟨17, true, (98883/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [55, 68, 69, 47, 26, 23, 75], ⟨267, true, (6389/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [55, 4, 68, 69, 11, 31, 15], ⟨237, true, (148557/500000)⟩⟩, ⟨.polynomial 35, [83, 6, 70], ⟨45, true, (61201/200000)⟩⟩]
def state30 : List Endpoint := [⟨45, true, (61201/200000)⟩, ⟨237, true, (148557/500000)⟩, ⟨267, true, (6389/62500)⟩, ⟨17, true, (98883/1000000)⟩, ⟨46, false, (102923/250000)⟩, ⟨346, true, (759/2500)⟩, ⟨157, true, (131841/1000000)⟩, ⟨57, true, (24001/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 36, [26, 77, 11], ⟨124, true, (248651/500000)⟩⟩, ⟨.polynomial 37, [79, 78, 11], ⟨125, true, (420331/1000000)⟩⟩, ⟨.polynomial 38, [79, 4, 11], ⟨127, true, (78859/200000)⟩⟩, ⟨.polynomial 39, [80, 79, 11], ⟨129, true, (93311/250000)⟩⟩, ⟨.polynomial 1, [75, 74, 10], ⟨145, true, (317841/1000000)⟩⟩, ⟨.polynomial 59, [25, 30, 24, 18, 71], ⟨239, true, (287389/1000000)⟩⟩, ⟨.polynomial 41, [19, 79, 23, 55, 18], ⟨235, true, (320179/1000000)⟩⟩, ⟨.polynomial 71, [45, 78, 7, 28, 70], ⟨57, true, (12043/100000)⟩⟩]
def state31 : List Endpoint := [⟨57, true, (12043/100000)⟩, ⟨235, true, (320179/1000000)⟩, ⟨239, true, (287389/1000000)⟩, ⟨145, true, (317841/1000000)⟩, ⟨129, true, (93311/250000)⟩, ⟨127, true, (78859/200000)⟩, ⟨125, true, (420331/1000000)⟩, ⟨124, true, (248651/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨57, true, (12043/100000)⟩, ⟨235, true, (320179/1000000)⟩, ⟨239, true, (287389/1000000)⟩, ⟨145, true, (317841/1000000)⟩, ⟨129, true, (93311/250000)⟩, ⟨127, true, (78859/200000)⟩, ⟨125, true, (420331/1000000)⟩, ⟨124, true, (248651/500000)⟩, ⟨237, true, (148557/500000)⟩, ⟨17, true, (98883/1000000)⟩, ⟨46, false, (102923/250000)⟩, ⟨346, true, (759/2500)⟩, ⟨146, true, (261611/1000000)⟩, ⟨134, false, (684259/1000000)⟩, ⟨234, true, (143199/500000)⟩, ⟨123, true, (321219/1000000)⟩, ⟨257, true, (82171/500000)⟩, ⟨249, true, (3743/10000)⟩, ⟨246, true, (142691/1000000)⟩, ⟨25, true, (352767/1000000)⟩, ⟨135, false, (139273/200000)⟩, ⟨345, true, (60727/200000)⟩, ⟨347, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨13, true, (2753/25000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨359, true, (30879/250000)⟩, ⟨157, false, (194791/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 19, 20, 21, 25, 29, 33, 34, 46, 49, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 60, [6, 42, 16, 3, 34], ⟨157, true, (26471/200000)⟩⟩, ⟨.polynomial 43, [7, 40, 17, 41, 29], ⟨259, true, (139571/1000000)⟩⟩, ⟨.polynomial 61, [60, 25, 53, 9, 33], ⟨14, true, (112667/1000000)⟩⟩, ⟨.polynomial 62, [18, 26, 7, 49, 36], ⟨139, true, (254029/1000000)⟩⟩, ⟨.polynomial 63, [61, 15, 60, 22, 14], ⟨236, true, (20163/200000)⟩⟩, ⟨.polynomial 15, [19, 57, 51, 62, 12, 61, 40], ⟨46, true, (170237/1000000)⟩⟩, ⟨.polynomial 64, [29, 63, 10, 0, 23, 58, 39], ⟨69, true, (133429/1000000)⟩⟩, ⟨.polynomial 65, [31, 25, 59, 21, 63, 14, 44], ⟨136, true, (128401/1000000)⟩⟩]
def state32 : List Endpoint := [⟨136, true, (128401/1000000)⟩, ⟨69, true, (133429/1000000)⟩, ⟨46, true, (170237/1000000)⟩, ⟨236, true, (20163/200000)⟩, ⟨139, true, (254029/1000000)⟩, ⟨14, true, (112667/1000000)⟩, ⟨259, true, (139571/1000000)⟩, ⟨157, true, (26471/200000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 17, [29, 56, 11, 3, 54, 57, 28], ⟨246, true, (71623/500000)⟩⟩, ⟨.polynomial 66, [30, 13, 12, 11, 55, 7, 29], ⟨249, true, (189491/500000)⟩⟩, ⟨.polynomial 67, [13, 18, 16, 32, 17, 53, 44], ⟨137, true, (5511/20000)⟩⟩, ⟨.polynomial 50, [12, 52, 17, 33, 26, 53, 31], ⟨247, true, (19583/125000)⟩⟩, ⟨.polynomial 51, [26, 11, 19, 55, 27, 54, 25], ⟨257, true, (33329/200000)⟩⟩, ⟨.polynomial 69, [70, 69, 8], ⟨23, true, (57363/200000)⟩⟩, ⟨.polynomial 21, [71, 7, 61], ⟨29, true, (319429/1000000)⟩⟩, ⟨.polynomial 22, [70, 15, 57], ⟨45, true, (30643/100000)⟩⟩]
def state33 : List Endpoint := [⟨45, true, (30643/100000)⟩, ⟨29, true, (319429/1000000)⟩, ⟨23, true, (57363/200000)⟩, ⟨257, true, (33329/200000)⟩, ⟨247, true, (19583/125000)⟩, ⟨137, true, (5511/20000)⟩, ⟨249, true, (189491/500000)⟩, ⟨246, true, (71623/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 53, [11, 64, 8], ⟨123, true, (40277/125000)⟩⟩, ⟨.polynomial 55, [8, 65, 29], ⟨124, true, (497857/1000000)⟩⟩, ⟨.polynomial 27, [60, 59, 17], ⟨145, true, (63671/200000)⟩⟩, ⟨.polynomial 57, [3, 44], ⟨49, true, (57961/250000)⟩⟩, ⟨.polynomial 28, [6], ⟨234, true, (57363/200000)⟩⟩, ⟨.polynomial 29, [2], ⟨134, false, (136329/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [60, 17, 78, 79, 19, 4, 68], ⟨146, true, (32777/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [61, 18, 79, 80, 77, 29, 67], ⟨156, true, (234353/1000000)⟩⟩]
def state34 : List Endpoint := [⟨156, true, (234353/1000000)⟩, ⟨146, true, (32777/125000)⟩, ⟨134, false, (136329/200000)⟩, ⟨234, true, (57363/200000)⟩, ⟨49, true, (57961/250000)⟩, ⟨145, true, (63671/200000)⟩, ⟨124, true, (497857/1000000)⟩, ⟨123, true, (40277/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [62, 19, 80, 81, 33, 29, 13], ⟨167, true, (200181/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [63, 20, 81, 82, 76, 29, 21], ⟨169, true, (23461/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,5, true⟩, [60, 68, 13, 14, 45, 10], ⟨57, true, (60777/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [61, 69, 14, 15, 33, 8], ⟨157, true, (6677/50000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [60, 4, 76, 77, 7, 49, 74], ⟨346, true, (12157/40000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,4, false⟩, [60, 3, 76, 77, 66, 26, 9], ⟨46, false, (205681/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [60, 72, 73, 52, 54, 27, 84], ⟨17, true, (98943/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [61, 73, 74, 53, 26, 22, 80], ⟨267, true, (102381/1000000)⟩⟩]
def state35 : List Endpoint := [⟨267, true, (102381/1000000)⟩, ⟨17, true, (98943/1000000)⟩, ⟨46, false, (205681/500000)⟩, ⟨346, true, (12157/40000)⟩, ⟨157, true, (6677/50000)⟩, ⟨57, true, (60777/500000)⟩, ⟨169, true, (23461/125000)⟩, ⟨167, true, (200181/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨267, true, (102381/1000000)⟩, ⟨17, true, (98943/1000000)⟩, ⟨46, false, (205681/500000)⟩, ⟨346, true, (12157/40000)⟩, ⟨157, true, (6677/50000)⟩, ⟨57, true, (60777/500000)⟩, ⟨169, true, (23461/125000)⟩, ⟨167, true, (200181/1000000)⟩, ⟨156, true, (234353/1000000)⟩, ⟨146, true, (32777/125000)⟩, ⟨134, false, (136329/200000)⟩, ⟨234, true, (57363/200000)⟩, ⟨123, true, (40277/125000)⟩, ⟨29, true, (319429/1000000)⟩, ⟨23, true, (57363/200000)⟩, ⟨257, true, (33329/200000)⟩, ⟨249, true, (189491/500000)⟩, ⟨246, true, (71623/500000)⟩, ⟨235, true, (320179/1000000)⟩, ⟨25, true, (352767/1000000)⟩, ⟨135, false, (139273/200000)⟩, ⟨345, true, (60727/200000)⟩, ⟨347, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨13, true, (2753/25000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨359, true, (30879/250000)⟩, ⟨157, false, (194791/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 17, 18, 19, 22, 23, 33, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [29, 4, 41, 42, 11, 18, 12], ⟨237, true, (11917/40000)⟩⟩, ⟨.polynomial 35, [56, 6, 43], ⟨45, true, (153777/500000)⟩⟩, ⟨.polynomial 36, [19, 50, 11], ⟨124, true, (249231/500000)⟩⟩, ⟨.polynomial 37, [52, 51, 11], ⟨125, true, (420353/1000000)⟩⟩, ⟨.polynomial 38, [52, 4, 11], ⟨127, true, (197781/500000)⟩⟩, ⟨.polynomial 39, [53, 52, 11], ⟨129, true, (46711/125000)⟩⟩, ⟨.polynomial 1, [48, 47, 10], ⟨145, true, (15977/50000)⟩⟩, ⟨.polynomial 59, [21, 23, 20, 18, 44], ⟨239, true, (290311/1000000)⟩⟩]
def state36 : List Endpoint := [⟨239, true, (290311/1000000)⟩, ⟨145, true, (15977/50000)⟩, ⟨129, true, (46711/125000)⟩, ⟨127, true, (197781/500000)⟩, ⟨125, true, (420353/1000000)⟩, ⟨124, true, (249231/500000)⟩, ⟨45, true, (153777/500000)⟩, ⟨237, true, (11917/40000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 41, [19, 52, 20, 29, 18], ⟨235, true, (322111/1000000)⟩⟩, ⟨.polynomial 71, [28, 51, 7, 24, 43], ⟨57, true, (4873/40000)⟩⟩, ⟨.polynomial 60, [6, 52, 25, 3, 44], ⟨157, true, (133829/1000000)⟩⟩, ⟨.polynomial 43, [7, 50, 26, 51, 39], ⟨259, true, (70063/500000)⟩⟩, ⟨.polynomial 61, [70, 35, 63, 9, 43], ⟨14, true, (56427/500000)⟩⟩, ⟨.polynomial 62, [25, 36, 7, 59, 46], ⟨139, true, (254471/1000000)⟩⟩, ⟨.polynomial 63, [71, 17, 70, 31, 16], ⟨236, true, (20219/200000)⟩⟩, ⟨.polynomial 15, [26, 67, 61, 72, 12, 71, 50], ⟨46, true, (170459/1000000)⟩⟩]
def state37 : List Endpoint := [⟨46, true, (170459/1000000)⟩, ⟨236, true, (20219/200000)⟩, ⟨139, true, (254471/1000000)⟩, ⟨14, true, (56427/500000)⟩, ⟨259, true, (70063/500000)⟩, ⟨157, true, (133829/1000000)⟩, ⟨57, true, (4873/40000)⟩, ⟨235, true, (322111/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 64, [39, 73, 10, 0, 32, 68, 49], ⟨69, true, (67053/500000)⟩⟩, ⟨.polynomial 65, [41, 34, 69, 28, 73, 14, 54], ⟨136, true, (64351/500000)⟩⟩, ⟨.polynomial 17, [39, 66, 11, 3, 64, 67, 38], ⟨246, true, (143621/1000000)⟩⟩, ⟨.polynomial 66, [40, 13, 12, 11, 65, 7, 39], ⟨249, true, (95389/250000)⟩⟩, ⟨.polynomial 67, [13, 19, 16, 42, 17, 63, 54], ⟨137, true, (276817/1000000)⟩⟩, ⟨.polynomial 50, [12, 62, 17, 43, 33, 63, 41], ⟨247, true, (157059/1000000)⟩⟩, ⟨.polynomial 51, [33, 11, 19, 65, 34, 64, 32], ⟨257, true, (168279/1000000)⟩⟩, ⟨.polynomial 69, [80, 79, 8], ⟨23, true, (57419/200000)⟩⟩]
def state38 : List Endpoint := [⟨23, true, (57419/200000)⟩, ⟨257, true, (168279/1000000)⟩, ⟨247, true, (157059/1000000)⟩, ⟨137, true, (276817/1000000)⟩, ⟨249, true, (95389/250000)⟩, ⟨246, true, (143621/1000000)⟩, ⟨136, true, (64351/500000)⟩, ⟨69, true, (67053/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 21, [81, 7, 71], ⟨29, true, (160053/500000)⟩⟩, ⟨.polynomial 22, [80, 15, 67], ⟨45, true, (12313/40000)⟩⟩, ⟨.polynomial 53, [11, 74, 8], ⟨123, true, (322797/1000000)⟩⟩, ⟨.polynomial 55, [8, 75, 36], ⟨124, true, (498837/1000000)⟩⟩, ⟨.polynomial 27, [70, 69, 17], ⟨145, true, (319829/1000000)⟩⟩, ⟨.polynomial 57, [3, 54], ⟨49, true, (232899/1000000)⟩⟩, ⟨.polynomial 28, [6], ⟨234, true, (57419/200000)⟩⟩, ⟨.polynomial 29, [2], ⟨134, false, (680171/1000000)⟩⟩]
def state39 : List Endpoint := [⟨134, false, (680171/1000000)⟩, ⟨234, true, (57419/200000)⟩, ⟨49, true, (232899/1000000)⟩, ⟨145, true, (319829/1000000)⟩, ⟨124, true, (498837/1000000)⟩, ⟨123, true, (322797/1000000)⟩, ⟨45, true, (12313/40000)⟩, ⟨29, true, (160053/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [70, 17, 88, 89, 19, 4, 78], ⟨146, true, (262533/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [71, 18, 89, 90, 87, 29, 77], ⟨156, true, (117179/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [72, 19, 90, 91, 35, 29, 13], ⟨167, true, (200759/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [73, 20, 91, 92, 86, 29, 21], ⟨169, true, (93939/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,5, true⟩, [70, 78, 13, 14, 55, 10], ⟨57, true, (6131/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [71, 79, 14, 15, 33, 8], ⟨157, true, (134657/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [70, 4, 86, 87, 7, 59, 84], ⟨346, true, (304143/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,4, false⟩, [70, 3, 86, 87, 76, 26, 9], ⟨46, false, (411161/1000000)⟩⟩]
def state40 : List Endpoint := [⟨46, false, (411161/1000000)⟩, ⟨346, true, (304143/1000000)⟩, ⟨157, true, (134657/1000000)⟩, ⟨57, true, (6131/50000)⟩, ⟨169, true, (93939/500000)⟩, ⟨167, true, (200759/1000000)⟩, ⟨156, true, (117179/500000)⟩, ⟨146, true, (262533/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨46, false, (411161/1000000)⟩, ⟨346, true, (304143/1000000)⟩, ⟨157, true, (134657/1000000)⟩, ⟨57, true, (6131/50000)⟩, ⟨169, true, (93939/500000)⟩, ⟨167, true, (200759/1000000)⟩, ⟨156, true, (117179/500000)⟩, ⟨146, true, (262533/1000000)⟩, ⟨134, false, (680171/1000000)⟩, ⟨234, true, (57419/200000)⟩, ⟨123, true, (322797/1000000)⟩, ⟨29, true, (160053/500000)⟩, ⟨23, true, (57419/200000)⟩, ⟨257, true, (168279/1000000)⟩, ⟨249, true, (95389/250000)⟩, ⟨246, true, (143621/1000000)⟩, ⟨236, true, (20219/200000)⟩, ⟨14, true, (56427/500000)⟩, ⟨235, true, (322111/1000000)⟩, ⟨25, true, (352767/1000000)⟩, ⟨135, false, (139273/200000)⟩, ⟨345, true, (60727/200000)⟩, ⟨347, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨13, true, (2753/25000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨359, true, (30879/250000)⟩, ⟨157, false, (194791/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 15, 16, 17, 20, 21, 25, 27, 31, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [30, 42, 43, 22, 24, 17, 54], ⟨17, true, (49487/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [31, 43, 44, 23, 17, 16, 50], ⟨267, true, (102487/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [31, 4, 43, 44, 11, 20, 12], ⟨237, true, (298521/1000000)⟩⟩, ⟨.polynomial 35, [58, 6, 45], ⟨45, true, (15431/50000)⟩⟩, ⟨.polynomial 36, [19, 52, 11], ⟨124, true, (249577/500000)⟩⟩, ⟨.polynomial 37, [54, 53, 11], ⟨125, true, (210179/500000)⟩⟩, ⟨.polynomial 38, [54, 4, 11], ⟨127, true, (198123/500000)⟩⟩, ⟨.polynomial 39, [55, 54, 11], ⟨129, true, (186939/500000)⟩⟩]
def state41 : List Endpoint := [⟨129, true, (186939/500000)⟩, ⟨127, true, (198123/500000)⟩, ⟨125, true, (210179/500000)⟩, ⟨124, true, (249577/500000)⟩, ⟨45, true, (15431/50000)⟩, ⟨237, true, (298521/1000000)⟩, ⟨267, true, (102487/1000000)⟩, ⟨17, true, (49487/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 1, [50, 49, 10], ⟨145, true, (320657/1000000)⟩⟩, ⟨.polynomial 59, [21, 23, 20, 18, 46], ⟨239, true, (291947/1000000)⟩⟩, ⟨.polynomial 41, [19, 54, 20, 31, 18], ⟨235, true, (323243/1000000)⟩⟩, ⟨.polynomial 71, [30, 53, 7, 24, 45], ⟨57, true, (122813/1000000)⟩⟩, ⟨.polynomial 60, [6, 54, 25, 3, 46], ⟨157, true, (134859/1000000)⟩⟩, ⟨.polynomial 43, [7, 52, 26, 53, 41], ⟨259, true, (140517/1000000)⟩⟩, ⟨.polynomial 61, [72, 37, 65, 9, 45], ⟨14, true, (56483/500000)⟩⟩, ⟨.polynomial 62, [25, 38, 7, 61, 48], ⟨139, true, (31837/125000)⟩⟩]
def state42 : List Endpoint := [⟨139, true, (31837/125000)⟩, ⟨14, true, (56483/500000)⟩, ⟨259, true, (140517/1000000)⟩, ⟨157, true, (134859/1000000)⟩, ⟨57, true, (122813/1000000)⟩, ⟨235, true, (323243/1000000)⟩, ⟨239, true, (291947/1000000)⟩, ⟨145, true, (320657/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 63, [73, 17, 72, 31, 16], ⟨236, true, (101279/1000000)⟩⟩, ⟨.polynomial 15, [26, 69, 63, 74, 12, 73, 52], ⟨46, true, (42649/250000)⟩⟩, ⟨.polynomial 64, [41, 75, 10, 0, 32, 70, 51], ⟨69, true, (5379/40000)⟩⟩, ⟨.polynomial 65, [43, 34, 71, 28, 75, 14, 56], ⟨136, true, (128893/1000000)⟩⟩, ⟨.polynomial 17, [41, 68, 11, 3, 66, 69, 40], ⟨246, true, (35967/250000)⟩⟩, ⟨.polynomial 66, [42, 13, 12, 11, 67, 7, 41], ⟨249, true, (47887/125000)⟩⟩, ⟨.polynomial 67, [13, 19, 16, 44, 17, 65, 56], ⟨137, true, (27767/100000)⟩⟩, ⟨.polynomial 50, [12, 64, 17, 45, 33, 65, 43], ⟨247, true, (19661/125000)⟩⟩]
def state43 : List Endpoint := [⟨247, true, (19661/125000)⟩, ⟨137, true, (27767/100000)⟩, ⟨249, true, (47887/125000)⟩, ⟨246, true, (35967/250000)⟩, ⟨136, true, (128893/1000000)⟩, ⟨69, true, (5379/40000)⟩, ⟨46, true, (42649/250000)⟩, ⟨236, true, (101279/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 51, [33, 11, 19, 67, 34, 66, 32], ⟨257, true, (42327/250000)⟩⟩, ⟨.polynomial 69, [82, 81, 8], ⟨23, true, (287279/1000000)⟩⟩, ⟨.polynomial 21, [83, 7, 73], ⟨29, true, (12819/40000)⟩⟩, ⟨.polynomial 22, [82, 15, 69], ⟨45, true, (308813/1000000)⟩⟩, ⟨.polynomial 53, [11, 76, 8], ⟨123, true, (80793/250000)⟩⟩, ⟨.polynomial 55, [8, 77, 36], ⟨124, true, (499401/1000000)⟩⟩, ⟨.polynomial 27, [72, 71, 17], ⟨145, true, (320859/1000000)⟩⟩, ⟨.polynomial 57, [3, 56], ⟨49, true, (233647/1000000)⟩⟩]
def state44 : List Endpoint := [⟨49, true, (233647/1000000)⟩, ⟨145, true, (320859/1000000)⟩, ⟨124, true, (499401/1000000)⟩, ⟨123, true, (80793/250000)⟩, ⟨45, true, (308813/1000000)⟩, ⟨29, true, (12819/40000)⟩, ⟨23, true, (287279/1000000)⟩, ⟨257, true, (42327/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 28, [6], ⟨234, true, (287279/1000000)⟩⟩, ⟨.polynomial 29, [2], ⟨134, false, (679141/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,4, true⟩, [72, 17, 90, 91, 71, 1], ⟨246, false, (332237/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,5, true⟩, [73, 18, 91, 92, 71, 24], ⟨256, false, (8113/25000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [74, 19, 92, 93, 21, 6, 82], ⟨146, true, (131359/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [75, 20, 93, 94, 91, 31, 81], ⟨156, true, (234359/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [76, 21, 94, 95, 37, 31, 15], ⟨167, true, (100553/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [77, 22, 95, 96, 90, 31, 23], ⟨169, true, (187967/1000000)⟩⟩]
def state45 : List Endpoint := [⟨169, true, (187967/1000000)⟩, ⟨167, true, (100553/500000)⟩, ⟨156, true, (234359/1000000)⟩, ⟨146, true, (131359/500000)⟩, ⟨256, false, (8113/25000)⟩, ⟨246, false, (332237/1000000)⟩, ⟨134, false, (679141/1000000)⟩, ⟨234, true, (287279/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨169, true, (187967/1000000)⟩, ⟨167, true, (100553/500000)⟩, ⟨156, true, (234359/1000000)⟩, ⟨146, true, (131359/500000)⟩, ⟨256, false, (8113/25000)⟩, ⟨246, false, (332237/1000000)⟩, ⟨134, false, (679141/1000000)⟩, ⟨234, true, (287279/1000000)⟩, ⟨49, true, (233647/1000000)⟩, ⟨145, true, (320859/1000000)⟩, ⟨123, true, (80793/250000)⟩, ⟨45, true, (308813/1000000)⟩, ⟨29, true, (12819/40000)⟩, ⟨23, true, (287279/1000000)⟩, ⟨257, true, (42327/250000)⟩, ⟨247, true, (19661/125000)⟩, ⟨249, true, (47887/125000)⟩, ⟨246, true, (35967/250000)⟩, ⟨236, true, (101279/1000000)⟩, ⟨14, true, (56483/500000)⟩, ⟨235, true, (323243/1000000)⟩, ⟨125, true, (210179/500000)⟩, ⟨25, true, (352767/1000000)⟩, ⟨135, false, (139273/200000)⟩, ⟨345, true, (60727/200000)⟩, ⟨347, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨13, true, (2753/25000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨359, true, (30879/250000)⟩, ⟨157, false, (194791/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 23, 25, 29, 34, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,5, true⟩, [37, 45, 14, 15, 22, 11], ⟨57, true, (123321/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [38, 46, 15, 16, 22, 10], ⟨157, true, (135387/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [37, 4, 53, 54, 9, 26, 51], ⟨346, true, (152143/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,4, false⟩, [37, 3, 53, 54, 43, 22, 11], ⟨46, false, (205511/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [37, 49, 50, 29, 31, 23, 61], ⟨17, true, (6187/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [38, 50, 51, 30, 23, 22, 57], ⟨267, true, (25639/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [38, 4, 50, 51, 13, 26, 16], ⟨237, true, (298889/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [39, 5, 51, 52, 12, 11, 58], ⟨267, false, (262283/1000000)⟩⟩]
def state46 : List Endpoint := [⟨267, false, (262283/1000000)⟩, ⟨237, true, (298889/1000000)⟩, ⟨267, true, (25639/250000)⟩, ⟨17, true, (6187/62500)⟩, ⟨46, false, (205511/500000)⟩, ⟨346, true, (152143/500000)⟩, ⟨157, true, (135387/1000000)⟩, ⟨57, true, (123321/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 35, [66, 7, 53], ⟨45, true, (309321/1000000)⟩⟩, ⟨.polynomial 36, [26, 60, 12], ⟨124, true, (249793/500000)⟩⟩, ⟨.polynomial 37, [62, 61, 12], ⟨125, true, (420359/1000000)⟩⟩, ⟨.polynomial 38, [62, 5, 12], ⟨127, true, (198331/500000)⟩⟩, ⟨.polynomial 39, [63, 62, 12], ⟨129, true, (373967/1000000)⟩⟩, ⟨.polynomial 1, [58, 57, 11], ⟨145, true, (321387/1000000)⟩⟩, ⟨.polynomial 59, [27, 30, 26, 21, 54], ⟨239, true, (292929/1000000)⟩⟩, ⟨.polynomial 41, [22, 62, 25, 39, 21], ⟨235, true, (20251/62500)⟩⟩]
def state47 : List Endpoint := [⟨235, true, (20251/62500)⟩, ⟨239, true, (292929/1000000)⟩, ⟨145, true, (321387/1000000)⟩, ⟨129, true, (373967/1000000)⟩, ⟨127, true, (198331/500000)⟩, ⟨125, true, (420359/1000000)⟩, ⟨124, true, (249793/500000)⟩, ⟨45, true, (309321/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 71, [38, 61, 7, 30, 53], ⟨57, true, (61723/500000)⟩⟩, ⟨.polynomial 60, [6, 62, 31, 3, 54], ⟨157, true, (135517/1000000)⟩⟩, ⟨.polynomial 43, [7, 60, 32, 61, 49], ⟨259, true, (140763/1000000)⟩⟩, ⟨.polynomial 61, [80, 45, 73, 9, 53], ⟨14, true, (28259/250000)⟩⟩, ⟨.polynomial 62, [30, 46, 7, 69, 56], ⟨139, true, (10193/40000)⟩⟩, ⟨.polynomial 63, [81, 18, 80, 38, 17], ⟨236, true, (101401/1000000)⟩⟩, ⟨.polynomial 65, [49, 39, 77, 29, 81, 12, 62], ⟨136, true, (16127/125000)⟩⟩, ⟨.polynomial 17, [47, 74, 9, 1, 72, 75, 46], ⟨246, true, (14403/100000)⟩⟩]
def state48 : List Endpoint := [⟨246, true, (14403/100000)⟩, ⟨136, true, (16127/125000)⟩, ⟨236, true, (101401/1000000)⟩, ⟨139, true, (10193/40000)⟩, ⟨14, true, (28259/250000)⟩, ⟨259, true, (140763/1000000)⟩, ⟨157, true, (135517/1000000)⟩, ⟨57, true, (61723/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 66, [48, 11, 10, 9, 73, 5, 47], ⟨249, true, (96011/250000)⟩⟩, ⟨.polynomial 67, [11, 18, 14, 50, 15, 71, 62], ⟨137, true, (34777/125000)⟩⟩, ⟨.polynomial 50, [10, 70, 15, 51, 36, 71, 49], ⟨247, true, (78721/500000)⟩⟩, ⟨.polynomial 51, [34, 9, 17, 73, 37, 72, 33], ⟨257, true, (16999/100000)⟩⟩, ⟨.polynomial 69, [88, 87, 6], ⟨23, true, (287401/1000000)⟩⟩, ⟨.polynomial 22, [87, 12, 74], ⟨45, true, (154723/500000)⟩⟩, ⟨.polynomial 53, [8, 81, 7], ⟨123, true, (323417/1000000)⟩⟩, ⟨.polynomial 55, [7, 82, 34], ⟨124, true, (124937/250000)⟩⟩]
def state49 : List Endpoint := [⟨124, true, (124937/250000)⟩, ⟨123, true, (323417/1000000)⟩, ⟨45, true, (154723/500000)⟩, ⟨23, true, (287401/1000000)⟩, ⟨257, true, (16999/100000)⟩, ⟨247, true, (78721/500000)⟩, ⟨137, true, (34777/125000)⟩, ⟨249, true, (96011/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨124, true, (124937/250000)⟩, ⟨123, true, (323417/1000000)⟩, ⟨45, true, (154723/500000)⟩, ⟨23, true, (287401/1000000)⟩, ⟨257, true, (16999/100000)⟩, ⟨247, true, (78721/500000)⟩, ⟨137, true, (34777/125000)⟩, ⟨249, true, (96011/250000)⟩, ⟨246, true, (14403/100000)⟩, ⟨236, true, (101401/1000000)⟩, ⟨139, true, (10193/40000)⟩, ⟨14, true, (28259/250000)⟩, ⟨157, true, (135517/1000000)⟩, ⟨235, true, (20251/62500)⟩, ⟨129, true, (373967/1000000)⟩, ⟨127, true, (198331/500000)⟩, ⟨125, true, (420359/1000000)⟩, ⟨267, false, (262283/1000000)⟩, ⟨17, true, (6187/62500)⟩, ⟨156, true, (234359/1000000)⟩, ⟨25, true, (352767/1000000)⟩, ⟨135, false, (139273/200000)⟩, ⟨345, true, (60727/200000)⟩, ⟨347, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨13, true, (2753/25000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨359, true, (30879/250000)⟩, ⟨157, false, (194791/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 16, 19, 20, 21, 24, 27, 34, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 27, [43, 42, 12], ⟨145, true, (321517/1000000)⟩⟩, ⟨.polynomial 57, [3, 27], ⟨49, true, (117063/500000)⟩⟩, ⟨.polynomial 72, [6, 19], ⟨567, true, (63203/500000)⟩⟩, ⟨.polynomial 28, [6], ⟨234, true, (287401/1000000)⟩⟩, ⟨.polynomial 29, [3], ⟨134, false, (678483/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,4, true⟩, [44, 14, 61, 62, 43, 1], ⟨246, false, (332211/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,5, true⟩, [45, 15, 62, 63, 43, 19], ⟨256, false, (162177/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [46, 16, 63, 64, 18, 7, 54], ⟨146, true, (16427/62500)⟩⟩]
def state50 : List Endpoint := [⟨146, true, (16427/62500)⟩, ⟨256, false, (162177/500000)⟩, ⟨246, false, (332211/1000000)⟩, ⟨134, false, (678483/1000000)⟩, ⟨234, true, (287401/1000000)⟩, ⟨567, true, (63203/500000)⟩, ⟨49, true, (117063/500000)⟩, ⟨145, true, (321517/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [47, 17, 64, 65, 63, 13, 31], ⟨467, true, (56057/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [48, 18, 65, 66, 27, 24, 15], ⟨167, true, (201323/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [49, 19, 66, 67, 62, 24, 20], ⟨169, true, (188013/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,5, true⟩, [46, 54, 15, 16, 31, 13], ⟨57, true, (61891/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [47, 55, 16, 17, 28, 11], ⟨157, true, (67933/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [46, 32, 62, 63, 9, 35, 60], ⟨346, true, (304381/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,4, false⟩, [46, 3, 62, 63, 52, 25, 12], ⟨46, false, (410933/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [46, 58, 59, 38, 24, 23, 65], ⟨267, true, (51301/500000)⟩⟩]
def state51 : List Endpoint := [⟨267, true, (51301/500000)⟩, ⟨46, false, (410933/1000000)⟩, ⟨346, true, (304381/1000000)⟩, ⟨157, true, (67933/500000)⟩, ⟨57, true, (61891/500000)⟩, ⟨169, true, (188013/1000000)⟩, ⟨167, true, (201323/1000000)⟩, ⟨467, true, (56057/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [46, 3, 58, 59, 12, 29, 17], ⟨237, true, (4674/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [47, 4, 59, 60, 11, 10, 66], ⟨267, false, (131119/500000)⟩⟩, ⟨.polynomial 35, [73, 6, 61], ⟨45, true, (154891/500000)⟩⟩, ⟨.polynomial 36, [27, 68, 11], ⟨124, true, (249931/500000)⟩⟩, ⟨.polynomial 38, [69, 4, 10], ⟨127, true, (15877/40000)⟩⟩, ⟨.polynomial 39, [70, 69, 10], ⟨129, true, (374013/1000000)⟩⟩, ⟨.polynomial 1, [65, 64, 9], ⟨145, true, (160933/500000)⟩⟩, ⟨.polynomial 73, [66, 14, 20], ⟨456, true, (1036/3125)⟩⟩]
def state52 : List Endpoint := [⟨456, true, (1036/3125)⟩, ⟨145, true, (160933/500000)⟩, ⟨129, true, (374013/1000000)⟩, ⟨127, true, (15877/40000)⟩, ⟨124, true, (249931/500000)⟩, ⟨45, true, (154891/500000)⟩, ⟨267, false, (131119/500000)⟩, ⟨237, true, (4674/15625)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 41, [20, 69, 25, 46, 19], ⟨235, true, (81129/250000)⟩⟩, ⟨.polynomial 71, [45, 68, 6, 29, 60], ⟨57, true, (24773/200000)⟩⟩, ⟨.polynomial 60, [42, 69, 30, 3, 61], ⟨157, true, (8497/62500)⟩⟩, ⟨.polynomial 43, [43, 67, 31, 68, 56], ⟨259, true, (70463/500000)⟩⟩, ⟨.polynomial 63, [85, 14, 84, 36, 13], ⟨236, true, (101481/1000000)⟩⟩, ⟨.polynomial 15, [25, 82, 76, 86, 9, 85, 65], ⟨46, true, (170739/1000000)⟩⟩, ⟨.polynomial 74, [36, 87, 9, 86, 13, 83, 66], ⟨67, true, (68643/500000)⟩⟩, ⟨.polynomial 64, [55, 88, 9, 1, 38, 84, 65], ⟨69, true, (67413/500000)⟩⟩]
def state53 : List Endpoint := [⟨69, true, (67413/500000)⟩, ⟨67, true, (68643/500000)⟩, ⟨46, true, (170739/1000000)⟩, ⟨236, true, (101481/1000000)⟩, ⟨259, true, (70463/500000)⟩, ⟨157, true, (8497/62500)⟩, ⟨57, true, (24773/200000)⟩, ⟨235, true, (81129/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨69, true, (67413/500000)⟩, ⟨67, true, (68643/500000)⟩, ⟨236, true, (101481/1000000)⟩, ⟨259, true, (70463/500000)⟩, ⟨157, true, (8497/62500)⟩, ⟨57, true, (24773/200000)⟩, ⟨235, true, (81129/250000)⟩, ⟨456, true, (1036/3125)⟩, ⟨145, true, (160933/500000)⟩, ⟨129, true, (374013/1000000)⟩, ⟨124, true, (249931/500000)⟩, ⟨267, false, (131119/500000)⟩, ⟨267, true, (51301/500000)⟩, ⟨134, false, (678483/1000000)⟩, ⟨234, true, (287401/1000000)⟩, ⟨123, true, (323417/1000000)⟩, ⟨246, true, (14403/100000)⟩, ⟨125, true, (420359/1000000)⟩, ⟨156, true, (234359/1000000)⟩, ⟨135, false, (139273/200000)⟩, ⟨345, true, (60727/200000)⟩, ⟨347, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨13, true, (2753/25000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨359, true, (30879/250000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 27, 28, 33, 40, 48, 51, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 65, 67, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 65, [23, 16, 44, 14, 47, 10, 31], ⟨136, true, (25819/200000)⟩⟩, ⟨.polynomial 17, [21, 42, 9, 3, 40, 43, 20], ⟨246, true, (144137/1000000)⟩⟩, ⟨.polynomial 50, [8, 37, 19, 23, 17, 38, 21], ⟨247, true, (157541/1000000)⟩⟩, ⟨.polynomial 51, [17, 7, 13, 40, 18, 39, 16], ⟨257, true, (34087/200000)⟩⟩, ⟨.polynomial 69, [52, 51, 6], ⟨23, true, (287481/1000000)⟩⟩, ⟨.polynomial 75, [53, 6, 17], ⟨27, true, (41611/125000)⟩⟩, ⟨.polynomial 21, [54, 6, 46], ⟨29, true, (160413/500000)⟩⟩, ⟨.polynomial 22, [53, 12, 43], ⟨45, true, (61973/200000)⟩⟩]
def state54 : List Endpoint := [⟨45, true, (61973/200000)⟩, ⟨29, true, (160413/500000)⟩, ⟨27, true, (41611/125000)⟩, ⟨23, true, (287481/1000000)⟩, ⟨257, true, (34087/200000)⟩, ⟨247, true, (157541/1000000)⟩, ⟨246, true, (144137/1000000)⟩, ⟨136, true, (25819/200000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 53, [10, 49, 7], ⟨123, true, (40447/125000)⟩⟩, ⟨.polynomial 54, [6, 5, 45], ⟨245, true, (26311/62500)⟩⟩, ⟨.polynomial 27, [46, 45, 14], ⟨145, true, (10061/31250)⟩⟩, ⟨.polynomial 57, [3, 35], ⟨49, true, (234443/1000000)⟩⟩, ⟨.polynomial 76, [2, 37], ⟨258, true, (318509/1000000)⟩⟩, ⟨.polynomial 72, [9, 24], ⟨567, true, (25349/200000)⟩⟩, ⟨.polynomial 28, [9], ⟨234, true, (287481/1000000)⟩⟩, ⟨.polynomial 29, [4], ⟨134, false, (21189/31250)⟩⟩]
def state55 : List Endpoint := [⟨134, false, (21189/31250)⟩, ⟨234, true, (287481/1000000)⟩, ⟨567, true, (25349/200000)⟩, ⟨258, true, (318509/1000000)⟩, ⟨49, true, (234443/1000000)⟩, ⟨145, true, (10061/31250)⟩, ⟨245, true, (26311/62500)⟩, ⟨123, true, (40447/125000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 5,9, false⟩, [48, 18, 63, 64, 61, 19, 42], ⟨569, true, (13729/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [47, 53, 13, 14, 34, 6], ⟨157, true, (136181/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [47, 36, 59, 60, 3, 38, 57], ⟨346, true, (304443/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [47, 55, 56, 40, 21, 17, 61], ⟨267, true, (12829/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [47, 2, 55, 56, 5, 26, 11], ⟨237, true, (299297/1000000)⟩⟩]
def state56 : List Endpoint := [⟨237, true, (299297/1000000)⟩, ⟨267, true, (12829/125000)⟩, ⟨346, true, (304443/1000000)⟩, ⟨157, true, (136181/1000000)⟩, ⟨569, true, (13729/125000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-287481/1000000),[])]
def factor1 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-160413/500000),[])]
def factor2 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-234443/1000000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-318509/1000000),[])]
def factor7 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-420359/1000000),[])]
def factor8 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-374013/1000000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [((139273/200000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor11 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((21189/31250),[])]
def factor12 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((139273/200000),[])]
def factor13 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-1/5),[])]
def factor14 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-101481/1000000),[])]
def factor16 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((2089/3125),[]), (1,[3, 6])]
def factor17 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-13729/125000),[])]
def factor18 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-25819/200000),[])]
def factor20 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-41611/125000),[])]
def factor21 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-299297/1000000),[])]
def factor22 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-304443/1000000),[])]
def factor24 : Polynomial := [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7]), ((-12829/125000),[])]
def factor25 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-25349/200000),[])]
def factor26 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[3]), (-1,[0]), ((-21/250),[])]
def factor35 : Polynomial := [(1,[6]), (-1,[1])]
def factor36 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor37 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation38
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation38
def factor38 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation39
def rel : Relation := Relation.quad (3,8,4,5) [7] false
end CoordinateRelation39
def factor39 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
namespace CoordinateRelation40
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation40
def factor40 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state56, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (287481/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((287481/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (160413/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((160413/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (234443/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((234443/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨258, true, (318509/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((318509/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨125, true, (420359/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((420359/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (374013/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((374013/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (60727/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((60727/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (21189/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((21189/31250):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (139273/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((139273/200000):ℚ):ℝ) at he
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
  · have he := hb (⟨236, true, (101481/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((101481/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨456, true, (1036/3125)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((1036/3125):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (13729/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((13729/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨27, true, (41611/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((41611/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (299297/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((299297/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (304443/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((304443/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (12829/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)
    change (((12829/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (25349/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((25349/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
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
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_bounds.overlap_rational.1
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.order.1
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation38.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation38.rel.index facts true).getD [] = (CoordinateRelation38.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation38.rel.terms) hs (by decide +kernel) hr
    unfold factor38
    norm_num [CoordinateRelation38.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation39.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation39.rel.index facts true).getD [] = (CoordinateRelation39.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation39.rel.terms) hs (by decide +kernel) hr
    unfold factor39
    norm_num [CoordinateRelation39.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation40.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation40.rel.index facts true).getD [] = (CoordinateRelation40.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation40.rel.terms) hs (by decide +kernel) hr
    unfold factor40
    norm_num [CoordinateRelation40.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((190893/500000),(99427/200000)), ((28643/100000),(63589/200000)), ((747501/1000000),(784143/1000000)), ((78293/125000),(635057/1000000)), ((162641/250000),(133219/200000)), ((134399/200000),(681239/1000000)), ((28643/100000),(63589/200000)), ((147807/1000000),(75409/250000)), ((715629/1000000),(220/251)), ((542617/1000000),(192217/250000)), ((956433/1000000),1), ((79063/500000),(280297/1000000)), ((372227/1000000),(2437/6250)), ((991287/1000000),1)]

def box0 : Box := [((190893/500000),(31657/55000)), ((187989/1000000),(377033/1000000)), ((622967/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((19639/31250),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((229811/1000000),(31657/55000)), ((324991/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(190893/500000)⟩, ⟨0,1,false,(377033/1000000)⟩, ⟨0,2,true,(622967/1000000)⟩, ⟨1,12,true,(229811/1000000)⟩, ⟨2,1,true,(187989/1000000)⟩, ⟨2,5,true,(19639/31250)⟩, ⟨3,13,true,(313013/500000)⟩, ⟨4,13,true,(324991/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((190893/500000),(31657/55000)), ((187989/1000000),(377033/1000000)), ((622967/1000000),(174913/200000)), ((23343/55000),(708067/1000000)), ((13327/31250),(159181/200000)), ((19639/31250),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31487/40000),1), ((5403/40000),(31657/55000)), ((372227/1000000),(31657/55000)), ((324991/500000),1)]
def cutGroup1 : List Cut := [⟨5,11,true,(5403/40000)⟩, ⟨6,10,true,(538433/1000000)⟩, ⟨7,4,true,(13327/31250)⟩, ⟨8,12,true,(372227/1000000)⟩, ⟨9,2,false,(174913/200000)⟩, ⟨9,10,true,(31487/40000)⟩, ⟨10,4,false,(159181/200000)⟩, ⟨11,3,false,(708067/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((190893/500000),(31657/55000)), ((187989/1000000),(377033/1000000)), ((622967/1000000),(174913/200000)), ((23343/55000),(708067/1000000)), ((9727/15625),(9247/12500)), ((19639/31250),(373481/500000)), ((31/251),(605431/1000000)), ((147807/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31487/40000),1), ((5403/40000),(31657/55000)), ((372227/1000000),(489459/1000000)), ((941119/1000000),1)]
def cutGroup2 : List Cut := [⟨12,4,false,(9247/12500)⟩, ⟨13,13,true,(177753/250000)⟩, ⟨14,4,true,(9727/15625)⟩, ⟨14,5,false,(373481/500000)⟩, ⟨14,12,false,(489459/1000000)⟩, ⟨14,13,true,(941119/1000000)⟩, ⟨15,7,true,(147807/1000000)⟩, ⟨16,6,false,(605431/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((190893/500000),(31657/55000)), ((187989/1000000),(377033/1000000)), ((622967/1000000),(174913/200000)), ((23343/55000),(708067/1000000)), ((9727/15625),(9247/12500)), ((19639/31250),(373481/500000)), ((254671/1000000),(102449/200000)), ((147807/1000000),(381839/1000000)), ((190619/500000),(220/251)), ((217963/500000),(192217/250000)), ((31487/40000),1), ((5403/40000),(31657/55000)), ((372227/1000000),(489459/1000000)), ((941119/1000000),1)]
def cutGroup3 : List Cut := [⟨17,7,false,(140233/200000)⟩, ⟨18,6,true,(254671/1000000)⟩, ⟨19,6,false,(264341/500000)⟩, ⟨19,7,false,(381839/1000000)⟩, ⟨20,8,true,(190619/500000)⟩, ⟨21,9,true,(217963/500000)⟩, ⟨22,9,false,(192217/250000)⟩, ⟨23,6,false,(102449/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((190893/500000),(31657/55000)), ((28643/100000),(377033/1000000)), ((622967/1000000),(174913/200000)), ((23343/55000),(708067/1000000)), ((9727/15625),(9247/12500)), ((19639/31250),(373481/500000)), ((254671/1000000),(63589/200000)), ((147807/1000000),(75409/250000)), ((715629/1000000),(220/251)), ((542617/1000000),(192217/250000)), ((31487/40000),1), ((5403/40000),(31657/55000)), ((372227/1000000),(489459/1000000)), ((941119/1000000),1)]
def cutGroup4 : List Cut := [⟨24,8,true,(399429/1000000)⟩, ⟨25,8,true,(122973/250000)⟩, ⟨26,9,true,(542617/1000000)⟩, ⟨27,6,false,(97681/200000)⟩, ⟨27,7,false,(75409/250000)⟩, ⟨28,1,true,(28643/100000)⟩, ⟨28,6,false,(63589/200000)⟩, ⟨29,8,true,(715629/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((190893/500000),(5003/10000)), ((28643/100000),(63589/200000)), ((622967/1000000),(830891/1000000)), ((232893/500000),(708067/1000000)), ((9727/15625),(9247/12500)), ((19639/31250),(373481/500000)), ((28643/100000),(63589/200000)), ((147807/1000000),(75409/250000)), ((715629/1000000),(220/251)), ((542617/1000000),(192217/250000)), ((31487/40000),1), ((79063/500000),(92281/200000)), ((372227/1000000),(489459/1000000)), ((941119/1000000),1)]
def cutGroup5 : List Cut := [⟨30,11,true,(79063/500000)⟩, ⟨31,2,false,(830891/1000000)⟩, ⟨31,11,false,(92281/200000)⟩, ⟨32,0,false,(556957/1000000)⟩, ⟨33,0,false,(5003/10000)⟩, ⟨34,3,true,(232893/500000)⟩, ⟨35,1,false,(63589/200000)⟩, ⟨35,6,true,(28643/100000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((190893/500000),(99427/200000)), ((28643/100000),(63589/200000)), ((747501/1000000),(784143/1000000)), ((78293/125000),(708067/1000000)), ((9727/15625),(133219/200000)), ((134399/200000),(373481/500000)), ((28643/100000),(63589/200000)), ((147807/1000000),(75409/250000)), ((715629/1000000),(220/251)), ((542617/1000000),(192217/250000)), ((956433/1000000),1), ((79063/500000),(92281/200000)), ((372227/1000000),(489459/1000000)), ((941119/1000000),1)]
def cutGroup6 : List Cut := [⟨36,3,true,(260661/500000)⟩, ⟨37,0,false,(99427/200000)⟩, ⟨38,2,true,(747501/1000000)⟩, ⟨38,5,true,(134399/200000)⟩, ⟨39,2,false,(784143/1000000)⟩, ⟨39,3,true,(78293/125000)⟩, ⟨39,4,false,(133219/200000)⟩, ⟨39,10,true,(956433/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨39,11,false,(280297/1000000)⟩, ⟨40,3,false,(635057/1000000)⟩, ⟨40,4,true,(162641/250000)⟩, ⟨40,5,false,(681239/1000000)⟩, ⟨40,12,false,(2437/6250)⟩, ⟨40,13,true,(991287/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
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

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state56, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor0.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor0 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hEHQ hACP hBHP hBPS hCFQ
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
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  exact coordinate_false p hs hstate56

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmmmmm
