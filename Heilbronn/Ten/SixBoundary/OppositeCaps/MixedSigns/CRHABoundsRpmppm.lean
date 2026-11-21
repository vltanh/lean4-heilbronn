module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CRHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the HA/CR route BoundsRpmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.BoundsRpmppm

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

open MixedSigns.CR_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (7,9,8) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (7,5,8) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (5,7,2) false, Bracket.fact (5,7,0) false, Bracket.fact (6,4,2) false, Bracket.fact (6,4,0) false, Bracket.fact (6,8,5) true, Bracket.fact (4,6,1) false, Bracket.fact (7,2,1) false, Bracket.fact (1,7,4) true, Bracket.fact (3,6,5) false, Bracket.fact (2,6,5) false, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (6,4,2) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (1,7,4) true) :: (Bracket.fact (3,6,5) false) :: (Bracket.fact (2,6,5) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .hull 5, .central false, .hull 3, false, false⟩, ⟨4, .central true, .hull 3, .hull 4, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 3, .hull 4, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (7,5,8) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (5,7,2) false) :: (Bracket.fact (5,7,0) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 5, .central true, .hull 4, false, false⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .central true, .hull 2, .hull 4, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht8 (by rfl)
  let tb20 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,8) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,8) false) :: tb16
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨138, false, (69/100)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨247, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (105001787101/607420000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-105001787101/607420000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(-1,[35, 16]), (-1,[13, 56]), (1,[36, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(1,[13, 156]), (-1,[15, 136]), (-1,[16, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 9 3 4 1 6
def clause : Clause := [[(-1,[134, 69]), (1,[146, 39]), (-1,[136, 49]), (-1,[346, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 3 4 0 1 7 8
def clause : Clause := [[(-1,[17, 348]), (1,[178, 34]), (-1,[78, 134]), (-1,[18, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (1,[469, 13]), (-1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C15

namespace C16
def terms : SignedPoly := earSupportTerms (9,5,4,3,0) false (1399489/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C16

namespace C17
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (3,6,8) 7
def clause : Clause := [[(1,[368]), (-1,[367]), (-1,[678]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (1,[124, 36]), (-1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(1,[34, 178]), (-1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    signed_clause hs C15.terms (by simpa [C15.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    ear_support_clause hs 9 5 4 3 0 false (38/125) (351/1000) (66/125) (1399489/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (9,5,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,3) false (351/1000) (31/251) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (5,4,3) false (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 4 3 true
              [(-1,[]), (-1,[2, 3]), (1,[3, 4]), (1,[2])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,3,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,3,0) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [5, 43, 41], ⟨156, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [50, 42, 49, 44, 6], ⟨36, true, (99119/1000000)⟩⟩, ⟨.polynomial 2, [51, 22, 44, 33, 9], ⟨359, true, (107143/1000000)⟩⟩, ⟨.polynomial 3, [47, 26, 44, 28, 13], ⟨156, true, (99119/1000000)⟩⟩, ⟨.polynomial 4, [29, 16, 27, 20, 3], ⟨139, true, (1269/12500)⟩⟩, ⟨.polynomial 5, [28, 47, 17, 54, 0, 48, 10], ⟨369, true, (7089/62500)⟩⟩, ⟨.polynomial 6, [36, 42, 29, 51, 35, 44, 14], ⟨146, true, (54427/500000)⟩⟩, ⟨.polynomial 7, [47, 34, 42, 37, 46, 35, 18], ⟨178, true, (54427/500000)⟩⟩]
def state0 : List Endpoint := [⟨178, true, (54427/500000)⟩, ⟨146, true, (54427/500000)⟩, ⟨369, true, (7089/62500)⟩, ⟨139, true, (1269/12500)⟩, ⟨156, true, (99119/1000000)⟩, ⟨359, true, (107143/1000000)⟩, ⟨36, true, (99119/1000000)⟩, ⟨156, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [54, 3, 44, 38, 53, 31, 18], ⟨469, true, (7089/62500)⟩⟩, ⟨.polynomial 9, [52, 4, 45, 34, 51, 32, 19], ⟨569, true, (7089/62500)⟩⟩, ⟨.polynomial 10, [8, 46, 4], ⟨39, true, (305543/1000000)⟩⟩, ⟨.polynomial 11, [57, 52, 4], ⟨14, true, (147427/500000)⟩⟩, ⟨.polynomial 12, [58, 48, 3], ⟨49, true, (9357/31250)⟩⟩, ⟨.polynomial 13, [56, 54, 9], ⟨15, true, (285119/1000000)⟩⟩, ⟨.polynomial 14, [57, 50, 4], ⟨59, true, (9357/31250)⟩⟩, ⟨.polynomial 15, [49], ⟨123, true, (279/1000)⟩⟩]
def state1 : List Endpoint := [⟨123, true, (279/1000)⟩, ⟨59, true, (9357/31250)⟩, ⟨15, true, (285119/1000000)⟩, ⟨49, true, (9357/31250)⟩, ⟨14, true, (147427/500000)⟩, ⟨39, true, (305543/1000000)⟩, ⟨569, true, (7089/62500)⟩, ⟨469, true, (7089/62500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [26, 39, 57, 14, 3, 42, 35], ⟨469, true, (133341/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [27, 40, 58, 15, 3, 42], ⟨156, true, (99981/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [28, 41, 59, 16, 3, 15, 34], ⟨569, true, (1551/12500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 0,1, false⟩, [28, 40, 54, 66, 29, 22], ⟨17, false, (308149/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,6, false⟩, [29, 41, 55, 67, 66, 49, 38], ⟨467, true, (123053/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,9, false⟩, [30, 42, 56, 68, 6, 18, 35], ⟨579, true, (64319/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [28, 15, 63, 68, 73, 56, 6], ⟨236, true, (2171/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [28, 5, 64, 66, 58, 38, 15], ⟨678, true, (47617/500000)⟩⟩]
def state2 : List Endpoint := [⟨678, true, (47617/500000)⟩, ⟨236, true, (2171/15625)⟩, ⟨579, true, (64319/500000)⟩, ⟨467, true, (123053/1000000)⟩, ⟨17, false, (308149/500000)⟩, ⟨569, true, (1551/12500)⟩, ⟨156, true, (99981/1000000)⟩, ⟨469, true, (133341/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [28, 5, 60, 67, 73, 13], ⟨36, true, (102859/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 5,1, true⟩, [29, 6, 61, 68, 30, 41], ⟨156, false, (92177/200000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [6, 39, 63, 67, 11, 42, 4], ⟨569, true, (129527/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [29, 55, 59, 60, 77, 2, 73], ⟨67, true, (94389/1000000)⟩⟩, ⟨.polynomial 16, [13, 36], ⟨359, true, (119847/1000000)⟩⟩, ⟨.polynomial 17, [4, 70, 52], ⟨13, true, (288859/1000000)⟩⟩, ⟨.polynomial 18, [76, 66, 13], ⟨49, true, (319341/1000000)⟩⟩, ⟨.polynomial 19, [74, 67, 4], ⟨59, true, (315527/1000000)⟩⟩]
def state3 : List Endpoint := [⟨59, true, (315527/1000000)⟩, ⟨49, true, (319341/1000000)⟩, ⟨13, true, (288859/1000000)⟩, ⟨359, true, (119847/1000000)⟩, ⟨67, true, (94389/1000000)⟩, ⟨569, true, (129527/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨36, true, (102859/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨59, true, (315527/1000000)⟩, ⟨49, true, (319341/1000000)⟩, ⟨13, true, (288859/1000000)⟩, ⟨359, true, (119847/1000000)⟩, ⟨67, true, (94389/1000000)⟩, ⟨569, true, (129527/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨678, true, (47617/500000)⟩, ⟨236, true, (2171/15625)⟩, ⟨467, true, (123053/1000000)⟩, ⟨17, false, (308149/500000)⟩, ⟨123, true, (279/1000)⟩, ⟨14, true, (147427/500000)⟩, ⟨138, false, (69/100)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨247, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 16, 20, 32, 33, 34, 36, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 62, 64, 65, 66, 67, 68, 70, 73, 75, 78, 79, 81, 82] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 20, [37, 31, 9], ⟨346, true, (309053/1000000)⟩⟩, ⟨.polynomial 21, [32, 31, 8], ⟨368, true, (140617/500000)⟩⟩, ⟨.polynomial 22, [36, 0, 35, 34, 15], ⟨356, true, (185521/1000000)⟩⟩, ⟨.polynomial 4, [37, 25, 35, 29, 9], ⟨139, true, (104407/1000000)⟩⟩, ⟨.polynomial 5, [36, 4, 26, 53, 0, 50, 21], ⟨369, true, (59489/500000)⟩⟩, ⟨.polynomial 23, [46, 50, 43, 55, 16, 52, 19], ⟨36, true, (104239/1000000)⟩⟩, ⟨.polynomial 6, [44, 49, 38, 7, 5, 50, 24], ⟨146, true, (58327/500000)⟩⟩, ⟨.polynomial 24, [41, 50, 39, 7, 4, 51, 25], ⟨156, true, (6409/62500)⟩⟩]
def state4 : List Endpoint := [⟨156, true, (6409/62500)⟩, ⟨146, true, (58327/500000)⟩, ⟨36, true, (104239/1000000)⟩, ⟨369, true, (59489/500000)⟩, ⟨139, true, (104407/1000000)⟩, ⟨356, true, (185521/1000000)⟩, ⟨368, true, (140617/500000)⟩, ⟨346, true, (309053/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 25, [46, 50, 20, 38, 10, 35, 29], ⟨178, true, (111703/1000000)⟩⟩, ⟨.polynomial 10, [3, 52, 4], ⟨39, true, (316217/1000000)⟩⟩, ⟨.polynomial 11, [57, 55, 3], ⟨14, true, (151327/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [31, 43, 56, 5, 12, 46, 40], ⟨469, true, (136147/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,6, false⟩, [31, 42, 54, 60, 59, 11, 40], ⟨467, true, (31977/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,9, false⟩, [32, 43, 55, 61, 13, 16, 37], ⟨579, true, (33323/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [31, 6, 59, 60, 56, 39, 5], ⟨678, true, (19127/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [31, 20, 58, 61, 64, 5], ⟨36, true, (104363/1000000)⟩⟩]
def state5 : List Endpoint := [⟨36, true, (104363/1000000)⟩, ⟨678, true, (19127/200000)⟩, ⟨579, true, (33323/250000)⟩, ⟨467, true, (31977/250000)⟩, ⟨469, true, (136147/1000000)⟩, ⟨14, true, (151327/500000)⟩, ⟨39, true, (316217/1000000)⟩, ⟨178, true, (111703/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [26, 39, 20, 61, 16, 42, 2], ⟨569, true, (132659/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [32, 54, 56, 57, 67, 1, 64], ⟨67, true, (94601/1000000)⟩⟩, ⟨.polynomial 16, [18, 36], ⟨359, true, (31573/250000)⟩⟩, ⟨.polynomial 17, [3, 64, 51], ⟨13, true, (290363/1000000)⟩⟩, ⟨.polynomial 26, [4, 63, 15], ⟨39, true, (316341/1000000)⟩⟩, ⟨.polynomial 18, [68, 64, 9], ⟨49, true, (322147/1000000)⟩⟩, ⟨.polynomial 19, [68, 65, 5], ⟨59, true, (318659/1000000)⟩⟩, ⟨.polynomial 20, [60, 54, 10], ⟨346, true, (78477/250000)⟩⟩]
def state6 : List Endpoint := [⟨346, true, (78477/250000)⟩, ⟨59, true, (318659/1000000)⟩, ⟨49, true, (322147/1000000)⟩, ⟨39, true, (316341/1000000)⟩, ⟨13, true, (290363/1000000)⟩, ⟨359, true, (31573/250000)⟩, ⟨67, true, (94601/1000000)⟩, ⟨569, true, (132659/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 21, [55, 54, 9], ⟨368, true, (56327/200000)⟩⟩, ⟨.polynomial 27, [74, 68, 4, 71, 41], ⟨36, true, (104381/1000000)⟩⟩, ⟨.polynomial 22, [60, 1, 59, 58, 39], ⟨356, true, (23221/125000)⟩⟩, ⟨.polynomial 5, [59, 4, 49, 76, 23, 73, 44], ⟨369, true, (5971/50000)⟩⟩, ⟨.polynomial 6, [66, 71, 60, 6, 4, 72, 46], ⟨146, true, (117503/1000000)⟩⟩, ⟨.polynomial 24, [63, 72, 61, 6, 2, 73, 47], ⟨156, true, (51459/500000)⟩⟩, ⟨.polynomial 25, [68, 72, 19, 60, 10, 57, 51], ⟨178, true, (56367/500000)⟩⟩, ⟨.polynomial 10, [5, 74, 3], ⟨39, true, (316801/1000000)⟩⟩]
def state7 : List Endpoint := [⟨39, true, (316801/1000000)⟩, ⟨178, true, (56367/500000)⟩, ⟨156, true, (51459/500000)⟩, ⟨146, true, (117503/1000000)⟩, ⟨369, true, (5971/50000)⟩, ⟨356, true, (23221/125000)⟩, ⟨36, true, (104381/1000000)⟩, ⟨368, true, (56327/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 11, [79, 77, 3], ⟨14, true, (303503/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [53, 65, 78, 7, 11, 68, 62], ⟨469, true, (136543/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,6, false⟩, [53, 64, 76, 82, 81, 10, 62], ⟨467, true, (128693/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,9, false⟩, [54, 65, 77, 83, 12, 16, 59], ⟨579, true, (3371/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [53, 6, 81, 82, 78, 61, 5], ⟨678, true, (4789/50000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [53, 20, 80, 83, 86, 5], ⟨36, true, (52223/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [48, 61, 20, 83, 15, 64, 2], ⟨569, true, (26673/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [54, 76, 78, 79, 89, 1, 86], ⟨67, true, (23653/250000)⟩⟩]
def state8 : List Endpoint := [⟨67, true, (23653/250000)⟩, ⟨569, true, (26673/200000)⟩, ⟨36, true, (52223/500000)⟩, ⟨678, true, (4789/50000)⟩, ⟨579, true, (3371/25000)⟩, ⟨467, true, (128693/1000000)⟩, ⟨469, true, (136543/1000000)⟩, ⟨14, true, (303503/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨67, true, (23653/250000)⟩, ⟨569, true, (26673/200000)⟩, ⟨36, true, (52223/500000)⟩, ⟨678, true, (4789/50000)⟩, ⟨467, true, (128693/1000000)⟩, ⟨469, true, (136543/1000000)⟩, ⟨14, true, (303503/1000000)⟩, ⟨369, true, (5971/50000)⟩, ⟨59, true, (318659/1000000)⟩, ⟨139, true, (104407/1000000)⟩, ⟨236, true, (2171/15625)⟩, ⟨17, false, (308149/500000)⟩, ⟨138, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨247, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 5, 6, 7, 12, 17, 36, 48, 50, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 16, [8, 16], ⟨359, true, (63773/500000)⟩⟩, ⟨.polynomial 17, [3, 44, 31], ⟨13, true, (145223/500000)⟩⟩, ⟨.polynomial 26, [4, 43, 9], ⟨39, true, (158433/500000)⟩⟩, ⟨.polynomial 18, [48, 44, 8], ⟨49, true, (322543/1000000)⟩⟩, ⟨.polynomial 19, [48, 45, 5], ⟨59, true, (63873/200000)⟩⟩, ⟨.polynomial 20, [40, 34, 9], ⟨346, true, (314693/1000000)⟩⟩, ⟨.polynomial 21, [35, 34, 9], ⟨368, true, (14089/50000)⟩⟩, ⟨.polynomial 27, [54, 48, 4, 51, 21], ⟨36, true, (20891/200000)⟩⟩]
def state9 : List Endpoint := [⟨36, true, (20891/200000)⟩, ⟨368, true, (14089/50000)⟩, ⟨346, true, (314693/1000000)⟩, ⟨59, true, (63873/200000)⟩, ⟨49, true, (322543/1000000)⟩, ⟨39, true, (158433/500000)⟩, ⟨13, true, (145223/500000)⟩, ⟨359, true, (63773/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 22, [40, 1, 39, 38, 20], ⟨356, true, (185857/1000000)⟩⟩, ⟨.polynomial 5, [39, 4, 29, 56, 18, 53, 24], ⟨369, true, (119519/1000000)⟩⟩, ⟨.polynomial 6, [46, 51, 40, 6, 4, 52, 26], ⟨146, true, (58817/500000)⟩⟩, ⟨.polynomial 24, [43, 52, 41, 6, 2, 53, 27], ⟨156, true, (51503/500000)⟩⟩, ⟨.polynomial 25, [48, 52, 18, 40, 10, 37, 31], ⟨178, true, (112837/1000000)⟩⟩, ⟨.polynomial 10, [5, 54, 3], ⟨39, true, (158487/500000)⟩⟩, ⟨.polynomial 11, [59, 57, 3], ⟨14, true, (151817/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [33, 45, 58, 7, 11, 48, 42], ⟨469, true, (136599/1000000)⟩⟩]
def state10 : List Endpoint := [⟨469, true, (136599/1000000)⟩, ⟨14, true, (151817/500000)⟩, ⟨39, true, (158487/500000)⟩, ⟨178, true, (112837/1000000)⟩, ⟨156, true, (51503/500000)⟩, ⟨146, true, (58817/500000)⟩, ⟨369, true, (119519/1000000)⟩, ⟨356, true, (185857/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,3,8), 7, 4,6, false⟩, [33, 44, 56, 62, 61, 10, 42], ⟨467, true, (6441/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,9, false⟩, [34, 45, 57, 63, 12, 16, 39], ⟨579, true, (33789/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [33, 6, 61, 62, 58, 41, 5], ⟨678, true, (19159/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [33, 20, 60, 63, 66, 5], ⟨36, true, (10447/100000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [31, 41, 20, 63, 15, 44, 2], ⟨569, true, (1669/12500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [34, 56, 58, 59, 69, 1, 66], ⟨67, true, (11827/125000)⟩⟩, ⟨.polynomial 16, [17, 38], ⟨359, true, (127829/1000000)⟩⟩, ⟨.polynomial 17, [3, 66, 53], ⟨13, true, (29047/100000)⟩⟩]
def state11 : List Endpoint := [⟨13, true, (29047/100000)⟩, ⟨359, true, (127829/1000000)⟩, ⟨67, true, (11827/125000)⟩, ⟨569, true, (1669/12500)⟩, ⟨36, true, (10447/100000)⟩, ⟨678, true, (19159/200000)⟩, ⟨579, true, (33789/250000)⟩, ⟨467, true, (6441/50000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 26, [4, 65, 14], ⟨39, true, (316989/1000000)⟩⟩, ⟨.polynomial 18, [70, 66, 9], ⟨49, true, (322599/1000000)⟩⟩, ⟨.polynomial 19, [70, 67, 5], ⟨59, true, (1997/6250)⟩⟩, ⟨.polynomial 20, [62, 56, 10], ⟨346, true, (15741/50000)⟩⟩, ⟨.polynomial 21, [57, 56, 9], ⟨368, true, (56359/200000)⟩⟩, ⟨.polynomial 27, [76, 70, 4, 73, 43], ⟨36, true, (13059/125000)⟩⟩, ⟨.polynomial 22, [62, 1, 61, 60, 42], ⟨356, true, (92933/500000)⟩⟩, ⟨.polynomial 5, [61, 4, 51, 78, 40, 75, 46], ⟨369, true, (119541/1000000)⟩⟩]
def state12 : List Endpoint := [⟨369, true, (119541/1000000)⟩, ⟨356, true, (92933/500000)⟩, ⟨36, true, (13059/125000)⟩, ⟨368, true, (56359/200000)⟩, ⟨346, true, (15741/50000)⟩, ⟨59, true, (1997/6250)⟩, ⟨49, true, (322599/1000000)⟩, ⟨39, true, (316989/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 6, [68, 73, 62, 6, 4, 74, 48], ⟨146, true, (58827/500000)⟩⟩, ⟨.polynomial 24, [65, 74, 63, 6, 2, 75, 49], ⟨156, true, (6439/62500)⟩⟩, ⟨.polynomial 25, [70, 74, 19, 62, 10, 59, 53], ⟨178, true, (22571/200000)⟩⟩, ⟨.polynomial 10, [5, 76, 3], ⟨39, true, (317013/1000000)⟩⟩, ⟨.polynomial 11, [81, 79, 3], ⟨14, true, (151827/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [55, 67, 80, 7, 11, 70, 64], ⟨469, true, (136607/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,6, false⟩, [55, 66, 78, 84, 83, 10, 64], ⟨467, true, (3221/25000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,9, false⟩, [56, 67, 79, 85, 12, 16, 61], ⟨579, true, (135227/1000000)⟩⟩]
def state13 : List Endpoint := [⟨579, true, (135227/1000000)⟩, ⟨467, true, (3221/25000)⟩, ⟨469, true, (136607/1000000)⟩, ⟨14, true, (151827/500000)⟩, ⟨39, true, (317013/1000000)⟩, ⟨178, true, (22571/200000)⟩, ⟨156, true, (6439/62500)⟩, ⟨146, true, (58827/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨579, true, (135227/1000000)⟩, ⟨467, true, (3221/25000)⟩, ⟨469, true, (136607/1000000)⟩, ⟨14, true, (151827/500000)⟩, ⟨39, true, (317013/1000000)⟩, ⟨178, true, (22571/200000)⟩, ⟨156, true, (6439/62500)⟩, ⟨59, true, (1997/6250)⟩, ⟨67, true, (11827/125000)⟩, ⟨569, true, (1669/12500)⟩, ⟨139, true, (104407/1000000)⟩, ⟨236, true, (2171/15625)⟩, ⟨17, false, (308149/500000)⟩, ⟨138, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨247, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 13, 18, 19, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [16, 6, 40, 41, 37, 23, 5], ⟨678, true, (95797/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [16, 10, 39, 42, 45, 5], ⟨36, true, (26119/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [14, 23, 10, 42, 9, 26, 2], ⟨569, true, (66777/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [17, 35, 37, 38, 48, 1, 45], ⟨67, true, (94617/1000000)⟩⟩, ⟨.polynomial 16, [11, 21], ⟨359, true, (127891/1000000)⟩⟩, ⟨.polynomial 17, [3, 45, 33], ⟨13, true, (72619/250000)⟩⟩, ⟨.polynomial 18, [48, 44, 8], ⟨49, true, (322607/1000000)⟩⟩, ⟨.polynomial 19, [48, 45, 4], ⟨59, true, (159777/500000)⟩⟩]
def state14 : List Endpoint := [⟨59, true, (159777/500000)⟩, ⟨49, true, (322607/1000000)⟩, ⟨13, true, (72619/250000)⟩, ⟨359, true, (127891/1000000)⟩, ⟨67, true, (94617/1000000)⟩, ⟨569, true, (66777/500000)⟩, ⟨36, true, (26119/250000)⟩, ⟨678, true, (95797/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 28, [48, 4, 29], ⟨17, true, (280617/1000000)⟩⟩, ⟨.polynomial 20, [41, 36, 10], ⟨346, true, (7871/25000)⟩⟩, ⟨.polynomial 21, [37, 36, 9], ⟨368, true, (281797/1000000)⟩⟩, ⟨.polynomial 22, [41, 0, 40, 39, 24], ⟨356, true, (185867/1000000)⟩⟩, ⟨.polynomial 5, [40, 4, 32, 56, 22, 53, 28], ⟨369, true, (59773/500000)⟩⟩, ⟨.polynomial 6, [46, 51, 41, 6, 3, 52, 30], ⟨146, true, (117657/1000000)⟩⟩, ⟨.polynomial 24, [44, 52, 42, 6, 2, 53, 31], ⟨156, true, (25757/250000)⟩⟩, ⟨.polynomial 25, [48, 52, 18, 41, 9, 40, 34], ⟨178, true, (112857/1000000)⟩⟩]
def state15 : List Endpoint := [⟨178, true, (112857/1000000)⟩, ⟨156, true, (25757/250000)⟩, ⟨146, true, (117657/1000000)⟩, ⟨369, true, (59773/500000)⟩, ⟨356, true, (185867/1000000)⟩, ⟨368, true, (281797/1000000)⟩, ⟨346, true, (7871/25000)⟩, ⟨17, true, (280617/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 10, [14, 54, 3], ⟨39, true, (158511/500000)⟩⟩, ⟨.polynomial 11, [59, 57, 3], ⟨14, true, (303657/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,9, false⟩, [36, 44, 55, 61, 10, 13, 40], ⟨579, true, (135243/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [35, 4, 59, 60, 56, 42, 3], ⟨678, true, (47899/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [35, 17, 58, 61, 64, 3], ⟨36, true, (104477/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [33, 42, 17, 61, 13, 45, 2], ⟨569, true, (133561/1000000)⟩⟩, ⟨.polynomial 16, [14, 39], ⟨359, true, (3997/31250)⟩⟩, ⟨.polynomial 17, [2, 63, 51], ⟨13, true, (290477/1000000)⟩⟩]
def state16 : List Endpoint := [⟨13, true, (290477/1000000)⟩, ⟨359, true, (3997/31250)⟩, ⟨569, true, (133561/1000000)⟩, ⟨36, true, (104477/1000000)⟩, ⟨678, true, (47899/500000)⟩, ⟨579, true, (135243/1000000)⟩, ⟨14, true, (303657/1000000)⟩, ⟨39, true, (158511/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨13, true, (290477/1000000)⟩, ⟨359, true, (3997/31250)⟩, ⟨569, true, (133561/1000000)⟩, ⟨678, true, (47899/500000)⟩, ⟨14, true, (303657/1000000)⟩, ⟨17, true, (280617/1000000)⟩, ⟨67, true, (94617/1000000)⟩, ⟨236, true, (2171/15625)⟩, ⟨17, false, (308149/500000)⟩, ⟨38, false, (31657/55000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 4, 6, 15, 20, 35, 36, 42, 43, 45, 46, 48, 49, 50, 52, 55, 56, 57, 60, 61, 62, 64, 65, 67] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 19, [24, 22, 2], ⟨59, true, (319561/1000000)⟩⟩, ⟨.polynomial 25, [20, 22, 5, 16, 1, 15, 11], ⟨178, true, (56429/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,9, false⟩, [11, 17, 23, 27, 1, 3, 14], ⟨579, true, (67623/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [11, 14, 9, 26, 2, 16, 0], ⟨569, true, (133563/1000000)⟩⟩, ⟨.polynomial 19, [28, 26, 0], ⟨59, true, (319563/1000000)⟩⟩]
def state17 : List Endpoint := [⟨59, true, (319563/1000000)⟩, ⟨569, true, (133563/1000000)⟩, ⟨579, true, (67623/500000)⟩, ⟨178, true, (56429/500000)⟩, ⟨59, true, (319561/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-290477/1000000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-319563/1000000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-279/1000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-2171/15625),[])]
def factor6 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-280617/1000000),[])]
def factor8 : Polynomial := [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10]), ((-56429/500000),[])]
def factor9 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2]),(-1,[4])]
def factor12 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
namespace CoordinateRelation13
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation13
def factor13 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation14
def rel : Relation := Relation.quad (0,5,9,1) [6] false
end CoordinateRelation14
def factor14 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation15
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation15
def factor15 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
def factor16 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-47899/500000),[])]
def factor17 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state17, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (290477/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((290477/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (319563/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((319563/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (2171/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((2171/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (280617/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((280617/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (56429/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)
    change (((56429/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation13.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation13.rel.index facts true).getD [] = (CoordinateRelation13.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation13.rel.terms) hs (by decide +kernel) hr
    unfold factor13
    norm_num [CoordinateRelation13.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation14.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation14.rel.index facts true).getD [] = (CoordinateRelation14.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation14.rel.terms) hs (by decide +kernel) hr
    unfold factor14
    norm_num [CoordinateRelation14.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation15.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation15.rel.index facts true).getD [] = (CoordinateRelation15.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation15.rel.terms) hs (by decide +kernel) hr
    unfold factor15
    norm_num [CoordinateRelation15.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨678, true, (47899/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((47899/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(232729/500000)), ((31/251),(470329/1000000)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((22613/40000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((372671/1000000),(422011/500000)), ((31/251),(522549/1000000)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(255951/500000)), ((732679/1000000),1)]

def box0 : Box := [((31/251),(545087/1000000)), ((31/251),(558181/1000000)), ((441819/1000000),(220/251)), ((23343/55000),(220/251)), ((244049/500000),(220/251)), ((454913/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((39161/62500),1), ((31/251),(31657/55000)), ((31/251),(255951/500000)), ((152901/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(545087/1000000)⟩, ⟨0,5,true,(454913/1000000)⟩, ⟨1,4,true,(244049/500000)⟩, ⟨1,12,false,(255951/500000)⟩, ⟨1,13,true,(152901/250000)⟩, ⟨2,1,false,(558181/1000000)⟩, ⟨2,2,true,(441819/1000000)⟩, ⟨3,10,true,(39161/62500)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(232729/500000)), ((31/251),(558181/1000000)), ((441819/1000000),(220/251)), ((23343/55000),(220/251)), ((244049/500000),(220/251)), ((454913/1000000),(220/251)), ((31/251),(208637/500000)), ((184523/1000000),(161721/250000)), ((372671/1000000),(220/251)), ((31/251),(130299/200000)), ((39161/62500),1), ((31/251),(31657/55000)), ((31/251),(255951/500000)), ((25513/40000),1)]
def cutGroup1 : List Cut := [⟨4,13,true,(25513/40000)⟩, ⟨5,7,true,(184523/1000000)⟩, ⟨6,6,false,(585867/1000000)⟩, ⟨6,7,false,(161721/250000)⟩, ⟨7,8,true,(372671/1000000)⟩, ⟨8,9,false,(130299/200000)⟩, ⟨9,0,false,(232729/500000)⟩, ⟨9,6,false,(208637/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(232729/500000)), ((31/251),(470329/1000000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((22613/40000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((372671/1000000),(220/251)), ((31/251),(607473/1000000)), ((39161/62500),1), ((31/251),(31657/55000)), ((31/251),(255951/500000)), ((653177/1000000),1)]
def cutGroup2 : List Cut := [⟨9,7,true,(88279/250000)⟩, ⟨10,9,false,(607473/1000000)⟩, ⟨11,2,true,(244049/500000)⟩, ⟨12,5,true,(22613/40000)⟩, ⟨13,2,true,(529671/1000000)⟩, ⟨14,4,true,(529671/1000000)⟩, ⟨14,13,true,(653177/1000000)⟩, ⟨15,1,false,(470329/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨15,3,true,(529671/1000000)⟩, ⟨15,10,true,(653177/1000000)⟩, ⟨3,10,true,(702049/1000000)⟩, ⟨4,13,true,(732679/1000000)⟩, ⟨16,9,false,(522549/1000000)⟩, ⟨17,8,false,(422011/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state17, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hAFP hAEQ hAPS hAQR hBEQ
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
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  exact coordinate_bounds p hs hstate17


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,2) true, Bracket.fact (6,8,0) false, Bracket.fact (5,7,2) false, Bracket.fact (6,4,0) false, Bracket.fact (4,6,1) false, Bracket.fact (7,9,8) false, Bracket.fact (5,7,8) true, Bracket.fact (2,6,5) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((36406579/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,5,7) false) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-5710299690161/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-81929881/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,6) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((6904561/251000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-24300434239731/690250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-112397/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,1,7) true) := by
    apply Bracket.fact_intro (4,1,7) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 7 false
            [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8])] ((-3170809903/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,1,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((110100670075329/7875125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-1757050789/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,7,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-5148990955479/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (7,9,2) true) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (5,7,2) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,9,8) false) :: (Bracket.fact (5,7,8) true) :: (Bracket.fact (2,6,5) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .central true, .hull 2, .hull 5, false, true⟩, ⟨3, .central true, .hull 3, .hull 5, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨1, .hull 5, .central true, .hull 3, false, true⟩]) ht10 (by rfl)
  let tb20 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: tb18
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht18 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨145, false, (23389461/50200000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (26191554731/31500500000)⟩, ⟨38, false, (70528599/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (35592309147629/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (23389461/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((23389461/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52059629949/63001000000))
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
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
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
    cap_seed hs (0,3,9) true (26191554731/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((26191554731/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (70528599/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((70528599/125500000))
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
    cap_seed hs (0,3,4) true (26010864349/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((26010864349/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (35592309147629/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-35592309147629/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (26810539/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-26810539/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (274277944917/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-274277944917/500000000000))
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
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (5489635651/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-5489635651/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(-1,[35, 16]), (-1,[13, 56]), (1,[36, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(-1,[134, 78]), (-1,[148, 37]), (1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 9 3 4 1 6
def clause : Clause := [[(-1,[134, 69]), (1,[146, 39]), (-1,[136, 49]), (-1,[346, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 4 0 1 7 8
def clause : Clause := [[(-1,[17, 348]), (1,[178, 34]), (-1,[78, 134]), (-1,[18, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (1,[469, 13]), (-1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 7 8 0 3 4 5
def clause : Clause := [[(1,[34, 578]), (-1,[345, 78]), (-1,[45, 378]), (-1,[35, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (1681/1600)
def clause : Clause := [(terms.index facts).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (3,6,8) 7
def clause : Clause := [[(1,[368]), (-1,[367]), (-1,[678]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(1,[34, 178]), (-1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    ear_support_clause hs 0 5 4 8 3 false (417/1000) (38/125) (38/125) (1681/1600) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (417/1000) (5489635651/31500500000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (0,5,4) false (5489635651/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 4 true
              [(1,[3, 4]), (-1,[0, 4]), (-1,[]), (1,[0])] ((-5489635651/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 45, 43], ⟨156, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [52, 44, 51, 46, 9], ⟨36, true, (2279/20000)⟩⟩, ⟨.polynomial 2, [53, 30, 50, 34, 14], ⟨358, true, (50693/500000)⟩⟩, ⟨.polynomial 3, [29, 26, 0, 28, 4], ⟨356, true, (56959/250000)⟩⟩, ⟨.polynomial 4, [35, 24, 32, 25, 7], ⟨148, true, (5201/40000)⟩⟩, ⟨.polynomial 5, [37, 21, 31, 24, 5], ⟨359, true, (1043/8000)⟩⟩, ⟨.polynomial 6, [32, 19, 31, 22, 5], ⟨139, true, (30543/250000)⟩⟩, ⟨.polynomial 7, [32, 51, 20, 58, 0, 52, 15], ⟨369, true, (65583/500000)⟩⟩]
def state0 : List Endpoint := [⟨369, true, (65583/500000)⟩, ⟨139, true, (30543/250000)⟩, ⟨359, true, (1043/8000)⟩, ⟨148, true, (5201/40000)⟩, ⟨356, true, (56959/250000)⟩, ⟨358, true, (50693/500000)⟩, ⟨36, true, (2279/20000)⟩, ⟨156, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [43, 51, 29, 60, 42, 53, 12], ⟨46, true, (95183/1000000)⟩⟩, ⟨.polynomial 9, [40, 46, 4, 58, 37, 51, 10], ⟨47, true, (127113/1000000)⟩⟩, ⟨.polynomial 10, [41, 48, 35, 56, 40, 50, 19], ⟨146, true, (122149/1000000)⟩⟩, ⟨.polynomial 11, [37, 49, 36, 55, 7, 51, 20], ⟨156, true, (57967/500000)⟩⟩, ⟨.polynomial 12, [54, 40, 49, 43, 53, 41, 24], ⟨178, true, (122997/1000000)⟩⟩, ⟨.polynomial 13, [4, 6, 51, 44, 59, 38, 24], ⟨469, true, (13219/100000)⟩⟩, ⟨.polynomial 14, [59, 7, 52, 40, 58, 39, 25], ⟨569, true, (65583/500000)⟩⟩, ⟨.polynomial 15, [47, 52, 62, 37, 66, 32, 27], ⟨578, true, (93193/1000000)⟩⟩]
def state1 : List Endpoint := [⟨578, true, (93193/1000000)⟩, ⟨569, true, (65583/500000)⟩, ⟨469, true, (13219/100000)⟩, ⟨178, true, (122997/1000000)⟩, ⟨156, true, (57967/500000)⟩, ⟨146, true, (122149/1000000)⟩, ⟨47, true, (127113/1000000)⟩, ⟨46, true, (95183/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [14, 54, 8], ⟨39, true, (84529/250000)⟩⟩, ⟨.polynomial 17, [8, 60, 6], ⟨14, true, (77583/250000)⟩⟩, ⟨.polynomial 18, [9, 56, 4], ⟨49, true, (320373/1000000)⟩⟩, ⟨.polynomial 19, [64, 62, 7], ⟨15, true, (150967/500000)⟩⟩, ⟨.polynomial 20, [65, 58, 5], ⟨59, true, (158583/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [32, 46, 64, 19, 2, 48, 39], ⟨469, true, (151897/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [33, 47, 65, 20, 2, 48], ⟨156, true, (58591/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 0,1, false⟩, [33, 45, 60, 72, 34, 29], ⟨17, false, (61299/100000)⟩⟩]
def state2 : List Endpoint := [⟨17, false, (61299/100000)⟩, ⟨156, true, (58591/500000)⟩, ⟨469, true, (151897/1000000)⟩, ⟨59, true, (158583/500000)⟩, ⟨15, true, (150967/500000)⟩, ⟨49, true, (320373/1000000)⟩, ⟨14, true, (77583/250000)⟩, ⟨39, true, (84529/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,3,8), 7, 4,5, false⟩, [34, 46, 61, 73, 71, 56, 44], ⟨457, true, (111497/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [35, 47, 62, 74, 7, 56, 20], ⟨147, true, (226727/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,9, false⟩, [36, 48, 63, 75, 5, 20, 41], ⟨579, true, (136281/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [35, 4, 70, 72, 17, 2, 1], ⟨467, true, (65253/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [36, 5, 71, 73, 65, 12, 15], ⟨678, true, (48627/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [36, 14, 67, 74, 80, 12], ⟨36, true, (122281/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 5,1, true⟩, [37, 15, 68, 75, 38, 46], ⟨156, false, (92177/200000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [7, 45, 70, 74, 10, 47, 4], ⟨569, true, (5343/40000)⟩⟩]
def state3 : List Endpoint := [⟨569, true, (5343/40000)⟩, ⟨156, false, (92177/200000)⟩, ⟨36, true, (122281/1000000)⟩, ⟨678, true, (48627/500000)⟩, ⟨467, true, (65253/500000)⟩, ⟨579, true, (136281/1000000)⟩, ⟨147, true, (226727/1000000)⟩, ⟨457, true, (111497/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨569, true, (5343/40000)⟩, ⟨156, false, (92177/200000)⟩, ⟨36, true, (122281/1000000)⟩, ⟨678, true, (48627/500000)⟩, ⟨467, true, (65253/500000)⟩, ⟨469, true, (151897/1000000)⟩, ⟨14, true, (77583/250000)⟩, ⟨578, true, (93193/1000000)⟩, ⟨46, true, (95183/1000000)⟩, ⟨369, true, (65583/500000)⟩, ⟨148, true, (5201/40000)⟩, ⟨358, true, (50693/500000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (26191554731/31500500000)⟩, ⟨38, false, (70528599/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (35592309147629/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 10, 14, 16, 23, 24, 27, 29, 33, 34, 37, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 52, 54, 56, 57, 58, 59, 60, 61, 63, 65, 68, 69, 70, 72, 75, 77, 80, 81, 83, 84] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 21, [44, 18], ⟨58, true, (246349/1000000)⟩⟩, ⟨.polynomial 22, [3, 41, 30], ⟨13, true, (308281/1000000)⟩⟩, ⟨.polynomial 23, [4, 40, 11], ⟨39, true, (346447/1000000)⟩⟩, ⟨.polynomial 24, [11, 41, 8], ⟨49, true, (4251/12500)⟩⟩, ⟨.polynomial 25, [45, 42, 4], ⟨59, true, (12783/40000)⟩⟩, ⟨.polynomial 26, [38, 33, 9], ⟨346, true, (158253/500000)⟩⟩, ⟨.polynomial 27, [34, 33, 9], ⟨368, true, (141627/500000)⟩⟩, ⟨.polynomial 28, [51, 45, 4, 48, 22], ⟨36, true, (61727/500000)⟩⟩]
def state4 : List Endpoint := [⟨36, true, (61727/500000)⟩, ⟨368, true, (141627/500000)⟩, ⟨346, true, (158253/500000)⟩, ⟨59, true, (12783/40000)⟩, ⟨49, true, (4251/12500)⟩, ⟨39, true, (346447/1000000)⟩, ⟨13, true, (308281/1000000)⟩, ⟨58, true, (246349/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 3, [38, 1, 19, 37, 20], ⟨356, true, (231101/1000000)⟩⟩, ⟨.polynomial 6, [39, 30, 38, 32, 10], ⟨139, true, (62823/500000)⟩⟩, ⟨.polynomial 29, [52, 36, 9, 42, 23], ⟨48, true, (103879/1000000)⟩⟩, ⟨.polynomial 7, [40, 6, 32, 55, 1, 52, 27], ⟨369, true, (137373/1000000)⟩⟩, ⟨.polynomial 10, [46, 50, 41, 8, 6, 51, 29], ⟨146, true, (16647/125000)⟩⟩, ⟨.polynomial 11, [43, 51, 42, 8, 4, 52, 30], ⟨156, true, (120837/1000000)⟩⟩, ⟨.polynomial 14, [55, 4, 52, 44, 9, 43, 33], ⟨569, true, (137373/1000000)⟩⟩, ⟨.polynomial 30, [49, 52, 21, 42, 13, 39, 35], ⟨178, true, (4057/31250)⟩⟩]
def state5 : List Endpoint := [⟨178, true, (4057/31250)⟩, ⟨569, true, (137373/1000000)⟩, ⟨156, true, (120837/1000000)⟩, ⟨146, true, (16647/125000)⟩, ⟨369, true, (137373/1000000)⟩, ⟨48, true, (103879/1000000)⟩, ⟨139, true, (62823/500000)⟩, ⟨356, true, (231101/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 16, [8, 54, 4], ⟨39, true, (353827/1000000)⟩⟩, ⟨.polynomial 17, [25, 57, 4], ⟨14, true, (321359/1000000)⟩⟩, ⟨.polynomial 20, [59, 56, 3], ⟨59, true, (323373/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [38, 48, 59, 11, 8, 51, 29], ⟨468, true, (50729/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [39, 49, 60, 12, 16, 51, 45], ⟨469, true, (77337/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,6, false⟩, [39, 48, 58, 64, 29, 15, 1], ⟨467, true, (132847/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [38, 8, 62, 63, 59, 29, 6], ⟨678, true, (12277/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [38, 8, 61, 64, 67, 6], ⟨36, true, (62247/500000)⟩⟩]
def state6 : List Endpoint := [⟨36, true, (62247/500000)⟩, ⟨678, true, (12277/125000)⟩, ⟨467, true, (132847/1000000)⟩, ⟨469, true, (77337/500000)⟩, ⟨468, true, (50729/500000)⟩, ⟨59, true, (323373/1000000)⟩, ⟨14, true, (321359/1000000)⟩, ⟨39, true, (353827/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 22, [0, 64, 53], ⟨13, true, (155247/500000)⟩⟩, ⟨.polynomial 23, [1, 63, 13], ⟨39, true, (354867/1000000)⟩⟩, ⟨.polynomial 24, [34, 64, 5], ⟨49, true, (342857/1000000)⟩⟩, ⟨.polynomial 26, [60, 55, 5], ⟨346, true, (318847/1000000)⟩⟩, ⟨.polynomial 27, [56, 55, 5], ⟨368, true, (35527/125000)⟩⟩, ⟨.polynomial 28, [73, 67, 3, 70, 44], ⟨36, true, (124641/1000000)⟩⟩, ⟨.polynomial 3, [60, 1, 41, 59, 42], ⟨356, true, (1449/6250)⟩⟩, ⟨.polynomial 7, [60, 12, 52, 75, 21, 72, 47], ⟨369, true, (34477/250000)⟩⟩]
def state7 : List Endpoint := [⟨369, true, (34477/250000)⟩, ⟨356, true, (1449/6250)⟩, ⟨36, true, (124641/1000000)⟩, ⟨368, true, (35527/125000)⟩, ⟨346, true, (318847/1000000)⟩, ⟨49, true, (342857/1000000)⟩, ⟨39, true, (354867/1000000)⟩, ⟨13, true, (155247/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨369, true, (34477/250000)⟩, ⟨356, true, (1449/6250)⟩, ⟨36, true, (124641/1000000)⟩, ⟨346, true, (318847/1000000)⟩, ⟨49, true, (342857/1000000)⟩, ⟨13, true, (155247/500000)⟩, ⟨59, true, (323373/1000000)⟩, ⟨14, true, (321359/1000000)⟩, ⟨48, true, (103879/1000000)⟩, ⟨139, true, (62823/500000)⟩, ⟨578, true, (93193/1000000)⟩, ⟨46, true, (95183/1000000)⟩, ⟨148, true, (5201/40000)⟩, ⟨358, true, (50693/500000)⟩, ⟨138, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (26191554731/31500500000)⟩, ⟨38, false, (70528599/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (35592309147629/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 4, 5, 7, 13, 14, 21, 22, 39, 40, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 10, [33, 37, 28, 4, 3, 38, 18], ⟨146, true, (33437/250000)⟩⟩, ⟨.polynomial 11, [30, 38, 29, 7, 2, 39, 19], ⟨156, true, (24269/200000)⟩⟩, ⟨.polynomial 14, [42, 11, 39, 31, 8, 30, 22], ⟨569, true, (34477/250000)⟩⟩, ⟨.polynomial 30, [36, 39, 10, 29, 8, 27, 24], ⟨178, true, (26263/200000)⟩⟩, ⟨.polynomial 16, [6, 41, 4], ⟨39, true, (355549/1000000)⟩⟩, ⟨.polynomial 17, [16, 44, 4], ⟨14, true, (321931/1000000)⟩⟩, ⟨.polynomial 20, [46, 43, 3], ⟨59, true, (80977/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [27, 35, 46, 9, 15, 38, 19], ⟨468, true, (4061/40000)⟩⟩]
def state8 : List Endpoint := [⟨468, true, (4061/40000)⟩, ⟨59, true, (80977/250000)⟩, ⟨14, true, (321931/1000000)⟩, ⟨39, true, (355549/1000000)⟩, ⟨178, true, (26263/200000)⟩, ⟨569, true, (34477/250000)⟩, ⟨156, true, (24269/200000)⟩, ⟨146, true, (33437/250000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [28, 36, 47, 10, 12, 38, 33], ⟨469, true, (31013/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,6, false⟩, [28, 35, 45, 50, 20, 12, 1], ⟨467, true, (26649/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [27, 8, 49, 50, 46, 20, 6], ⟨678, true, (49213/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [27, 8, 48, 51, 53, 6], ⟨36, true, (124737/1000000)⟩⟩, ⟨.polynomial 22, [0, 51, 40], ⟨13, true, (310737/1000000)⟩⟩, ⟨.polynomial 23, [1, 50, 13], ⟨39, true, (71129/200000)⟩⟩, ⟨.polynomial 24, [25, 51, 5], ⟨49, true, (21453/62500)⟩⟩, ⟨.polynomial 26, [47, 42, 5], ⟨346, true, (63849/200000)⟩⟩]
def state9 : List Endpoint := [⟨346, true, (63849/200000)⟩, ⟨49, true, (21453/62500)⟩, ⟨39, true, (71129/200000)⟩, ⟨13, true, (310737/1000000)⟩, ⟨36, true, (124737/1000000)⟩, ⟨678, true, (49213/500000)⟩, ⟨467, true, (26649/200000)⟩, ⟨469, true, (31013/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 27, [43, 42, 5], ⟨368, true, (142213/500000)⟩⟩, ⟨.polynomial 28, [59, 54, 3, 57, 33], ⟨36, true, (124751/1000000)⟩⟩, ⟨.polynomial 3, [47, 1, 31, 46, 32], ⟨356, true, (232001/1000000)⟩⟩, ⟨.polynomial 7, [47, 12, 41, 61, 28, 59, 36], ⟨369, true, (137983/1000000)⟩⟩, ⟨.polynomial 10, [53, 57, 48, 5, 4, 58, 38], ⟨146, true, (133837/1000000)⟩⟩, ⟨.polynomial 11, [50, 58, 49, 14, 2, 59, 39], ⟨156, true, (60711/500000)⟩⟩, ⟨.polynomial 14, [62, 31, 59, 51, 15, 50, 42], ⟨569, true, (137983/1000000)⟩⟩, ⟨.polynomial 30, [56, 59, 17, 49, 10, 47, 44], ⟨178, true, (131407/1000000)⟩⟩]
def state10 : List Endpoint := [⟨178, true, (131407/1000000)⟩, ⟨569, true, (137983/1000000)⟩, ⟨156, true, (60711/500000)⟩, ⟨146, true, (133837/1000000)⟩, ⟨369, true, (137983/1000000)⟩, ⟨356, true, (232001/1000000)⟩, ⟨36, true, (124751/1000000)⟩, ⟨368, true, (142213/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨178, true, (131407/1000000)⟩, ⟨569, true, (137983/1000000)⟩, ⟨156, true, (60711/500000)⟩, ⟨146, true, (133837/1000000)⟩, ⟨369, true, (137983/1000000)⟩, ⟨36, true, (124751/1000000)⟩, ⟨139, true, (62823/500000)⟩, ⟨578, true, (93193/1000000)⟩, ⟨46, true, (95183/1000000)⟩, ⟨358, true, (50693/500000)⟩, ⟨138, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (26191554731/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨167, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 6, 33, 34, 35, 37, 38, 39, 40, 41, 42, 44, 45, 47, 48, 50, 51, 52, 53, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 16, [5, 28, 4], ⟨39, true, (177867/500000)⟩⟩, ⟨.polynomial 17, [9, 31, 4], ⟨14, true, (16101/50000)⟩⟩, ⟨.polynomial 20, [33, 30, 3], ⟨59, true, (323983/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [16, 5, 33, 34, 30, 10, 3], ⟨678, true, (98439/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [16, 5, 32, 35, 36, 3], ⟨36, true, (124763/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [16, 28, 30, 31, 38, 0, 13], ⟨67, true, (97783/1000000)⟩⟩, ⟨.polynomial 22, [1, 36, 27], ⟨13, true, (310763/1000000)⟩⟩, ⟨.polynomial 31, [37, 1, 24], ⟨17, true, (283783/1000000)⟩⟩]
def state11 : List Endpoint := [⟨17, true, (283783/1000000)⟩, ⟨13, true, (310763/1000000)⟩, ⟨67, true, (97783/1000000)⟩, ⟨36, true, (124763/1000000)⟩, ⟨678, true, (98439/1000000)⟩, ⟨59, true, (323983/1000000)⟩, ⟨14, true, (16101/50000)⟩, ⟨39, true, (177867/500000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 27, [28, 27, 4], ⟨368, true, (284439/1000000)⟩⟩, ⟨.polynomial 3, [31, 0, 18, 30, 19], ⟨356, true, (232011/1000000)⟩⟩, ⟨.polynomial 11, [32, 38, 31, 7, 0, 39, 24], ⟨156, true, (15179/125000)⟩⟩, ⟨.polynomial 14, [42, 17, 39, 33, 8, 32, 26], ⟨569, true, (68997/500000)⟩⟩, ⟨.polynomial 30, [36, 39, 10, 31, 5, 30, 28], ⟨178, true, (6571/50000)⟩⟩, ⟨.polynomial 20, [44, 41, 1], ⟨59, true, (161997/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [27, 3, 44, 45, 41, 21, 1], ⟨678, true, (98441/1000000)⟩⟩, ⟨.polynomial 14, [46, 21, 43, 37, 1, 36, 30], ⟨569, true, (34499/250000)⟩⟩]
def state12 : List Endpoint := [⟨569, true, (34499/250000)⟩, ⟨678, true, (98441/1000000)⟩, ⟨59, true, (161997/500000)⟩, ⟨178, true, (6571/50000)⟩, ⟨569, true, (68997/500000)⟩, ⟨156, true, (15179/125000)⟩, ⟨356, true, (232011/1000000)⟩, ⟨368, true, (284439/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨569, true, (34499/250000)⟩, ⟨678, true, (98441/1000000)⟩, ⟨17, true, (283783/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 8, 39, 44, 47] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 20, [5, 4, 0], ⟨59, true, (80999/250000)⟩⟩]
def state13 : List Endpoint := [⟨59, true, (80999/250000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def factor0 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-80999/250000),[])]
def factor1 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-283783/1000000),[])]
def factor2 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-98441/1000000),[])]
def factor3 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state13, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨59, true, (80999/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((80999/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (283783/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((283783/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (98441/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((98441/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(232729/500000)), ((31/251),(470329/1000000)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((22613/40000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((603/1600),(842851/1000000)), ((31/251),(514237/1000000)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(101369/200000)), ((732679/1000000),1)]

def cutGroup0 : List Cut := [⟨0,12,false,(101369/200000)⟩, ⟨1,8,true,(603/1600)⟩, ⟨2,9,false,(514237/1000000)⟩, ⟨3,8,false,(842851/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state13, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hAQR hBEQ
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
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  exact coordinate_bounds p hbox hs hstate13


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hAFP hAEQ hAPS hAQR hBEQ
  exact Stage1.phaseOne_box p hc hbox hAFP hAEQ hAPS hAQR hBEQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.BoundsRpmppm
