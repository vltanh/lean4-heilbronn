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

/-! The scalar contradiction of the HA/CR route rpmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rpmmpm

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (7,9,8) false, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (7,5,8) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (5,7,2) false, Bracket.fact (5,7,0) false, Bracket.fact (6,4,2) false, Bracket.fact (6,4,0) false, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (4,6,1) false, Bracket.fact (4,6,9) false, Bracket.fact (7,2,1) false, Bracket.fact (1,7,4) true, Bracket.fact (3,6,9) false, Bracket.fact (3,6,5) false, Bracket.fact (2,6,9) false, Bracket.fact (2,6,5) false, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) false, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) false :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) false hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (4,6,1) false) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (1,7,4) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (3,6,5) false) :: (Bracket.fact (2,6,9) false) :: (Bracket.fact (2,6,5) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 3, .central false, .hull 2, false, false⟩, ⟨5, .hull 5, .central false, .hull 3, false, false⟩, ⟨6, .hull 4, .central false, .hull 2, false, false⟩, ⟨4, .central true, .hull 3, .hull 4, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central false, .hull 4, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (6,8,2) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (5,7,2) false) :: (Bracket.fact (5,7,0) false) :: (Bracket.fact (6,4,2) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,8,5) true) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .hull 5, .central true, .hull 4, false, false⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
  let tb21 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,8) false) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (7,5,8) false) :: tb16
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central true, .hull 2, .hull 4, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨3, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
  exact ht21

def seeds : List Endpoint := [⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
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
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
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
    cap_seed hs (0,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((5983173/13805000))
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (105001787101/607420000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-105001787101/607420000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,1,6,9⟩
def clause : Clause := [[(-1,[13, 69]), (1,[36, 19]), (-1,[39, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,2,3,1,9⟩
def clause : Clause := [[(-1,[234, 149]), (-1,[124, 349]), (1,[249, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,0,3,4,6⟩
def clause : Clause := [[(1,[13, 146]), (-1,[14, 136]), (-1,[16, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(1,[13, 156]), (-1,[15, 136]), (-1,[16, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(-1,[124, 69]), (-1,[149, 26]), (1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.supportPent (2,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C10

namespace C11
def terms : SignedPoly := [((249/1000),[]), (-1,[(2,3,8)])]
def clause : Clause := [(terms.index facts).getD []]
end C11

namespace C12
def terms : SignedPoly := earSupportTerms (3,0,1,9,5) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C12

namespace C13
def terms : SignedPoly := earSupportTerms (2,3,4,9,1) true (1555009/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C13

namespace C14
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.quad (2,3,8,4) [7] false
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(1,[34, 178]), (-1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C10.terms (by simpa [C10.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C11.terms (by
      have hO := p.occupied_ear 6 0 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 1) (by decide) hO
      change sarea (W 2) (W 3) (W 8) < 249/1000 at hcap
      norm_num [C11.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 3 0 1 9 5 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 3 4 9 1 true (66/125) (83/200) (38/125) (1555009/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,9) true (83/200) (105001787101/607420000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,4,9) true (105001787101/607420000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-105001787101/607420000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [42, 33, 41, 35, 5], ⟨39, true, (21873/100000)⟩⟩, ⟨.polynomial 1, [42, 33, 0, 35, 5], ⟨36, true, (53401/500000)⟩⟩, ⟨.polynomial 2, [32, 19, 30, 25, 3], ⟨249, true, (28327/250000)⟩⟩, ⟨.polynomial 3, [41, 24, 37, 29, 10], ⟨146, true, (99119/1000000)⟩⟩, ⟨.polynomial 4, [41, 25, 38, 26, 11], ⟨156, true, (99119/1000000)⟩⟩, ⟨.polynomial 5, [33, 37, 22, 48, 2, 39, 7], ⟨46, true, (101909/1000000)⟩⟩, ⟨.polynomial 6, [4, 40, 27], ⟨13, true, (146401/500000)⟩⟩, ⟨.polynomial 7, [1, 41, 3], ⟨14, true, (73507/250000)⟩⟩]
def state0 : List Endpoint := [⟨14, true, (73507/250000)⟩, ⟨13, true, (146401/500000)⟩, ⟨46, true, (101909/1000000)⟩, ⟨156, true, (99119/1000000)⟩, ⟨146, true, (99119/1000000)⟩, ⟨249, true, (28327/250000)⟩, ⟨36, true, (53401/500000)⟩, ⟨39, true, (21873/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [44, 42, 3], ⟨15, true, (285119/1000000)⟩⟩, ⟨.polynomial 9, [37, 11], ⟨249, true, (185623/1000000)⟩⟩, ⟨.polynomial 10, [40], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 11, [], ⟨238, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [19, 33, 46, 10, 4, 38], ⟨146, true, (101237/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [20, 34, 47, 11, 4, 35], ⟨156, true, (99981/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 0,3, false⟩, [18, 24, 46, 48, 7, 13], ⟨36, true, (27441/250000)⟩⟩, ⟨.polynomial 12, [57, 15], ⟨39, true, (251633/1000000)⟩⟩]
def state1 : List Endpoint := [⟨39, true, (251633/1000000)⟩, ⟨36, true, (27441/250000)⟩, ⟨156, true, (99981/1000000)⟩, ⟨146, true, (101237/1000000)⟩, ⟨238, false, (249/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨249, true, (185623/1000000)⟩, ⟨15, true, (285119/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 13, [5, 18], ⟨239, true, (175729/1000000)⟩⟩, ⟨.polynomial 14, [2, 51, 38], ⟨13, true, (73941/250000)⟩⟩, ⟨.polynomial 15, [12, 52, 5], ⟨14, true, (148073/500000)⟩⟩, ⟨.polynomial 16, [55, 53, 5], ⟨15, true, (285981/1000000)⟩⟩, ⟨.polynomial 1, [2, 52, 4, 54, 24], ⟨36, true, (5873/50000)⟩⟩, ⟨.polynomial 3, [2, 42, 55, 47, 28], ⟨146, true, (20307/200000)⟩⟩, ⟨.polynomial 4, [2, 43, 56, 44, 29], ⟨156, true, (100103/1000000)⟩⟩, ⟨.polynomial 17, [4, 37, 56, 42, 28], ⟨149, true, (4697/50000)⟩⟩]
def state2 : List Endpoint := [⟨149, true, (4697/50000)⟩, ⟨156, true, (100103/1000000)⟩, ⟨146, true, (20307/200000)⟩, ⟨36, true, (5873/50000)⟩, ⟨15, true, (285981/1000000)⟩, ⟨14, true, (148073/500000)⟩, ⟨13, true, (73941/250000)⟩, ⟨239, true, (175729/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 5, [52, 56, 0, 67, 14, 58, 26], ⟨46, true, (56873/500000)⟩⟩, ⟨.polynomial 6, [4, 59, 46], ⟨13, true, (15173/50000)⟩⟩, ⟨.polynomial 7, [1, 60, 4], ⟨14, true, (308281/1000000)⟩⟩, ⟨.polynomial 8, [63, 61, 4], ⟨15, true, (286103/1000000)⟩⟩, ⟨.polynomial 18, [16], ⟨248, true, (1/5)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [36, 50, 63, 8, 2, 55], ⟨146, true, (20649/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [37, 51, 64, 9, 2, 52], ⟨156, true, (2503/25000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 0,3, false⟩, [35, 41, 63, 65, 5, 15], ⟨36, true, (119111/1000000)⟩⟩]
def state3 : List Endpoint := [⟨36, true, (119111/1000000)⟩, ⟨156, true, (2503/25000)⟩, ⟨146, true, (20649/200000)⟩, ⟨248, true, (1/5)⟩, ⟨15, true, (286103/1000000)⟩, ⟨14, true, (308281/1000000)⟩, ⟨13, true, (15173/50000)⟩, ⟨46, true, (56873/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨36, true, (119111/1000000)⟩, ⟨156, true, (2503/25000)⟩, ⟨146, true, (20649/200000)⟩, ⟨248, true, (1/5)⟩, ⟨46, true, (56873/500000)⟩, ⟨239, true, (175729/1000000)⟩, ⟨39, true, (251633/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨249, true, (185623/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 7, 15, 16, 21, 22, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 71, 72, 75, 76, 77] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,9,1), 6, 2,3, false⟩, [11, 17, 37, 39, 45, 7, 5], ⟨236, true, (150663/1000000)⟩⟩, ⟨.polynomial 14, [1, 40, 28], ⟨13, true, (305111/1000000)⟩⟩, ⟨.polynomial 15, [6, 41, 4], ⟨14, true, (309991/1000000)⟩⟩, ⟨.polynomial 16, [43, 42, 4], ⟨15, true, (7153/25000)⟩⟩, ⟨.polynomial 1, [2, 41, 10, 43, 15], ⟨36, true, (23893/200000)⟩⟩, ⟨.polynomial 3, [2, 32, 44, 36, 19], ⟨146, true, (51743/500000)⟩⟩, ⟨.polynomial 4, [2, 33, 45, 34, 20], ⟨156, true, (50061/500000)⟩⟩, ⟨.polynomial 17, [4, 28, 45, 32, 19], ⟨149, true, (95891/1000000)⟩⟩]
def state4 : List Endpoint := [⟨149, true, (95891/1000000)⟩, ⟨156, true, (50061/500000)⟩, ⟨146, true, (51743/500000)⟩, ⟨36, true, (23893/200000)⟩, ⟨15, true, (7153/25000)⟩, ⟨14, true, (309991/1000000)⟩, ⟨13, true, (305111/1000000)⟩, ⟨236, true, (150663/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 5, [41, 45, 0, 51, 16, 47, 17], ⟨46, true, (114061/1000000)⟩⟩, ⟨.polynomial 6, [4, 48, 36], ⟨13, true, (61093/200000)⟩⟩, ⟨.polynomial 7, [1, 49, 4], ⟨14, true, (310547/1000000)⟩⟩, ⟨.polynomial 8, [51, 50, 4], ⟨15, true, (143061/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [26, 39, 51, 7, 1, 43], ⟨146, true, (25891/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [26, 39, 49, 55, 1, 41, 35], ⟨157, true, (231809/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 0,3, false⟩, [25, 31, 51, 53, 4, 20], ⟨36, true, (119541/1000000)⟩⟩, ⟨.polynomial 14, [0, 54, 42], ⟨13, true, (305541/1000000)⟩⟩]
def state5 : List Endpoint := [⟨13, true, (305541/1000000)⟩, ⟨36, true, (119541/1000000)⟩, ⟨157, true, (231809/1000000)⟩, ⟨146, true, (25891/250000)⟩, ⟨15, true, (143061/500000)⟩, ⟨14, true, (310547/1000000)⟩, ⟨13, true, (61093/200000)⟩, ⟨46, true, (114061/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 15, [7, 55, 3], ⟨14, true, (497/1600)⟩⟩, ⟨.polynomial 1, [1, 54, 23, 56, 28], ⟨36, true, (119557/1000000)⟩⟩, ⟨.polynomial 3, [1, 45, 57, 49, 32], ⟨146, true, (4143/40000)⟩⟩, ⟨.polynomial 17, [2, 40, 57, 44, 31], ⟨149, true, (4799/50000)⟩⟩, ⟨.polynomial 5, [53, 57, 0, 63, 28, 59, 29], ⟨46, true, (4563/40000)⟩⟩, ⟨.polynomial 6, [3, 60, 48], ⟨13, true, (305557/1000000)⟩⟩, ⟨.polynomial 7, [1, 61, 3], ⟨14, true, (6213/20000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [37, 50, 62, 5, 0, 54], ⟨146, true, (103579/1000000)⟩⟩]
def state6 : List Endpoint := [⟨146, true, (103579/1000000)⟩, ⟨14, true, (6213/20000)⟩, ⟨13, true, (305557/1000000)⟩, ⟨46, true, (4563/40000)⟩, ⟨149, true, (4799/50000)⟩, ⟨146, true, (4143/40000)⟩, ⟨36, true, (119557/1000000)⟩, ⟨14, true, (497/1600)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,9,1), 6, 0,3, false⟩, [35, 41, 61, 63, 2, 30], ⟨36, true, (119561/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [35, 55, 57, 59, 68, 0, 4], ⟨67, true, (1558/15625)⟩⟩, ⟨.polynomial 14, [1, 65, 53], ⟨13, true, (305561/1000000)⟩⟩, ⟨.polynomial 15, [6, 66, 3], ⟨14, true, (155327/500000)⟩⟩, ⟨.polynomial 19, [67, 2, 46], ⟨17, true, (17857/62500)⟩⟩, ⟨.polynomial 1, [2, 66, 35, 68, 40], ⟨36, true, (59781/500000)⟩⟩, ⟨.polynomial 17, [2, 51, 68, 55, 42], ⟨149, true, (5999/62500)⟩⟩, ⟨.polynomial 5, [64, 68, 0, 74, 39, 70, 40], ⟨46, true, (28519/250000)⟩⟩]
def state7 : List Endpoint := [⟨46, true, (28519/250000)⟩, ⟨149, true, (5999/62500)⟩, ⟨36, true, (59781/500000)⟩, ⟨17, true, (17857/62500)⟩, ⟨14, true, (155327/500000)⟩, ⟨13, true, (305561/1000000)⟩, ⟨67, true, (1558/15625)⟩, ⟨36, true, (119561/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨46, true, (28519/250000)⟩, ⟨36, true, (59781/500000)⟩, ⟨17, true, (17857/62500)⟩, ⟨67, true, (1558/15625)⟩, ⟨146, true, (103579/1000000)⟩, ⟨157, true, (231809/1000000)⟩, ⟨236, true, (150663/1000000)⟩, ⟨248, true, (1/5)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 2, 3, 6, 8, 18, 31, 35, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 61, 63, 66, 67, 68, 69, 70, 71, 72, 73, 76, 77] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 6, [1, 30, 22], ⟨13, true, (152781/500000)⟩⟩, ⟨.polynomial 7, [1, 31, 5], ⟨14, true, (62131/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [12, 24, 32, 3, 0, 26], ⟨146, true, (5179/50000)⟩⟩, ⟨.polynomial 15, [3, 33, 0], ⟨14, true, (4854/15625)⟩⟩, ⟨.polynomial 17, [0, 21, 33, 24, 13], ⟨149, true, (19197/200000)⟩⟩, ⟨.polynomial 20, [29, 32, 1, 26, 4, 23, 16], ⟨178, true, (23061/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 7,8, false⟩, [14, 19, 34, 36, 33, 0, 18], ⟨678, true, (48893/500000)⟩⟩]
def state8 : List Endpoint := [⟨678, true, (48893/500000)⟩, ⟨178, true, (23061/200000)⟩, ⟨149, true, (19197/200000)⟩, ⟨14, true, (4854/15625)⟩, ⟨146, true, (5179/50000)⟩, ⟨14, true, (62131/200000)⟩, ⟨13, true, (152781/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-152781/500000),[])]
def factor1 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-279/1000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-279/1000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-19197/200000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-150663/1000000),[])]
def factor7 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-17857/62500),[])]
def factor12 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-231809/1000000),[])]
def factor13 : Polynomial := [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10]), ((-23061/200000),[])]
def factor14 : Polynomial := [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8]), ((-1558/15625),[])]
def factor15 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-48893/500000),[])]
def factor16 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[5]),(-1,[3])]
def factor19 : Polynomial := [(1,[2]),(-1,[4])]
def factor20 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
def factor27 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (0,2,3,8) [7] false
end CoordinateRelation28
def factor28 : Polynomial := [(-1,[0, 1]), (1,[2, 11]), (1,[0, 10]), ((-449/1000),[])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation29
def factor29 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation30
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation30
def factor30 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor31 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor34 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-1/5),[])]
def factor35 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor36 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[6, 9]), (-1,[5, 6]), (-1,[7, 8]), (1,[5, 8]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10]), ((-93/1000),[])]
namespace CoordinateRelation40
def rel : Relation := Relation.quad (0,2,7,1) [6] false
end CoordinateRelation40
def factor40 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[5, 8]), ((-449/1000),[])]
namespace CoordinateRelation41
def terms : SignedPoly := [((249/1000),[]), (-1,[(2,3,8)])]
end CoordinateRelation41
def factor41 : Polynomial := [(-1,[2, 11]), (1,[1, 11]), ((249/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state8, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (152781/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((152781/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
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
  · have he := hb (⟨149, true, (19197/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((19197/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨236, true, (150663/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((150663/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (17857/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((17857/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (231809/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((231809/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (23061/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)
    change (((23061/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (1558/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)
    change (((1558/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (48893/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((48893/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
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
  · have he := p.projected_budgets.2.t2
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
  · have he := p.projected_budgets.2.t6
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,8) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation28.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation28.rel.index facts true).getD [] = (CoordinateRelation28.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.rel.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation29.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation29.rel.index facts true).getD [] = (CoordinateRelation29.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.rel.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation30.terms (by simpa [CoordinateRelation30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.terms) hs (by decide +kernel) hr
    unfold factor30
    norm_num [CoordinateRelation30.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (1/5)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((1/5):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,7,1) [6] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation41.terms (by
      have hO := p.occupied_ear 6 0 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 1) (by decide) hO
      change sarea (W 2) (W 3) (W 8) < 249/1000 at hcap
      norm_num [CoordinateRelation41.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation41.terms) hs (by decide +kernel) hr
    unfold factor41
    norm_num [CoordinateRelation41.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((142051/1000000),(3239/20000)), ((165377/1000000),(272833/1000000)), ((808233/1000000),(81859/100000)), ((612627/1000000),(352201/500000)), ((808233/1000000),(81859/100000)), ((700697/1000000),(352201/500000)), ((3519/25000),(177009/1000000)), ((61061/125000),(492193/1000000)), ((257673/500000),(819263/1000000)), ((17123/125000),(96671/250000)), ((447819/500000),1), ((174241/500000),(464773/1000000)), ((251987/500000),(514331/1000000)), ((470627/500000),1)]

def box0 : Box := [((31/251),(48971/125000)), ((31/251),(558181/1000000)), ((441819/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((76029/125000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((39161/62500),1), ((31/251),(31657/55000)), ((370523/1000000),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(131969/250000)⟩, ⟨0,5,true,(118031/250000)⟩, ⟨1,0,false,(48971/125000)⟩, ⟨1,5,true,(76029/125000)⟩, ⟨1,12,true,(370523/1000000)⟩, ⟨2,1,false,(558181/1000000)⟩, ⟨2,2,true,(441819/1000000)⟩, ⟨3,10,true,(39161/62500)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(48971/125000)), ((31/251),(558181/1000000)), ((441819/1000000),(220/251)), ((23343/55000),(220/251)), ((151977/250000),(220/251)), ((76029/125000),(204049/250000)), ((134259/1000000),(136921/250000)), ((100043/500000),(204049/250000)), ((31/251),(220/251)), ((31/251),(220/251)), ((39161/62500),1), ((31/251),(31657/55000)), ((370523/1000000),(31657/55000)), ((879949/1000000),1)]
def cutGroup1 : List Cut := [⟨4,13,true,(598417/1000000)⟩, ⟨5,4,true,(151977/250000)⟩, ⟨5,5,false,(204049/250000)⟩, ⟨5,13,true,(879949/1000000)⟩, ⟨6,7,true,(100043/500000)⟩, ⟨7,7,false,(204049/250000)⟩, ⟨8,6,true,(134259/1000000)⟩, ⟨9,6,false,(136921/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(192359/500000)), ((31/251),(558181/1000000)), ((441819/1000000),(220/251)), ((23343/55000),(220/251)), ((151977/250000),(220/251)), ((76029/125000),(204049/250000)), ((134259/1000000),(136921/250000)), ((59317/250000),(585069/1000000)), ((412467/1000000),(220/251)), ((31/251),(548699/1000000)), ((39161/62500),1), ((31/251),(31657/55000)), ((370523/1000000),(31657/55000)), ((879949/1000000),1)]
def cutGroup2 : List Cut := [⟨9,7,false,(585069/1000000)⟩, ⟨10,9,false,(204049/250000)⟩, ⟨11,8,true,(412467/1000000)⟩, ⟨12,9,false,(791769/1000000)⟩, ⟨13,9,false,(300823/500000)⟩, ⟨14,7,true,(59317/250000)⟩, ⟨15,9,false,(548699/1000000)⟩, ⟨16,0,false,(192359/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(284631/1000000)), ((31/251),(558181/1000000)), ((151977/250000),(220/251)), ((23343/55000),(204049/250000)), ((151977/250000),(220/251)), ((76029/125000),(204049/250000)), ((134259/1000000),(228263/1000000)), ((461527/1000000),(585069/1000000)), ((412467/1000000),(220/251)), ((31/251),(548699/1000000)), ((39161/62500),1), ((31/251),(31657/55000)), ((210761/500000),(31657/55000)), ((879949/1000000),1)]
def cutGroup3 : List Cut := [⟨16,6,false,(355459/1000000)⟩, ⟨16,7,true,(363869/1000000)⟩, ⟨17,0,false,(284631/1000000)⟩, ⟨17,6,false,(228263/1000000)⟩, ⟨17,7,true,(461527/1000000)⟩, ⟨17,12,true,(210761/500000)⟩, ⟨18,3,false,(204049/250000)⟩, ⟨19,2,true,(151977/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(284631/1000000)), ((139401/1000000),(137439/250000)), ((151977/250000),(865741/1000000)), ((23343/55000),(197661/250000)), ((658907/1000000),(865741/1000000)), ((84217/125000),(197661/250000)), ((134259/1000000),(228263/1000000)), ((461527/1000000),(585069/1000000)), ((412467/1000000),(220/251)), ((31/251),(548699/1000000)), ((39161/62500),1), ((31/251),(31657/55000)), ((210761/500000),(31657/55000)), ((879949/1000000),1)]
def cutGroup4 : List Cut := [⟨20,1,false,(137439/250000)⟩, ⟨21,2,false,(865741/1000000)⟩, ⟨22,4,false,(865741/1000000)⟩, ⟨23,3,false,(197661/250000)⟩, ⟨24,4,true,(658907/1000000)⟩, ⟨24,5,false,(197661/250000)⟩, ⟨25,1,true,(139401/1000000)⟩, ⟨26,5,true,(84217/125000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(284631/1000000)), ((139401/1000000),(392087/1000000)), ((658907/1000000),(865741/1000000)), ((279249/500000),(197661/250000)), ((658907/1000000),(865741/1000000)), ((84217/125000),(197661/250000)), ((134259/1000000),(228263/1000000)), ((461527/1000000),(115687/200000)), ((412467/1000000),(220/251)), ((31/251),(548699/1000000)), ((373657/500000),1), ((23569/100000),(31657/55000)), ((210761/500000),(31657/55000)), ((879949/1000000),1)]
def cutGroup5 : List Cut := [⟨26,7,false,(115687/200000)⟩, ⟨27,1,false,(264749/500000)⟩, ⟨27,3,true,(432257/1000000)⟩, ⟨28,11,true,(23569/100000)⟩, ⟨29,1,false,(392087/1000000)⟩, ⟨29,3,true,(279249/500000)⟩, ⟨29,10,true,(373657/500000)⟩, ⟨30,2,true,(658907/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((128039/1000000),(284631/1000000)), ((28071/200000),(392087/1000000)), ((658907/1000000),(819263/1000000)), ((279249/500000),(197661/250000)), ((658907/1000000),(215431/250000)), ((84217/125000),(197661/250000)), ((134259/1000000),(228263/1000000)), ((461527/1000000),(115687/200000)), ((412467/1000000),(220/251)), ((31/251),(548699/1000000)), ((447819/500000),1), ((55217/200000),(64749/125000)), ((210761/500000),(31657/55000)), ((879949/1000000),1)]
def cutGroup6 : List Cut := [⟨31,0,true,(128039/1000000)⟩, ⟨32,1,true,(28071/200000)⟩, ⟨33,11,true,(55217/200000)⟩, ⟨34,11,false,(55799/100000)⟩, ⟨3,2,false,(819263/1000000)⟩, ⟨3,10,true,(447819/500000)⟩, ⟨3,11,false,(64749/125000)⟩, ⟨35,4,false,(215431/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((128039/1000000),(284631/1000000)), ((28071/200000),(392087/1000000)), ((658907/1000000),(819263/1000000)), ((279249/500000),(197661/250000)), ((706567/1000000),(215431/250000)), ((34717/50000),(394367/500000)), ((3519/25000),(110981/500000)), ((461527/1000000),(539703/1000000)), ((412467/1000000),(220/251)), ((17123/125000),(548699/1000000)), ((447819/500000),1), ((55217/200000),(64749/125000)), ((210761/500000),(31657/55000)), ((470627/500000),1)]
def cutGroup7 : List Cut := [⟨5,4,true,(706567/1000000)⟩, ⟨5,5,false,(394367/500000)⟩, ⟨5,13,true,(470627/500000)⟩, ⟨8,6,true,(3519/25000)⟩, ⟨9,5,true,(34717/50000)⟩, ⟨9,6,false,(110981/500000)⟩, ⟨9,7,false,(539703/1000000)⟩, ⟨36,9,true,(17123/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((128039/1000000),(195833/1000000)), ((28071/200000),(392087/1000000)), ((658907/1000000),(819263/1000000)), ((279249/500000),(197661/250000)), ((706567/1000000),(215431/250000)), ((34717/50000),(394367/500000)), ((3519/25000),(177009/1000000)), ((61061/125000),(539703/1000000)), ((443481/1000000),(819263/1000000)), ((17123/125000),(13079/31250)), ((447819/500000),1), ((55217/200000),(64749/125000)), ((251987/500000),(31657/55000)), ((470627/500000),1)]
def cutGroup8 : List Cut := [⟨37,8,false,(819263/1000000)⟩, ⟨11,8,true,(432441/1000000)⟩, ⟨15,9,false,(13079/31250)⟩, ⟨38,8,true,(443481/1000000)⟩, ⟨17,0,false,(195833/1000000)⟩, ⟨17,6,false,(177009/1000000)⟩, ⟨17,7,true,(61061/125000)⟩, ⟨17,12,true,(251987/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((17123/125000),(195833/1000000)), ((28071/200000),(344369/1000000)), ((706567/1000000),(81859/100000)), ((296511/500000),(394367/500000)), ((706567/1000000),(819263/1000000)), ((34717/50000),(394367/500000)), ((3519/25000),(177009/1000000)), ((61061/125000),(539703/1000000)), ((443481/1000000),(819263/1000000)), ((17123/125000),(96671/250000)), ((447819/500000),1), ((55217/200000),(64749/125000)), ((251987/500000),(31657/55000)), ((470627/500000),1)]
def cutGroup9 : List Cut := [⟨39,9,false,(96671/250000)⟩, ⟨18,3,false,(394367/500000)⟩, ⟨19,2,true,(706567/1000000)⟩, ⟨19,4,false,(819263/1000000)⟩, ⟨20,0,true,(17123/125000)⟩, ⟨20,1,false,(344369/1000000)⟩, ⟨21,2,false,(81859/100000)⟩, ⟨21,3,true,(296511/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((17123/125000),(195833/1000000)), ((1639/10000),(344369/1000000)), ((706567/1000000),(81859/100000)), ((296511/500000),(352201/500000)), ((808233/1000000),(81859/100000)), ((34717/50000),(352201/500000)), ((3519/25000),(177009/1000000)), ((61061/125000),(539703/1000000)), ((443481/1000000),(819263/1000000)), ((17123/125000),(96671/250000)), ((447819/500000),1), ((55217/200000),(471797/1000000)), ((251987/500000),(514331/1000000)), ((470627/500000),1)]
def cutGroup10 : List Cut := [⟨21,11,false,(471797/1000000)⟩, ⟨22,4,false,(81859/100000)⟩, ⟨23,3,false,(352201/500000)⟩, ⟨23,4,true,(732487/1000000)⟩, ⟨24,4,true,(808233/1000000)⟩, ⟨24,5,false,(352201/500000)⟩, ⟨24,12,false,(514331/1000000)⟩, ⟨25,1,true,(1639/10000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((17123/125000),(195833/1000000)), ((1639/10000),(272833/1000000)), ((808233/1000000),(81859/100000)), ((612627/1000000),(352201/500000)), ((808233/1000000),(81859/100000)), ((700697/1000000),(352201/500000)), ((3519/25000),(177009/1000000)), ((61061/125000),(492193/1000000)), ((257673/500000),(819263/1000000)), ((17123/125000),(96671/250000)), ((447819/500000),1), ((174241/500000),(465073/1000000)), ((251987/500000),(514331/1000000)), ((470627/500000),1)]
def cutGroup11 : List Cut := [⟨26,5,true,(700697/1000000)⟩, ⟨26,7,false,(492193/1000000)⟩, ⟨28,11,true,(174241/500000)⟩, ⟨40,8,true,(257673/500000)⟩, ⟨29,1,false,(272833/1000000)⟩, ⟨29,3,true,(612627/1000000)⟩, ⟨30,2,true,(808233/1000000)⟩, ⟨41,11,false,(465073/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨31,0,true,(142051/1000000)⟩, ⟨32,1,true,(165377/1000000)⟩, ⟨1,0,false,(3239/20000)⟩, ⟨34,11,false,(464773/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state8, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck8
  have hbox := refineBox_sound hbox hf cutCheck9
  have hbox := refineBox_sound hbox hf cutCheck10
  have hbox := refineBox_sound hbox hf cutCheck11
  have hbox := refineBox_sound hbox hf cutCheck12
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state8, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor3.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor3 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7))) : False := by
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  exact coordinate_false p hs hstate8

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rpmmpm
