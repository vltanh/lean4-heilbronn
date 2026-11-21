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

/-! The scalar contradiction of the HA/CR route rpmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rpmmmm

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (7,9,8) false, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (7,5,8) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (5,7,2) false, Bracket.fact (5,7,0) false, Bracket.fact (6,4,2) false, Bracket.fact (6,4,0) false, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (4,6,1) false, Bracket.fact (4,6,9) false, Bracket.fact (7,2,1) false, Bracket.fact (1,7,4) true, Bracket.fact (3,6,9) false, Bracket.fact (3,6,5) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) false, Bracket.fact (2,6,5) false, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) false, Bracket.fact (0,7,8) false, Bracket.fact (2,4,7) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) false :: Bracket.fact (0,7,8) false :: Bracket.fact (2,4,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) false hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) false hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (4,6,9) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (1,7,4) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (3,6,5) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,9) false) :: (Bracket.fact (2,6,5) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 3, .central false, .hull 2, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨5, .hull 5, .central false, .hull 3, false, false⟩, ⟨6, .hull 4, .central false, .hull 2, false, false⟩, ⟨4, .central true, .hull 3, .hull 4, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central false, .hull 4, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (6,8,0) false) :: (Bracket.fact (5,7,2) false) :: (Bracket.fact (5,7,0) false) :: (Bracket.fact (6,4,2) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (4,6,1) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .hull 5, .central true, .hull 4, false, false⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩]) ht8 (by rfl)
  let tb22 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,8) false) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (7,5,8) false) :: (Bracket.fact (6,8,2) false) :: tb16
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .central true, .hull 2, .hull 4, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨3, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
  exact ht22

def seeds : List Endpoint := [⟨134, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨278, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨18, true, (347/500)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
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
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (105001787101/607420000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-105001787101/607420000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (105001787101/607420000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-105001787101/607420000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,1,8⟩
def clause : Clause := [[(-1,[23, 18]), (-1,[12, 38]), (1,[28, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(1,[234, 147]), (-1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,2,3,1,9⟩
def clause : Clause := [[(-1,[234, 149]), (-1,[124, 349]), (1,[249, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,3,4,6⟩
def clause : Clause := [[(1,[13, 146]), (-1,[14, 136]), (-1,[16, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,3,6,8⟩
def clause : Clause := [[(1,[13, 168]), (-1,[16, 138]), (-1,[18, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨6,0,3,1,8⟩
def clause : Clause := [[(1,[36, 168]), (-1,[16, 368]), (-1,[68, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨8,0,4,5,1⟩
def clause : Clause := [[(-1,[48, 158]), (1,[58, 148]), (-1,[18, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨8,0,1,6,7⟩
def clause : Clause := [[(-1,[18, 678]), (1,[68, 178]), (-1,[78, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(-1,[124, 69]), (-1,[149, 26]), (1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 4 7 0 2 1 8
def clause : Clause := [[(-1,[12, 478]), (1,[128, 47]), (-1,[18, 247]), (-1,[28, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (-1,[158, 47]), (-1,[18, 457]), (1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 1 8 0 2 4 7
def clause : Clause := [[(-1,[24, 178]), (-1,[247, 18]), (1,[47, 128]), (-1,[27, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.supportPent (8,3,2,0,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.supportPent (0,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.supportPent (0,7,4,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.supportPent (2,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C21

namespace C22
def terms : SignedPoly := earSupportTerms (8,4,5,1,0) true (1399489/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def terms : SignedPoly := earSupportTerms (0,1,5,4,8) false (1399489/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def terms : SignedPoly := earSupportTerms (0,8,4,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [[(1,[18]), (-1,[17]), (-1,[178]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (0,6,8) 7
def clause : Clause := [[(1,[68]), (-1,[67]), (-1,[678]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨1,0,6,7,8⟩
def clause : Clause := [[(-1,[16, 178]), (1,[17, 168]), (-1,[18, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,2,1,8)
def clause : Clause := [[(1,[12]), (-1,[18]), (-1,[28]), (1,[128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 0 6 2 3 1 8
def clause : Clause := [[(-1,[123, 68]), (-1,[138, 26]), (1,[128, 36]), (-1,[238, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨0,3,1,6,8⟩
def clause : Clause := [[(-1,[13, 68]), (1,[36, 18]), (-1,[38, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨8,0,2,1,7⟩
def clause : Clause := [[(-1,[28, 178]), (1,[18, 278]), (-1,[78, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,7,4,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C21.terms (by
      have hO := p.occupied_ear 6 0 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C21.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 8 4 5 1 0 true (38/125) (351/1000) (66/125) (1399489/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,1) true (351/1000) (31/251) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,1,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,0) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 1 5 4 8 false (66/125) (351/1000) (38/125) (1399489/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (0,1,5) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,5) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,5,4) false (351/1000) (31/251) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (1,5,4) false (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 1 5 4 true
              [(1,[3, 4]), (-1,[4, 5]), (-1,[]), (1,[5])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 8 4 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,8,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,8,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    signed_clause hs C32.terms (by simpa [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 45, 14], ⟨68, false, (566989/1000000)⟩⟩, ⟨.polynomial 0, [7, 46, 41], ⟨168, false, (380989/1000000)⟩⟩, ⟨.polynomial 1, [56, 45, 54, 51, 12], ⟨28, true, (110897/1000000)⟩⟩, ⟨.polynomial 2, [38, 34, 37, 35, 7], ⟨147, true, (11961/100000)⟩⟩, ⟨.polynomial 3, [41, 24, 39, 34, 4], ⟨249, true, (28327/250000)⟩⟩, ⟨.polynomial 4, [53, 34, 50, 37, 15], ⟨146, true, (99119/1000000)⟩⟩, ⟨.polynomial 5, [51, 33, 49, 35, 16], ⟨168, true, (68553/500000)⟩⟩, ⟨.polynomial 6, [52, 32, 47, 36, 5], ⟨36, true, (8513/62500)⟩⟩]
def state0 : List Endpoint := [⟨36, true, (8513/62500)⟩, ⟨168, true, (68553/500000)⟩, ⟨146, true, (99119/1000000)⟩, ⟨249, true, (28327/250000)⟩, ⟨147, true, (11961/100000)⟩, ⟨28, true, (110897/1000000)⟩, ⟨168, false, (380989/1000000)⟩, ⟨68, false, (566989/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [55, 25, 51, 29, 15], ⟨148, true, (128661/1000000)⟩⟩, ⟨.polynomial 8, [52, 21, 47, 2, 8], ⟨178, true, (136321/1000000)⟩⟩, ⟨.polynomial 9, [45, 49, 30, 61, 5, 55, 11], ⟨46, true, (101909/1000000)⟩⟩, ⟨.polynomial 10, [63, 30, 54, 45, 8, 7, 13], ⟨47, true, (20601/200000)⟩⟩, ⟨.polynomial 11, [58, 31, 29, 0, 55, 34, 19], ⟨147, true, (61777/500000)⟩⟩, ⟨.polynomial 12, [66, 3, 47, 56, 63, 4, 15], ⟨47, true, (1832/15625)⟩⟩, ⟨.polynomial 13, [3, 59, 8], ⟨14, true, (73507/250000)⟩⟩, ⟨.polynomial 14, [1, 53, 34], ⟨48, true, (18953/62500)⟩⟩]
def state1 : List Endpoint := [⟨48, true, (18953/62500)⟩, ⟨14, true, (73507/250000)⟩, ⟨47, true, (1832/15625)⟩, ⟨147, true, (61777/500000)⟩, ⟨47, true, (20601/200000)⟩, ⟨46, true, (101909/1000000)⟩, ⟨178, true, (136321/1000000)⟩, ⟨148, true, (128661/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [61, 22, 9], ⟨68, false, (522883/1000000)⟩⟩, ⟨.polynomial 16, [23, 55, 7], ⟨17, false, (130917/250000)⟩⟩, ⟨.polynomial 17, [43, 1], ⟨38, true, (27279/200000)⟩⟩, ⟨.polynomial 18, [4, 24], ⟨49, true, (169459/1000000)⟩⟩, ⟨.polynomial 19, [64, 25], ⟨79, true, (80399/500000)⟩⟩, ⟨.polynomial 20, [56, 22], ⟨249, true, (185623/1000000)⟩⟩, ⟨.polynomial 21, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, true⟩, [33, 52, 68, 15, 34, 23], ⟨346, false, (2991/4000)⟩⟩]
def state2 : List Endpoint := [⟨346, false, (2991/4000)⟩, ⟨12, false, (249/1000)⟩, ⟨249, true, (185623/1000000)⟩, ⟨79, true, (80399/500000)⟩, ⟨49, true, (169459/1000000)⟩, ⟨38, true, (27279/200000)⟩, ⟨17, false, (130917/250000)⟩, ⟨68, false, (522883/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [33, 43, 62, 10, 78, 61, 60], ⟨237, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [7, 40, 66, 70, 68, 15], ⟨168, true, (147459/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [32, 0, 66, 71, 32], ⟨68, false, (51253/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 4,9, false⟩, [33, 17, 65, 71, 7, 47, 45], ⟨479, true, (53421/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 0,7, false⟩, [33, 41, 67, 73, 72, 7], ⟨67, true, (94371/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 4,7, true⟩, [34, 42, 68, 74, 15, 16, 1], ⟨467, true, (5633/50000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [3, 42, 68, 1, 73, 4], ⟨178, true, (30537/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [34, 50, 64, 65, 82, 20, 71], ⟨67, true, (7529/62500)⟩⟩]
def state3 : List Endpoint := [⟨67, true, (7529/62500)⟩, ⟨178, true, (30537/200000)⟩, ⟨467, true, (5633/50000)⟩, ⟨67, true, (94371/1000000)⟩, ⟨479, true, (53421/500000)⟩, ⟨68, false, (51253/100000)⟩, ⟨168, true, (147459/1000000)⟩, ⟨237, true, (28993/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨67, true, (7529/62500)⟩, ⟨178, true, (30537/200000)⟩, ⟨467, true, (5633/50000)⟩, ⟨68, false, (51253/100000)⟩, ⟨237, true, (28993/250000)⟩, ⟨346, false, (2991/4000)⟩, ⟨12, false, (249/1000)⟩, ⟨249, true, (185623/1000000)⟩, ⟨38, true, (27279/200000)⟩, ⟨48, true, (18953/62500)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 5, 7, 8, 9, 10, 13, 16, 33, 34, 35, 37, 38, 40, 41, 42, 44, 47, 48, 51, 55, 56, 57, 58, 60, 61, 63, 66, 67, 68, 70, 71, 74, 75, 77, 83, 84, 85, 86] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [5, 2, 25, 28, 40, 39, 37], ⟨27, true, (12677/125000)⟩⟩, ⟨.polynomial 22, [10, 15], ⟨148, true, (70043/500000)⟩⟩, ⟨.polynomial 23, [37, 18], ⟨14, true, (80149/250000)⟩⟩, ⟨.polynomial 24, [38, 16], ⟨89, true, (460923/1000000)⟩⟩, ⟨.polynomial 25, [40, 4, 23], ⟨17, true, (9577/31250)⟩⟩, ⟨.polynomial 26, [19, 37, 6], ⟨17, false, (63413/125000)⟩⟩, ⟨.polynomial 27, [6, 38, 24], ⟨68, true, (9577/31250)⟩⟩, ⟨.polynomial 28, [11, 36, 35], ⟨234, true, (75493/250000)⟩⟩]
def state4 : List Endpoint := [⟨234, true, (75493/250000)⟩, ⟨68, true, (9577/31250)⟩, ⟨17, false, (63413/125000)⟩, ⟨17, true, (9577/31250)⟩, ⟨89, true, (460923/1000000)⟩, ⟨14, true, (80149/250000)⟩, ⟨148, true, (70043/500000)⟩, ⟨27, true, (12677/125000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 1, [48, 43, 46, 16, 25], ⟨28, true, (29253/250000)⟩⟩, ⟨.polynomial 29, [6, 29, 43, 31, 24], ⟨149, true, (19477/200000)⟩⟩, ⟨.polynomial 30, [46, 11, 45, 29, 4], ⟨168, true, (9701/62500)⟩⟩, ⟨.polynomial 8, [46, 29, 43, 0, 14], ⟨178, true, (38523/250000)⟩⟩, ⟨.polynomial 9, [42, 45, 2, 49, 19, 48, 22], ⟨46, true, (57151/500000)⟩⟩, ⟨.polynomial 12, [52, 1, 42, 48, 12, 11, 24], ⟨47, true, (123321/1000000)⟩⟩, ⟨.polynomial 31, [20, 5, 49], ⟨128, true, (140503/250000)⟩⟩, ⟨.polynomial 14, [1, 47, 36], ⟨48, true, (309321/1000000)⟩⟩]
def state5 : List Endpoint := [⟨48, true, (309321/1000000)⟩, ⟨128, true, (140503/250000)⟩, ⟨47, true, (123321/1000000)⟩, ⟨46, true, (57151/500000)⟩, ⟨178, true, (38523/250000)⟩, ⟨168, true, (9701/62500)⟩, ⟨149, true, (19477/200000)⟩, ⟨28, true, (29253/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 15, [52, 30, 5], ⟨68, false, (504773/1000000)⟩⟩, ⟨.polynomial 16, [31, 49, 5], ⟨17, false, (505897/1000000)⟩⟩, ⟨.polynomial 17, [42, 1], ⟨38, true, (70667/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [35, 40, 51, 5, 59, 11, 50], ⟨237, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [2, 39, 20, 56, 55, 8], ⟨168, true, (77953/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [35, 0, 14, 57, 35], ⟨68, false, (504083/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,8, false⟩, [36, 10, 54, 17, 13, 7], ⟨278, true, (46679/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [1, 41, 55, 23, 58, 2], ⟨178, true, (78401/500000)⟩⟩]
def state6 : List Endpoint := [⟨178, true, (78401/500000)⟩, ⟨278, true, (46679/500000)⟩, ⟨68, false, (504083/1000000)⟩, ⟨168, true, (77953/500000)⟩, ⟨237, true, (118809/1000000)⟩, ⟨38, true, (70667/500000)⟩, ⟨17, false, (505897/1000000)⟩, ⟨68, false, (504773/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [36, 45, 1, 53, 61, 11, 17], ⟨67, true, (31523/250000)⟩⟩, ⟨.polynomial 22, [9, 39], ⟨148, true, (35723/250000)⟩⟩, ⟨.polynomial 25, [62, 1, 45], ⟨17, true, (78023/250000)⟩⟩, ⟨.polynomial 26, [41, 59, 3], ⟨17, false, (503187/1000000)⟩⟩, ⟨.polynomial 27, [3, 60, 46], ⟨68, true, (78023/250000)⟩⟩, ⟨.polynomial 28, [9, 58, 57], ⟨234, true, (304809/1000000)⟩⟩, ⟨.polynomial 1, [70, 65, 68, 11, 47], ⟨28, true, (29427/250000)⟩⟩, ⟨.polynomial 30, [67, 7, 66, 50, 3], ⟨168, true, (78623/500000)⟩⟩]
def state7 : List Endpoint := [⟨168, true, (78623/500000)⟩, ⟨28, true, (29427/250000)⟩, ⟨234, true, (304809/1000000)⟩, ⟨68, true, (78023/250000)⟩, ⟨17, false, (503187/1000000)⟩, ⟨17, true, (78023/250000)⟩, ⟨148, true, (35723/250000)⟩, ⟨67, true, (31523/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨168, true, (78623/500000)⟩, ⟨28, true, (29427/250000)⟩, ⟨234, true, (304809/1000000)⟩, ⟨68, true, (78023/250000)⟩, ⟨17, true, (78023/250000)⟩, ⟨148, true, (35723/250000)⟩, ⟨67, true, (31523/250000)⟩, ⟨68, false, (504083/1000000)⟩, ⟨46, true, (57151/500000)⟩, ⟨149, true, (19477/200000)⟩, ⟨89, true, (460923/1000000)⟩, ⟨27, true, (12677/125000)⟩, ⟨12, false, (249/1000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 5, 6, 7, 10, 19, 22, 28, 31, 38, 43, 44, 46, 48, 49, 50, 51, 52, 53, 55, 56, 58, 59, 60, 61, 63, 64, 66, 67, 68, 69, 70, 71, 72] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 8, [31, 18, 29, 0, 7], ⟨178, true, (157049/1000000)⟩⟩, ⟨.polynomial 12, [36, 0, 28, 32, 12, 6, 14], ⟨47, true, (62113/500000)⟩⟩, ⟨.polynomial 31, [14, 3, 33], ⟨128, true, (140677/250000)⟩⟩, ⟨.polynomial 14, [1, 32, 24], ⟨48, true, (155113/500000)⟩⟩, ⟨.polynomial 15, [36, 19, 4], ⟨68, false, (502743/1000000)⟩⟩, ⟨.polynomial 16, [20, 34, 4], ⟨17, false, (25147/50000)⟩⟩, ⟨.polynomial 17, [29, 1], ⟨38, true, (2217/15625)⟩⟩, ⟨.polynomial 32, [9], ⟨123, true, (304809/1000000)⟩⟩]
def state8 : List Endpoint := [⟨123, true, (304809/1000000)⟩, ⟨38, true, (2217/15625)⟩, ⟨17, false, (25147/50000)⟩, ⟨68, false, (502743/1000000)⟩, ⟨48, true, (155113/500000)⟩, ⟨128, true, (140677/250000)⟩, ⟨47, true, (62113/500000)⟩, ⟨178, true, (157049/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [24, 29, 37, 6, 44, 10, 36], ⟨237, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [3, 28, 15, 41, 40, 8], ⟨168, true, (157369/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [25, 0, 13, 42, 25], ⟨68, false, (25131/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,8, false⟩, [26, 10, 40, 15, 12, 8], ⟨278, true, (2939/31250)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [1, 30, 41, 18, 43, 2], ⟨178, true, (157529/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [27, 34, 1, 40, 46, 21, 16], ⟨67, true, (31727/250000)⟩⟩, ⟨.polynomial 22, [10, 29], ⟨148, true, (14331/100000)⟩⟩, ⟨.polynomial 25, [47, 1, 34], ⟨17, true, (78227/250000)⟩⟩]
def state9 : List Endpoint := [⟨17, true, (78227/250000)⟩, ⟨148, true, (14331/100000)⟩, ⟨67, true, (31727/250000)⟩, ⟨178, true, (157529/1000000)⟩, ⟨278, true, (2939/31250)⟩, ⟨68, false, (25131/50000)⟩, ⟨168, true, (157369/1000000)⟩, ⟨237, true, (2979/25000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 26, [31, 45, 3], ⟨17, false, (25123/50000)⟩⟩, ⟨.polynomial 27, [3, 46, 35], ⟨68, true, (78227/250000)⟩⟩, ⟨.polynomial 28, [9, 45, 44], ⟨234, true, (7629/25000)⟩⟩, ⟨.polynomial 33, [43, 41, 6], ⟨138, true, (343529/1000000)⟩⟩, ⟨.polynomial 1, [56, 51, 54, 13, 37], ⟨28, true, (58893/500000)⟩⟩, ⟨.polynomial 30, [53, 8, 52, 40, 4], ⟨168, true, (19701/125000)⟩⟩, ⟨.polynomial 8, [53, 40, 51, 0, 11], ⟨178, true, (157573/1000000)⟩⟩, ⟨.polynomial 34, [15, 5, 3, 56, 51, 55, 36], ⟨36, true, (162003/1000000)⟩⟩]
def state10 : List Endpoint := [⟨36, true, (162003/1000000)⟩, ⟨178, true, (157573/1000000)⟩, ⟨168, true, (19701/125000)⟩, ⟨28, true, (58893/500000)⟩, ⟨138, true, (343529/1000000)⟩, ⟨234, true, (7629/25000)⟩, ⟨68, true, (78227/250000)⟩, ⟨17, false, (25123/50000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 12, [59, 1, 51, 55, 35, 9, 37], ⟨47, true, (15547/125000)⟩⟩, ⟨.polynomial 31, [37, 4, 56], ⟨128, true, (281393/500000)⟩⟩, ⟨.polynomial 35, [2, 58, 51], ⟨13, true, (348003/1000000)⟩⟩, ⟨.polynomial 14, [2, 56, 48], ⟨48, true, (38797/125000)⟩⟩, ⟨.polynomial 15, [60, 43, 6], ⟨68, false, (502381/1000000)⟩⟩, ⟨.polynomial 16, [44, 58, 6], ⟨17, false, (31401/62500)⟩⟩, ⟨.polynomial 17, [53, 1], ⟨38, true, (141987/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [47, 52, 60, 6, 67, 12, 59], ⟨237, true, (119203/1000000)⟩⟩]
def state11 : List Endpoint := [⟨237, true, (119203/1000000)⟩, ⟨38, true, (141987/1000000)⟩, ⟨17, false, (31401/62500)⟩, ⟨68, false, (502381/1000000)⟩, ⟨48, true, (38797/125000)⟩, ⟨13, true, (348003/1000000)⟩, ⟨128, true, (281393/500000)⟩, ⟨47, true, (15547/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [2, 51, 18, 64, 63, 9], ⟨168, true, (15763/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,3, false⟩, [48, 0, 15, 65, 6, 2], ⟨36, true, (3243/20000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [49, 1, 16, 66, 49], ⟨68, false, (502359/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,8, false⟩, [50, 12, 64, 19, 14, 9], ⟨278, true, (23539/250000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [1, 54, 65, 22, 67, 3], ⟨178, true, (157659/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [51, 58, 1, 64, 70, 45, 19], ⟨67, true, (63513/500000)⟩⟩, ⟨.polynomial 22, [10, 53], ⟨148, true, (143379/1000000)⟩⟩, ⟨.polynomial 36, [5, 71, 64], ⟨13, true, (6963/20000)⟩⟩]
def state12 : List Endpoint := [⟨13, true, (6963/20000)⟩, ⟨148, true, (143379/1000000)⟩, ⟨67, true, (63513/500000)⟩, ⟨178, true, (157659/1000000)⟩, ⟨278, true, (23539/250000)⟩, ⟨68, false, (502359/1000000)⟩, ⟨36, true, (3243/20000)⟩, ⟨168, true, (15763/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨13, true, (6963/20000)⟩, ⟨148, true, (143379/1000000)⟩, ⟨67, true, (63513/500000)⟩, ⟨178, true, (157659/1000000)⟩, ⟨68, false, (502359/1000000)⟩, ⟨237, true, (119203/1000000)⟩, ⟨38, true, (141987/1000000)⟩, ⟨46, true, (57151/500000)⟩, ⟨149, true, (19477/200000)⟩, ⟨89, true, (460923/1000000)⟩, ⟨27, true, (12677/125000)⟩, ⟨12, false, (249/1000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 5, 8, 9, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 25, [29, 2, 18], ⟨17, true, (156513/500000)⟩⟩, ⟨.polynomial 26, [15, 27, 4], ⟨17, false, (50233/100000)⟩⟩, ⟨.polynomial 27, [4, 28, 19], ⟨68, true, (156513/500000)⟩⟩, ⟨.polynomial 28, [8, 27, 26], ⟨234, true, (305203/1000000)⟩⟩, ⟨.polynomial 1, [37, 32, 35, 10, 20], ⟨28, true, (589/5000)⟩⟩, ⟨.polynomial 37, [5, 2, 11, 34, 19], ⟨36, true, (81133/500000)⟩⟩, ⟨.polynomial 30, [35, 9, 34, 24, 4], ⟨168, true, (157673/1000000)⟩⟩, ⟨.polynomial 8, [35, 24, 33, 0, 11], ⟨178, true, (157667/1000000)⟩⟩]
def state13 : List Endpoint := [⟨178, true, (157667/1000000)⟩, ⟨168, true, (157673/1000000)⟩, ⟨36, true, (81133/500000)⟩, ⟨28, true, (589/5000)⟩, ⟨234, true, (305203/1000000)⟩, ⟨68, true, (156513/500000)⟩, ⟨17, false, (50233/100000)⟩, ⟨17, true, (156513/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 12, [40, 0, 32, 36, 18, 9, 20], ⟨47, true, (124403/1000000)⟩⟩, ⟨.polynomial 31, [20, 4, 37], ⟨128, true, (1407/2500)⟩⟩, ⟨.polynomial 35, [4, 39, 32], ⟨13, true, (174133/500000)⟩⟩, ⟨.polynomial 14, [2, 37, 31], ⟨48, true, (310403/1000000)⟩⟩, ⟨.polynomial 15, [41, 26, 5], ⟨68, false, (125579/250000)⟩⟩, ⟨.polynomial 16, [27, 39, 5], ⟨17, false, (251161/500000)⟩⟩, ⟨.polynomial 17, [35, 1], ⟨38, true, (35501/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [30, 35, 41, 6, 48, 11, 40], ⟨237, true, (14901/125000)⟩⟩]
def state14 : List Endpoint := [⟨237, true, (14901/125000)⟩, ⟨38, true, (35501/250000)⟩, ⟨17, false, (251161/500000)⟩, ⟨68, false, (125579/250000)⟩, ⟨48, true, (310403/1000000)⟩, ⟨13, true, (174133/500000)⟩, ⟨128, true, (1407/2500)⟩, ⟨47, true, (124403/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [2, 34, 18, 45, 44, 8], ⟨168, true, (157677/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,3, false⟩, [31, 0, 14, 46, 6, 2], ⟨36, true, (40579/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [32, 1, 15, 47, 32], ⟨68, false, (62789/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,8, false⟩, [33, 11, 45, 18, 14, 9], ⟨278, true, (2943/31250)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [1, 37, 46, 22, 48, 3], ⟨178, true, (78841/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [34, 41, 1, 45, 51, 28, 18], ⟨67, true, (127043/1000000)⟩⟩, ⟨.polynomial 22, [10, 36], ⟨148, true, (4481/31250)⟩⟩, ⟨.polynomial 36, [5, 52, 45], ⟨13, true, (87079/250000)⟩⟩]
def state15 : List Endpoint := [⟨13, true, (87079/250000)⟩, ⟨148, true, (4481/31250)⟩, ⟨67, true, (127043/1000000)⟩, ⟨178, true, (78841/500000)⟩, ⟨278, true, (2943/31250)⟩, ⟨68, false, (62789/125000)⟩, ⟨36, true, (40579/250000)⟩, ⟨168, true, (157677/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 25, [53, 2, 42], ⟨17, true, (313043/1000000)⟩⟩, ⟨.polynomial 26, [39, 51, 4], ⟨17, false, (502307/1000000)⟩⟩, ⟨.polynomial 27, [4, 52, 43], ⟨68, true, (313043/1000000)⟩⟩, ⟨.polynomial 28, [11, 51, 50], ⟨234, true, (38151/125000)⟩⟩, ⟨.polynomial 1, [61, 56, 59, 13, 44], ⟨28, true, (58901/500000)⟩⟩, ⟨.polynomial 37, [5, 2, 14, 58, 43], ⟨36, true, (32469/200000)⟩⟩, ⟨.polynomial 30, [59, 9, 58, 48, 4], ⟨168, true, (31537/200000)⟩⟩, ⟨.polynomial 8, [59, 48, 57, 0, 12], ⟨178, true, (39421/250000)⟩⟩]
def state16 : List Endpoint := [⟨178, true, (39421/250000)⟩, ⟨168, true, (31537/200000)⟩, ⟨36, true, (32469/200000)⟩, ⟨28, true, (58901/500000)⟩, ⟨234, true, (38151/125000)⟩, ⟨68, true, (313043/1000000)⟩, ⟨17, false, (502307/1000000)⟩, ⟨17, true, (313043/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨178, true, (39421/250000)⟩, ⟨168, true, (31537/200000)⟩, ⟨36, true, (32469/200000)⟩, ⟨28, true, (58901/500000)⟩, ⟨234, true, (38151/125000)⟩, ⟨68, true, (313043/1000000)⟩, ⟨17, true, (313043/1000000)⟩, ⟨148, true, (4481/31250)⟩, ⟨67, true, (127043/1000000)⟩, ⟨46, true, (57151/500000)⟩, ⟨149, true, (19477/200000)⟩, ⟨89, true, (460923/1000000)⟩, ⟨27, true, (12677/125000)⟩, ⟨12, false, (249/1000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨48, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 7, 9, 10, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 12, [32, 0, 25, 29, 12, 7, 14], ⟨47, true, (15551/125000)⟩⟩, ⟨.polynomial 31, [14, 4, 30], ⟨128, true, (281401/500000)⟩⟩, ⟨.polynomial 35, [4, 32, 25], ⟨13, true, (69669/200000)⟩⟩, ⟨.polynomial 14, [2, 30, 24], ⟨48, true, (38801/125000)⟩⟩, ⟨.polynomial 15, [34, 20, 5], ⟨68, false, (15697/31250)⟩⟩, ⟨.polynomial 16, [21, 32, 5], ⟨17, false, (100461/200000)⟩⟩, ⟨.polynomial 17, [28, 1], ⟨38, true, (17751/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [24, 28, 34, 6, 40, 11, 33], ⟨237, true, (119209/1000000)⟩⟩]
def state17 : List Endpoint := [⟨237, true, (119209/1000000)⟩, ⟨38, true, (17751/125000)⟩, ⟨17, false, (100461/200000)⟩, ⟨68, false, (15697/31250)⟩, ⟨48, true, (38801/125000)⟩, ⟨13, true, (69669/200000)⟩, ⟨128, true, (281401/500000)⟩, ⟨47, true, (15551/125000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [2, 27, 16, 38, 37, 8], ⟨168, true, (78843/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,3, false⟩, [25, 0, 14, 39, 6, 2], ⟨36, true, (81179/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [26, 1, 15, 40, 26], ⟨68, false, (502303/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,8, false⟩, [27, 11, 38, 17, 14, 9], ⟨278, true, (94179/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [1, 30, 39, 20, 41, 3], ⟨178, true, (157687/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [28, 34, 1, 38, 44, 22, 18], ⟨67, true, (63523/500000)⟩⟩, ⟨.polynomial 36, [4, 44, 37], ⟨13, true, (174179/500000)⟩⟩, ⟨.polynomial 26, [31, 42, 2], ⟨17, false, (251151/500000)⟩⟩]
def state18 : List Endpoint := [⟨17, false, (251151/500000)⟩, ⟨13, true, (174179/500000)⟩, ⟨67, true, (63523/500000)⟩, ⟨178, true, (157687/1000000)⟩, ⟨278, true, (94179/1000000)⟩, ⟨68, false, (502303/1000000)⟩, ⟨36, true, (81179/500000)⟩, ⟨168, true, (78843/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 27, [2, 43, 34], ⟨68, true, (156523/500000)⟩⟩, ⟨.polynomial 28, [9, 42, 41], ⟨234, true, (305209/1000000)⟩⟩, ⟨.polynomial 37, [3, 1, 11, 48, 34], ⟨36, true, (40591/250000)⟩⟩, ⟨.polynomial 30, [49, 6, 48, 38, 3], ⟨168, true, (157687/1000000)⟩⟩, ⟨.polynomial 38, [23, 7, 47, 18, 36], ⟨278, true, (4709/50000)⟩⟩, ⟨.polynomial 35, [2, 51, 44], ⟨13, true, (87091/250000)⟩⟩, ⟨.polynomial 39, [47, 1, 43], ⟨248, true, (14009/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,3, false⟩, [39, 3, 6, 53, 1, 16], ⟨36, true, (162367/1000000)⟩⟩]
def state19 : List Endpoint := [⟨36, true, (162367/1000000)⟩, ⟨248, true, (14009/50000)⟩, ⟨13, true, (87091/250000)⟩, ⟨278, true, (4709/50000)⟩, ⟨168, true, (157687/1000000)⟩, ⟨36, true, (40591/250000)⟩, ⟨234, true, (305209/1000000)⟩, ⟨68, true, (156523/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨36, true, (162367/1000000)⟩, ⟨248, true, (14009/50000)⟩, ⟨168, true, (157687/1000000)⟩, ⟨234, true, (305209/1000000)⟩, ⟨68, true, (156523/500000)⟩, ⟨38, true, (17751/125000)⟩, ⟨48, true, (38801/125000)⟩, ⟨149, true, (19477/200000)⟩, ⟨89, true, (460923/1000000)⟩, ⟨18, false, (189/251)⟩, ⟨159, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 4, 6, 7, 17, 20, 34, 35, 40, 44, 47, 52, 53, 54] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 36, [0, 14, 11], ⟨13, true, (348367/1000000)⟩⟩, ⟨.polynomial 37, [0, 5, 6, 15, 10], ⟨36, true, (2537/15625)⟩⟩, ⟨.polynomial 35, [0, 16, 13], ⟨13, true, (21773/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,3, false⟩, [12, 5, 7, 17, 0, 8], ⟨36, true, (162369/1000000)⟩⟩, ⟨.polynomial 36, [0, 18, 15], ⟨13, true, (348369/1000000)⟩⟩]
def state20 : List Endpoint := [⟨13, true, (348369/1000000)⟩, ⟨36, true, (162369/1000000)⟩, ⟨13, true, (21773/62500)⟩, ⟨36, true, (2537/15625)⟩, ⟨13, true, (348367/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-348369/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-38801/125000),[])]
def factor2 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-460923/1000000),[])]
def factor3 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-279/1000),[])]
def factor5 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-305209/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-14009/50000),[])]
def factor7 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-19477/200000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state20, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (348369/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((348369/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (38801/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((38801/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (460923/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((460923/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (305209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((305209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (14009/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((14009/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (19477/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((19477/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(36499/200000)), ((31/251),(528279/1000000)), ((471721/1000000),(220/251)), ((88633/200000),(220/251)), ((23343/55000),(220/251)), ((163501/200000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((921661/1000000),1), ((31/251),(111367/200000)), ((370523/1000000),(31657/55000)), ((349713/500000),1)]

def box0 : Box := [((31/251),(36499/200000)), ((31/251),(31657/55000)), ((57831/125000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((163501/200000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((921661/1000000),1), ((31/251),(566087/1000000)), ((31/251),(31657/55000)), ((146107/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(479037/1000000)⟩, ⟨0,2,true,(57831/125000)⟩, ⟨0,5,true,(520963/1000000)⟩, ⟨1,11,false,(566087/1000000)⟩, ⟨2,13,true,(146107/250000)⟩, ⟨3,0,false,(36499/200000)⟩, ⟨3,5,true,(163501/200000)⟩, ⟨3,10,true,(921661/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨4,12,true,(370523/1000000)⟩, ⟨5,1,false,(528279/1000000)⟩, ⟨5,2,true,(471721/1000000)⟩, ⟨6,3,true,(88633/200000)⟩, ⟨6,11,false,(111367/200000)⟩, ⟨7,13,true,(349713/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state20, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state20, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor8.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor8 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds false (Bracket.eval W (0,7,8)))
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
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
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
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  exact coordinate_false p hs hstate20

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rpmmmm
