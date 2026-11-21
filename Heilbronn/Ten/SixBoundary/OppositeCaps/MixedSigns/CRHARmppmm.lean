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

/-! The scalar contradiction of the HA/CR route rmppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rmppmm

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (7,9,8) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,5,8) false, Bracket.fact (6,5,8) false, Bracket.fact (6,5,3) false, Bracket.fact (1,6,2) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (5,7,2) false, Bracket.fact (5,7,0) false, Bracket.fact (4,6,1) false, Bracket.fact (7,2,1) false, Bracket.fact (1,7,4) true, Bracket.fact (7,0,4) false, Bracket.fact (2,6,4) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (6,8,0) false) :: (Bracket.fact (5,7,2) false) :: (Bracket.fact (5,7,0) false) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (1,7,4) true) :: (Bracket.fact (7,0,4) false) :: (Bracket.fact (2,6,4) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 3, .hull 4, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨0, .hull 5, .central true, .hull 4, false, false⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,5,8) false) :: (Bracket.fact (6,5,8) false) :: (Bracket.fact (6,5,3) false) :: (Bracket.fact (1,6,2) false) :: (Bracket.fact (6,8,2) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨1, .hull 6, .central false, .hull 4, false, false⟩, ⟨2, .central false, .hull 3, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .hull 4, false, false⟩, ⟨3, .central true, .hull 2, .hull 4, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht8 (by rfl)
  let tb22 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,8) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,2) true) :: tb16
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
  exact ht22

def seeds : List Endpoint := [⟨145, false, (31657/55000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨249, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨34, true, (279/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((31657/55000))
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
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,8) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((5983173/13805000))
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
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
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
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.six 0 4 2 3 5 6
def clause : Clause := [[(-1,[235, 46]), (-1,[356, 24]), (-1,[256, 34]), (1,[236, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.six 2 5 0 3 4 6
def clause : Clause := [[(-1,[34, 256]), (-1,[346, 25]), (-1,[46, 235]), (1,[36, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 2 5 3 4 1 6
def clause : Clause := [[(-1,[134, 256]), (1,[146, 235]), (-1,[136, 245]), (-1,[346, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 2 5 3 1 6 8
def clause : Clause := [[(-1,[136, 258]), (1,[168, 235]), (-1,[368, 125]), (-1,[138, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 3 4 0 1 7 8
def clause : Clause := [[(-1,[17, 348]), (1,[178, 34]), (-1,[78, 134]), (-1,[18, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (1,[246, 13]), (-1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (-1,[256, 13]), (1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(-1,[256]), (-1,[267]), (1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.supportPent (8,6,0,2,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.supportPent (0,7,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.supportPent (3,8,4,5,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (2,5,7) 6
def clause : Clause := [[(1,[257]), (-1,[256]), (-1,[567]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (3,6,8) 7
def clause : Clause := [[(1,[368]), (-1,[367]), (-1,[678]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨5,2,3,1,6⟩
def clause : Clause := [[(1,[235, 156]), (-1,[125, 356]), (-1,[256, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 0 4 2 5 1 6
def clause : Clause := [[(-1,[125, 46]), (-1,[156, 24]), (1,[126, 45]), (-1,[256, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 2 5 0 4 6 8
def clause : Clause := [[(-1,[46, 258]), (-1,[468, 25]), (1,[68, 245]), (-1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (1,[469, 13]), (-1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 3 1 0 4 7 8
def clause : Clause := [[(1,[47, 138]), (-1,[478, 13]), (-1,[78, 134]), (-1,[48, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 3 1 2 5 6 7
def clause : Clause := [[(-1,[256, 137]), (1,[567, 123]), (-1,[267, 135]), (-1,[257, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [[(-1,[256, 138]), (1,[568, 123]), (-1,[268, 135]), (-1,[258, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 3 6 0 4 1 9
def clause : Clause := [[(1,[14, 369]), (-1,[149, 36]), (-1,[19, 346]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(1,[34, 178]), (-1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨3,0,1,7,8⟩
def clause : Clause := [[(-1,[13, 378]), (1,[37, 138]), (-1,[38, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,3,7,8)
def clause : Clause := [[(-1,[37]), (-1,[78]), (1,[38]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,3,8) 7
def clause : Clause := [[(1,[38]), (-1,[37]), (-1,[378]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(1,[13, 156]), (-1,[15, 136]), (-1,[16, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,6,0,2,3) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,7,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [36, 30, 35, 34, 1], ⟨356, true, (184147/1000000)⟩⟩, ⟨.polynomial 1, [69, 20, 59, 37, 12], ⟨139, true, (99119/1000000)⟩⟩, ⟨.polynomial 2, [54, 66, 1, 77, 46, 71, 15], ⟨236, true, (14761/125000)⟩⟩, ⟨.polynomial 3, [72, 47, 42, 77, 67, 55, 8], ⟨36, true, (5607/40000)⟩⟩, ⟨.polynomial 4, [72, 48, 38, 78, 0, 49, 12], ⟨16, true, (101069/1000000)⟩⟩, ⟨.polynomial 5, [45, 49, 39, 54, 44, 50, 13], ⟨146, true, (4499/25000)⟩⟩, ⟨.polynomial 6, [40, 49, 36, 51, 38, 50, 14], ⟨168, true, (161999/1000000)⟩⟩, ⟨.polynomial 7, [67, 44, 61, 47, 66, 45, 24], ⟨178, true, (54427/500000)⟩⟩]
def state0 : List Endpoint := [⟨178, true, (54427/500000)⟩, ⟨168, true, (161999/1000000)⟩, ⟨146, true, (4499/25000)⟩, ⟨16, true, (101069/1000000)⟩, ⟨36, true, (5607/40000)⟩, ⟨236, true, (14761/125000)⟩, ⟨139, true, (99119/1000000)⟩, ⟨356, true, (184147/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [83, 42, 72, 59, 80, 48, 23], ⟨246, true, (121759/1000000)⟩⟩, ⟨.polynomial 9, [83, 43, 53, 77, 81, 45, 16], ⟨56, true, (121759/1000000)⟩⟩, ⟨.polynomial 10, [75, 44, 0, 50, 74, 46, 25], ⟨456, true, (88709/500000)⟩⟩, ⟨.polynomial 11, [1, 44, 68, 47, 74, 45, 26], ⟨567, true, (29069/250000)⟩⟩, ⟨.polynomial 12, [2, 44, 68, 48, 74, 46, 27], ⟨568, true, (150591/1000000)⟩⟩, ⟨.polynomial 13, [4, 11, 54, 53, 59, 47, 20], ⟨469, true, (23481/200000)⟩⟩, ⟨.polynomial 14, [10, 69, 43], ⟨39, true, (13047/40000)⟩⟩, ⟨.polynomial 15, [79, 5, 4], ⟨45, true, (392177/1000000)⟩⟩]
def state1 : List Endpoint := [⟨45, true, (392177/1000000)⟩, ⟨39, true, (13047/40000)⟩, ⟨469, true, (23481/200000)⟩, ⟨568, true, (150591/1000000)⟩, ⟨567, true, (29069/250000)⟩, ⟨456, true, (88709/500000)⟩, ⟨56, true, (121759/1000000)⟩, ⟨246, true, (121759/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [80, 11, 10], ⟨14, true, (374029/1000000)⟩⟩, ⟨.polynomial 17, [7, 74, 5], ⟨57, true, (66207/200000)⟩⟩, ⟨.polynomial 18, [8, 74, 5], ⟨58, true, (7307/20000)⟩⟩, ⟨.polynomial 19, [16, 63, 18], ⟨235, true, (79047/200000)⟩⟩, ⟨.polynomial 19, [28, 17, 64], ⟨356, false, (541901/1000000)⟩⟩, ⟨.polynomial 20, [12, 65, 10], ⟨245, true, (392177/1000000)⟩⟩, ⟨.polynomial 21, [13, 63, 8], ⟨249, true, (83041/250000)⟩⟩, ⟨.polynomial 22, [67, 65, 11], ⟨257, true, (75569/250000)⟩⟩]
def state2 : List Endpoint := [⟨257, true, (75569/250000)⟩, ⟨249, true, (83041/250000)⟩, ⟨245, true, (392177/1000000)⟩, ⟨356, false, (541901/1000000)⟩, ⟨235, true, (79047/200000)⟩, ⟨58, true, (7307/20000)⟩, ⟨57, true, (66207/200000)⟩, ⟨14, true, (374029/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [57, 52, 16], ⟨138, true, (147427/500000)⟩⟩, ⟨.polynomial 24, [55, 31], ⟨268, true, (80399/500000)⟩⟩, ⟨.polynomial 25, [9, 39], ⟨15, true, (121751/1000000)⟩⟩, ⟨.polynomial 26, [9, 40], ⟨47, true, (26939/250000)⟩⟩, ⟨.polynomial 27, [58, 7], ⟨358, true, (16401/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [44, 63, 24, 25, 10, 0, 49], ⟨568, true, (21631/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,6, false⟩, [44, 58, 84, 97, 94, 69, 53], ⟨467, true, (123053/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [44, 20, 21, 95, 107, 84, 11], ⟨236, true, (83279/500000)⟩⟩]
def state3 : List Endpoint := [⟨236, true, (83279/500000)⟩, ⟨467, true, (123053/1000000)⟩, ⟨568, true, (21631/125000)⟩, ⟨358, true, (16401/125000)⟩, ⟨47, true, (26939/250000)⟩, ⟨15, true, (121751/1000000)⟩, ⟨268, true, (80399/500000)⟩, ⟨138, true, (147427/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,7, false⟩, [45, 21, 22, 96, 103, 79, 8], ⟨267, true, (60603/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [45, 27, 28, 97, 87, 55, 25], ⟨678, true, (47479/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [42, 33, 78, 2, 104, 19, 95], ⟨69, true, (60899/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,5, true⟩, [43, 34, 79, 3, 43], ⟨356, false, (493431/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [41, 25, 80, 27, 109, 19, 9], ⟨16, true, (135951/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [42, 26, 81, 28, 85, 82], ⟨126, true, (50767/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,4, true⟩, [43, 27, 82, 29, 47, 41], ⟨346, false, (27807/50000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [43, 32, 13, 1, 16, 63, 60], ⟨469, true, (139161/1000000)⟩⟩]
def state4 : List Endpoint := [⟨469, true, (139161/1000000)⟩, ⟨346, false, (27807/50000)⟩, ⟨126, true, (50767/500000)⟩, ⟨16, true, (135951/1000000)⟩, ⟨356, false, (493431/1000000)⟩, ⟨69, true, (60899/500000)⟩, ⟨678, true, (47479/500000)⟩, ⟨267, true, (60603/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨469, true, (139161/1000000)⟩, ⟨346, false, (27807/50000)⟩, ⟨126, true, (50767/500000)⟩, ⟨16, true, (135951/1000000)⟩, ⟨356, false, (493431/1000000)⟩, ⟨69, true, (60899/500000)⟩, ⟨678, true, (47479/500000)⟩, ⟨267, true, (60603/500000)⟩, ⟨236, true, (83279/500000)⟩, ⟨467, true, (123053/1000000)⟩, ⟨568, true, (21631/125000)⟩, ⟨358, true, (16401/125000)⟩, ⟨47, true, (26939/250000)⟩, ⟨268, true, (80399/500000)⟩, ⟨138, true, (147427/500000)⟩, ⟨245, true, (392177/1000000)⟩, ⟨45, true, (392177/1000000)⟩, ⟨567, true, (29069/250000)⟩, ⟨146, true, (4499/25000)⟩, ⟨36, true, (5607/40000)⟩, ⟨356, true, (184147/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨247, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 24, 28, 34, 36, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 71, 73, 74, 76, 77, 78, 80, 84, 85, 87, 90, 93, 94, 98, 101, 104, 106, 107, 110, 112, 113, 114, 115, 116] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [1, 9, 48, 53, 71, 70, 67], ⟨27, true, (26079/250000)⟩⟩, ⟨.polynomial 28, [66, 13, 54], ⟨34, true, (73439/250000)⟩⟩, ⟨.polynomial 29, [21, 5, 52], ⟨13, true, (184563/500000)⟩⟩, ⟨.polynomial 30, [66, 6, 21], ⟨14, true, (408911/1000000)⟩⟩, ⟨.polynomial 31, [67, 9, 4], ⟨49, true, (353959/1000000)⟩⟩, ⟨.polynomial 32, [13, 60, 25], ⟨235, true, (88741/200000)⟩⟩, ⟨.polynomial 33, [14, 8, 56], ⟨123, true, (90273/250000)⟩⟩, ⟨.polynomial 34, [62, 14, 24], ⟨257, true, (165241/500000)⟩⟩]
def state5 : List Endpoint := [⟨257, true, (165241/500000)⟩, ⟨123, true, (90273/250000)⟩, ⟨235, true, (88741/200000)⟩, ⟨49, true, (353959/1000000)⟩, ⟨14, true, (408911/1000000)⟩, ⟨13, true, (184563/500000)⟩, ⟨34, true, (73439/250000)⟩, ⟨27, true, (26079/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 35, [63, 21, 18], ⟨258, true, (213423/500000)⟩⟩, ⟨.polynomial 36, [62, 57, 18], ⟨346, true, (309053/1000000)⟩⟩, ⟨.polynomial 37, [58, 57, 16], ⟨368, true, (140479/500000)⟩⟩, ⟨.polynomial 0, [62, 0, 22, 61, 33], ⟨356, true, (190501/1000000)⟩⟩, ⟨.polynomial 38, [10, 57, 28, 64, 36], ⟨48, true, (11083/100000)⟩⟩, ⟨.polynomial 39, [72, 58, 28, 65, 37], ⟨248, true, (21689/200000)⟩⟩, ⟨.polynomial 40, [70, 2, 69, 65, 42], ⟨156, true, (4639/40000)⟩⟩, ⟨.polynomial 1, [12, 54, 76, 66, 46], ⟨139, true, (111819/1000000)⟩⟩]
def state6 : List Endpoint := [⟨139, true, (111819/1000000)⟩, ⟨156, true, (4639/40000)⟩, ⟨248, true, (21689/200000)⟩, ⟨48, true, (11083/100000)⟩, ⟨356, true, (190501/1000000)⟩, ⟨368, true, (140479/500000)⟩, ⟨346, true, (309053/1000000)⟩, ⟨258, true, (213423/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 41, [72, 79, 1, 86, 71, 12, 49], ⟨126, true, (115979/1000000)⟩⟩, ⟨.polynomial 3, [15, 72, 7, 86, 80, 11, 42], ⟨36, true, (171361/1000000)⟩⟩, ⟨.polynomial 42, [81, 9, 60, 87, 5, 73, 43], ⟨68, true, (23531/250000)⟩⟩, ⟨.polynomial 5, [73, 74, 69, 34, 9, 75, 47], ⟨146, true, (40793/200000)⟩⟩, ⟨.polynomial 6, [70, 11, 9, 76, 34, 75, 48], ⟨168, true, (182871/1000000)⟩⟩, ⟨.polynomial 8, [91, 71, 84, 14, 88, 75, 56], ⟨246, true, (133327/1000000)⟩⟩, ⟨.polynomial 9, [91, 72, 77, 19, 89, 73, 49], ⟨56, true, (134459/1000000)⟩⟩, ⟨.polynomial 10, [39, 73, 0, 77, 86, 74, 58], ⟨456, true, (201533/1000000)⟩⟩]
def state7 : List Endpoint := [⟨456, true, (201533/1000000)⟩, ⟨56, true, (134459/1000000)⟩, ⟨246, true, (133327/1000000)⟩, ⟨168, true, (182871/1000000)⟩, ⟨146, true, (40793/200000)⟩, ⟨68, true, (23531/250000)⟩, ⟨36, true, (171361/1000000)⟩, ⟨126, true, (115979/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 43, [87, 8, 29, 78, 19, 74, 59], ⟨469, true, (143957/1000000)⟩⟩, ⟨.polynomial 44, [66, 22, 85, 79, 12, 74, 47], ⟨47, true, (121893/1000000)⟩⟩, ⟨.polynomial 45, [81, 75, 33, 77, 18, 76, 53], ⟨567, true, (137617/1000000)⟩⟩, ⟨.polynomial 46, [82, 41, 40, 78, 18, 77, 54], ⟨568, true, (205099/1000000)⟩⟩, ⟨.polynomial 47, [71, 10, 89, 18, 23, 78, 60], ⟨369, true, (103051/1000000)⟩⟩, ⟨.polynomial 48, [83, 89, 25, 76, 26, 70, 66], ⟨178, true, (26647/200000)⟩⟩, ⟨.polynomial 49, [95, 4, 83], ⟨34, true, (307893/1000000)⟩⟩, ⟨.polynomial 14, [13, 36, 2], ⟨39, true, (39621/100000)⟩⟩]
def state8 : List Endpoint := [⟨39, true, (39621/100000)⟩, ⟨34, true, (307893/1000000)⟩, ⟨178, true, (26647/200000)⟩, ⟨369, true, (103051/1000000)⟩, ⟨568, true, (205099/1000000)⟩, ⟨567, true, (137617/1000000)⟩, ⟨47, true, (121893/1000000)⟩, ⟨469, true, (143957/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 15, [95, 9, 8], ⟨45, true, (6703/15625)⟩⟩, ⟨.polynomial 16, [96, 36, 13], ⟨14, true, (108229/250000)⟩⟩, ⟨.polynomial 50, [97, 39, 9], ⟨49, true, (71751/200000)⟩⟩, ⟨.polynomial 19, [43, 90, 23], ⟨235, true, (450059/1000000)⟩⟩, ⟨.polynomial 20, [14, 91, 12], ⟨245, true, (21393/50000)⟩⟩, ⟨.polynomial 22, [92, 44, 10], ⟨257, true, (351823/1000000)⟩⟩, ⟨.polynomial 23, [87, 85, 8], ⟨138, true, (63847/200000)⟩⟩, ⟨.polynomial 24, [28, 65], ⟨268, true, (80963/500000)⟩⟩]
def state9 : List Endpoint := [⟨268, true, (80963/500000)⟩, ⟨138, true, (63847/200000)⟩, ⟨257, true, (351823/1000000)⟩, ⟨245, true, (21393/50000)⟩, ⟨235, true, (450059/1000000)⟩, ⟨49, true, (71751/200000)⟩, ⟨14, true, (108229/250000)⟩, ⟨45, true, (6703/15625)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨268, true, (80963/500000)⟩, ⟨138, true, (63847/200000)⟩, ⟨257, true, (351823/1000000)⟩, ⟨245, true, (21393/50000)⟩, ⟨235, true, (450059/1000000)⟩, ⟨49, true, (71751/200000)⟩, ⟨14, true, (108229/250000)⟩, ⟨45, true, (6703/15625)⟩, ⟨39, true, (39621/100000)⟩, ⟨34, true, (307893/1000000)⟩, ⟨178, true, (26647/200000)⟩, ⟨568, true, (205099/1000000)⟩, ⟨567, true, (137617/1000000)⟩, ⟨456, true, (201533/1000000)⟩, ⟨56, true, (134459/1000000)⟩, ⟨246, true, (133327/1000000)⟩, ⟨168, true, (182871/1000000)⟩, ⟨146, true, (40793/200000)⟩, ⟨68, true, (23531/250000)⟩, ⟨36, true, (171361/1000000)⟩, ⟨126, true, (115979/1000000)⟩, ⟨248, true, (21689/200000)⟩, ⟨48, true, (11083/100000)⟩, ⟨356, true, (190501/1000000)⟩, ⟨368, true, (140479/500000)⟩, ⟨346, true, (309053/1000000)⟩, ⟨27, true, (26079/250000)⟩, ⟨16, true, (135951/1000000)⟩, ⟨356, false, (493431/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨247, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 39, 43, 44, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 25, [6, 40], ⟨15, true, (140919/1000000)⟩⟩, ⟨.polynomial 27, [25, 29], ⟨358, true, (145441/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [45, 25, 16, 21, 24, 60, 53], ⟨468, true, (31/320)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,6, false⟩, [44, 56, 69, 74, 72, 28, 0], ⟨467, true, (25707/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [44, 17, 18, 73, 81, 69, 8], ⟨236, true, (17737/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,7, false⟩, [45, 18, 19, 74, 31, 68, 7], ⟨267, true, (131189/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [45, 23, 33, 75, 72, 54, 16], ⟨678, true, (97969/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [45, 23, 25, 34, 12, 56, 54], ⟨469, true, (157541/1000000)⟩⟩]
def state10 : List Endpoint := [⟨469, true, (157541/1000000)⟩, ⟨678, true, (97969/1000000)⟩, ⟨267, true, (131189/1000000)⟩, ⟨236, true, (17737/100000)⟩, ⟨467, true, (25707/200000)⟩, ⟨468, true, (31/320)⟩, ⟨358, true, (145441/1000000)⟩, ⟨15, true, (140919/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [44, 31, 69, 3, 80, 16, 76], ⟨69, true, (8153/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,5, true⟩, [45, 32, 70, 4, 45], ⟨356, false, (482619/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [46, 33, 71, 5, 31, 68, 61], ⟨468, true, (96907/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [44, 24, 72, 26, 85, 17, 10], ⟨16, true, (74037/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,4, true⟩, [45, 25, 73, 27, 49, 44], ⟨346, false, (22189/40000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [0, 9, 67, 72, 90, 89, 86], ⟨27, true, (13043/125000)⟩⟩, ⟨.polynomial 29, [33, 2, 70], ⟨13, true, (82487/200000)⟩⟩, ⟨.polynomial 30, [84, 3, 32], ⟨14, true, (445039/1000000)⟩⟩]
def state11 : List Endpoint := [⟨14, true, (445039/1000000)⟩, ⟨13, true, (82487/200000)⟩, ⟨27, true, (13043/125000)⟩, ⟨346, false, (22189/40000)⟩, ⟨16, true, (74037/500000)⟩, ⟨468, true, (96907/1000000)⟩, ⟨356, false, (482619/1000000)⟩, ⟨69, true, (8153/62500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 31, [85, 7, 8], ⟨49, true, (380989/1000000)⟩⟩, ⟨.polynomial 32, [12, 78, 40], ⟨235, true, (460871/1000000)⟩⟩, ⟨.polynomial 33, [13, 38, 74], ⟨123, true, (386349/1000000)⟩⟩, ⟨.polynomial 34, [80, 13, 31], ⟨257, true, (180903/500000)⟩⟩, ⟨.polynomial 35, [81, 20, 31], ⟨258, true, (18401/40000)⟩⟩, ⟨.polynomial 36, [80, 75, 17], ⟨346, true, (62907/200000)⟩⟩, ⟨.polynomial 37, [76, 75, 15], ⟨368, true, (283969/1000000)⟩⟩, ⟨.polynomial 51, [8, 76, 93, 78, 53], ⟨37, true, (93193/1000000)⟩⟩]
def state12 : List Endpoint := [⟨37, true, (93193/1000000)⟩, ⟨368, true, (283969/1000000)⟩, ⟨346, true, (62907/200000)⟩, ⟨258, true, (18401/40000)⟩, ⟨257, true, (180903/500000)⟩, ⟨123, true, (386349/1000000)⟩, ⟨235, true, (460871/1000000)⟩, ⟨49, true, (380989/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨37, true, (93193/1000000)⟩, ⟨368, true, (283969/1000000)⟩, ⟨346, true, (62907/200000)⟩, ⟨258, true, (18401/40000)⟩, ⟨257, true, (180903/500000)⟩, ⟨123, true, (386349/1000000)⟩, ⟨235, true, (460871/1000000)⟩, ⟨49, true, (380989/1000000)⟩, ⟨14, true, (445039/1000000)⟩, ⟨13, true, (82487/200000)⟩, ⟨27, true, (13043/125000)⟩, ⟨16, true, (74037/500000)⟩, ⟨468, true, (96907/1000000)⟩, ⟨356, false, (482619/1000000)⟩, ⟨69, true, (8153/62500)⟩, ⟨267, true, (131189/1000000)⟩, ⟨236, true, (17737/100000)⟩, ⟨358, true, (145441/1000000)⟩, ⟨268, true, (80963/500000)⟩, ⟨138, true, (63847/200000)⟩, ⟨245, true, (21393/50000)⟩, ⟨45, true, (6703/15625)⟩, ⟨34, true, (307893/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨247, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 18, 19, 22, 24, 25, 27, 31, 33, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 96, 97, 98, 99, 100, 101] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 0, [51, 1, 17, 50, 24], ⟨356, true, (194271/1000000)⟩⟩, ⟨.polynomial 38, [23, 46, 22, 53, 27], ⟨48, true, (59531/500000)⟩⟩, ⟨.polynomial 40, [58, 1, 57, 53, 32], ⟨156, true, (117233/1000000)⟩⟩, ⟨.polynomial 41, [59, 66, 0, 71, 58, 11, 37], ⟨126, true, (121141/1000000)⟩⟩, ⟨.polynomial 3, [26, 59, 6, 71, 67, 10, 31], ⟨36, true, (176857/1000000)⟩⟩, ⟨.polynomial 42, [68, 8, 17, 72, 3, 60, 32], ⟨68, true, (12577/125000)⟩⟩, ⟨.polynomial 5, [60, 61, 56, 26, 8, 62, 36], ⟨146, true, (210201/1000000)⟩⟩, ⟨.polynomial 6, [57, 10, 8, 63, 26, 62, 37], ⟨168, true, (38197/200000)⟩⟩]
def state13 : List Endpoint := [⟨168, true, (38197/200000)⟩, ⟨146, true, (210201/1000000)⟩, ⟨68, true, (12577/125000)⟩, ⟨36, true, (176857/1000000)⟩, ⟨126, true, (121141/1000000)⟩, ⟨156, true, (117233/1000000)⟩, ⟨48, true, (59531/500000)⟩, ⟨356, true, (194271/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 8, [76, 58, 71, 13, 73, 62, 44], ⟨246, true, (68443/500000)⟩⟩, ⟨.polynomial 9, [76, 59, 64, 18, 74, 60, 38], ⟨56, true, (70281/500000)⟩⟩, ⟨.polynomial 10, [31, 60, 0, 64, 73, 61, 46], ⟨456, true, (105323/500000)⟩⟩, ⟨.polynomial 44, [53, 20, 71, 65, 9, 60, 35], ⟨47, true, (3221/25000)⟩⟩, ⟨.polynomial 45, [67, 61, 27, 63, 16, 62, 41], ⟨567, true, (2969/20000)⟩⟩, ⟨.polynomial 46, [68, 32, 31, 64, 16, 63, 42], ⟨568, true, (42787/200000)⟩⟩, ⟨.polynomial 47, [57, 9, 75, 16, 21, 64, 47], ⟨369, true, (21549/200000)⟩⟩, ⟨.polynomial 48, [69, 75, 23, 62, 24, 57, 53], ⟨178, true, (142037/1000000)⟩⟩]
def state14 : List Endpoint := [⟨178, true, (142037/1000000)⟩, ⟨369, true, (21549/200000)⟩, ⟨568, true, (42787/200000)⟩, ⟨567, true, (2969/20000)⟩, ⟨47, true, (3221/25000)⟩, ⟨456, true, (105323/500000)⟩, ⟨56, true, (70281/500000)⟩, ⟨246, true, (68443/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 52, [11, 27, 66], ⟨13, true, (417931/1000000)⟩⟩, ⟨.polynomial 14, [12, 31, 2], ⟨39, true, (8301/20000)⟩⟩, ⟨.polynomial 53, [18, 78, 65], ⟨38, true, (279193/1000000)⟩⟩, ⟨.polynomial 15, [82, 9, 8], ⟨45, true, (27763/62500)⟩⟩, ⟨.polynomial 16, [83, 31, 13], ⟨14, true, (18051/40000)⟩⟩, ⟨.polynomial 19, [37, 76, 20], ⟨235, true, (464641/1000000)⟩⟩, ⟨.polynomial 20, [13, 77, 11], ⟨245, true, (110133/250000)⟩⟩, ⟨.polynomial 22, [78, 38, 10], ⟨257, true, (372639/1000000)⟩⟩]
def state15 : List Endpoint := [⟨257, true, (372639/1000000)⟩, ⟨245, true, (110133/250000)⟩, ⟨235, true, (464641/1000000)⟩, ⟨14, true, (18051/40000)⟩, ⟨45, true, (27763/62500)⟩, ⟨38, true, (279193/1000000)⟩, ⟨39, true, (8301/20000)⟩, ⟨13, true, (417931/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 23, [73, 71, 8], ⟨138, true, (328037/1000000)⟩⟩, ⟨.polynomial 24, [26, 53], ⟨268, true, (81831/500000)⟩⟩, ⟨.polynomial 25, [5, 60], ⟨15, true, (29379/200000)⟩⟩, ⟨.polynomial 27, [28, 40], ⟨358, true, (150001/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [65, 27, 18, 23, 26, 80, 73], ⟨468, true, (12347/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,6, false⟩, [64, 76, 89, 29, 92, 31, 0], ⟨467, true, (129729/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [64, 19, 20, 93, 99, 89, 8], ⟨236, true, (180981/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,7, false⟩, [65, 20, 21, 94, 41, 88, 7], ⟨267, true, (134153/1000000)⟩⟩]
def state16 : List Endpoint := [⟨267, true, (134153/1000000)⟩, ⟨236, true, (180981/1000000)⟩, ⟨467, true, (129729/1000000)⟩, ⟨468, true, (12347/125000)⟩, ⟨358, true, (150001/1000000)⟩, ⟨15, true, (29379/200000)⟩, ⟨268, true, (81831/500000)⟩, ⟨138, true, (328037/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [65, 25, 43, 95, 92, 74, 16], ⟨678, true, (6191/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [65, 25, 27, 44, 40, 76, 74], ⟨469, true, (41511/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [64, 33, 89, 3, 98, 16, 96], ⟨69, true, (5311/40000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,5, true⟩, [65, 34, 90, 4, 65], ⟨356, false, (14969/31250)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [63, 25, 91, 27, 102, 15, 9], ⟨16, true, (151981/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,4, true⟩, [64, 26, 92, 28, 68, 63], ⟨346, false, (55429/100000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [0, 8, 86, 91, 107, 106, 103], ⟨27, true, (104353/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,3, false⟩, [63, 23, 86, 88, 22, 20], ⟨37, true, (2349/25000)⟩⟩]
def state17 : List Endpoint := [⟨37, true, (2349/25000)⟩, ⟨27, true, (104353/1000000)⟩, ⟨346, false, (55429/100000)⟩, ⟨16, true, (151981/1000000)⟩, ⟨356, false, (14969/31250)⟩, ⟨69, true, (5311/40000)⟩, ⟨469, true, (41511/250000)⟩, ⟨678, true, (6191/62500)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨37, true, (2349/25000)⟩, ⟨27, true, (104353/1000000)⟩, ⟨16, true, (151981/1000000)⟩, ⟨356, false, (14969/31250)⟩, ⟨69, true, (5311/40000)⟩, ⟨469, true, (41511/250000)⟩, ⟨678, true, (6191/62500)⟩, ⟨267, true, (134153/1000000)⟩, ⟨236, true, (180981/1000000)⟩, ⟨467, true, (129729/1000000)⟩, ⟨468, true, (12347/125000)⟩, ⟨358, true, (150001/1000000)⟩, ⟨15, true, (29379/200000)⟩, ⟨268, true, (81831/500000)⟩, ⟨138, true, (328037/1000000)⟩, ⟨245, true, (110133/250000)⟩, ⟨45, true, (27763/62500)⟩, ⟨568, true, (42787/200000)⟩, ⟨567, true, (2969/20000)⟩, ⟨47, true, (3221/25000)⟩, ⟨146, true, (210201/1000000)⟩, ⟨36, true, (176857/1000000)⟩, ⟨126, true, (121141/1000000)⟩, ⟨356, true, (194271/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨247, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 26, 27, 28, 33, 35, 36, 39, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 28, [0, 19, 54], ⟨34, true, (1579/5000)⟩⟩, ⟨.polynomial 29, [22, 3, 52], ⟨13, true, (210919/500000)⟩⟩, ⟨.polynomial 54, [2, 63, 50], ⟨38, true, (6999/25000)⟩⟩, ⟨.polynomial 30, [66, 5, 23], ⟨14, true, (227591/500000)⟩⟩, ⟨.polynomial 31, [67, 8, 9], ⟨49, true, (391819/1000000)⟩⟩, ⟨.polynomial 32, [13, 61, 28], ⟨235, true, (117063/250000)⟩⟩, ⟨.polynomial 33, [14, 28, 57], ⟨123, true, (197561/500000)⟩⟩, ⟨.polynomial 34, [63, 14, 25], ⟨257, true, (375603/1000000)⟩⟩]
def state18 : List Endpoint := [⟨257, true, (375603/1000000)⟩, ⟨123, true, (197561/500000)⟩, ⟨235, true, (117063/250000)⟩, ⟨49, true, (391819/1000000)⟩, ⟨14, true, (227591/500000)⟩, ⟨38, true, (6999/25000)⟩, ⟨13, true, (210919/500000)⟩, ⟨34, true, (1579/5000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 35, [64, 21, 25], ⟨258, true, (470597/1000000)⟩⟩, ⟨.polynomial 36, [63, 58, 18], ⟨346, true, (315729/1000000)⟩⟩, ⟨.polynomial 37, [59, 58, 16], ⟨368, true, (4454/15625)⟩⟩, ⟨.polynomial 51, [9, 59, 8, 61, 36], ⟨37, true, (9459/100000)⟩⟩, ⟨.polynomial 0, [64, 1, 23, 63, 37], ⟨356, true, (39111/200000)⟩⟩, ⟨.polynomial 38, [12, 59, 29, 66, 40], ⟨48, true, (61399/500000)⟩⟩, ⟨.polynomial 55, [30, 55, 26, 59, 38], ⟨59, true, (95507/1000000)⟩⟩, ⟨.polynomial 56, [27, 66, 17, 67, 52], ⟨156, true, (118433/1000000)⟩⟩]
def state19 : List Endpoint := [⟨156, true, (118433/1000000)⟩, ⟨59, true, (95507/1000000)⟩, ⟨48, true, (61399/500000)⟩, ⟨356, true, (39111/200000)⟩, ⟨37, true, (9459/100000)⟩, ⟨368, true, (4454/15625)⟩, ⟨346, true, (315729/1000000)⟩, ⟨258, true, (470597/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 41, [73, 79, 0, 84, 72, 12, 51], ⟨126, true, (30697/250000)⟩⟩, ⟨.polynomial 3, [16, 73, 7, 84, 80, 11, 45], ⟨36, true, (35839/200000)⟩⟩, ⟨.polynomial 42, [81, 9, 28, 85, 4, 74, 46], ⟨68, true, (102979/1000000)⟩⟩, ⟨.polynomial 5, [74, 75, 70, 34, 9, 76, 50], ⟨146, true, (53041/250000)⟩⟩, ⟨.polynomial 6, [71, 11, 9, 77, 34, 76, 51], ⟨168, true, (9687/50000)⟩⟩, ⟨.polynomial 8, [89, 72, 84, 14, 86, 76, 58], ⟨246, true, (69061/500000)⟩⟩, ⟨.polynomial 9, [89, 73, 78, 20, 87, 74, 52], ⟨56, true, (141887/1000000)⟩⟩, ⟨.polynomial 10, [39, 74, 0, 78, 86, 75, 60], ⟨456, true, (106821/500000)⟩⟩]
def state20 : List Endpoint := [⟨456, true, (106821/500000)⟩, ⟨56, true, (141887/1000000)⟩, ⟨246, true, (69061/500000)⟩, ⟨168, true, (9687/50000)⟩, ⟨146, true, (53041/250000)⟩, ⟨68, true, (102979/1000000)⟩, ⟨36, true, (35839/200000)⟩, ⟨126, true, (30697/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 44, [67, 22, 85, 79, 10, 74, 49], ⟨47, true, (130611/1000000)⟩⟩, ⟨.polynomial 45, [81, 75, 32, 77, 17, 76, 55], ⟨567, true, (1523/10000)⟩⟩, ⟨.polynomial 46, [82, 40, 39, 78, 17, 77, 56], ⟨568, true, (108891/500000)⟩⟩, ⟨.polynomial 47, [71, 9, 89, 17, 22, 78, 61], ⟨369, true, (109519/1000000)⟩⟩, ⟨.polynomial 48, [83, 89, 24, 76, 26, 71, 67], ⟨178, true, (72101/500000)⟩⟩, ⟨.polynomial 52, [11, 31, 80], ⟨13, true, (26511/62500)⟩⟩, ⟨.polynomial 14, [12, 34, 2], ⟨39, true, (421489/1000000)⟩⟩, ⟨.polynomial 53, [19, 92, 79], ⟨38, true, (28059/100000)⟩⟩]
def state21 : List Endpoint := [⟨38, true, (28059/100000)⟩, ⟨39, true, (421489/1000000)⟩, ⟨13, true, (26511/62500)⟩, ⟨178, true, (72101/500000)⟩, ⟨369, true, (109519/1000000)⟩, ⟨568, true, (108891/500000)⟩, ⟨567, true, (1523/10000)⟩, ⟨47, true, (130611/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 15, [95, 9, 8], ⟨45, true, (448529/1000000)⟩⟩, ⟨.polynomial 16, [96, 35, 13], ⟨14, true, (91429/200000)⟩⟩, ⟨.polynomial 19, [42, 90, 21], ⟨235, true, (14673/31250)⟩⟩, ⟨.polynomial 20, [13, 91, 11], ⟨245, true, (111191/250000)⟩⟩, ⟨.polynomial 22, [92, 43, 10], ⟨257, true, (379453/1000000)⟩⟩, ⟨.polynomial 23, [87, 85, 8], ⟨138, true, (165101/500000)⟩⟩, ⟨.polynomial 24, [27, 67], ⟨268, true, (2567/15625)⟩⟩, ⟨.polynomial 25, [5, 74], ⟨15, true, (74403/500000)⟩⟩]
def state22 : List Endpoint := [⟨15, true, (74403/500000)⟩, ⟨268, true, (2567/15625)⟩, ⟨138, true, (165101/500000)⟩, ⟨257, true, (379453/1000000)⟩, ⟨245, true, (111191/250000)⟩, ⟨235, true, (14673/31250)⟩, ⟨14, true, (91429/200000)⟩, ⟨45, true, (448529/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 27, [29, 43], ⟨358, true, (151581/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [79, 28, 18, 23, 27, 94, 87], ⟨468, true, (1557/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,6, false⟩, [78, 90, 103, 30, 105, 32, 0], ⟨467, true, (813/6250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [78, 19, 20, 106, 112, 103, 8], ⟨236, true, (90999/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,7, false⟩, [79, 20, 21, 107, 45, 102, 7], ⟨267, true, (33781/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [79, 25, 47, 108, 106, 88, 16], ⟨678, true, (99323/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [79, 25, 27, 48, 41, 90, 88], ⟨469, true, (42471/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [78, 34, 103, 3, 111, 16, 32], ⟨69, true, (4193/31250)⟩⟩]
def state23 : List Endpoint := [⟨69, true, (4193/31250)⟩, ⟨469, true, (42471/250000)⟩, ⟨678, true, (99323/1000000)⟩, ⟨267, true, (33781/250000)⟩, ⟨236, true, (90999/500000)⟩, ⟨467, true, (813/6250)⟩, ⟨468, true, (1557/15625)⟩, ⟨358, true, (151581/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨69, true, (4193/31250)⟩, ⟨469, true, (42471/250000)⟩, ⟨678, true, (99323/1000000)⟩, ⟨267, true, (33781/250000)⟩, ⟨236, true, (90999/500000)⟩, ⟨467, true, (813/6250)⟩, ⟨468, true, (1557/15625)⟩, ⟨358, true, (151581/1000000)⟩, ⟨15, true, (74403/500000)⟩, ⟨268, true, (2567/15625)⟩, ⟨138, true, (165101/500000)⟩, ⟨245, true, (111191/250000)⟩, ⟨14, true, (91429/200000)⟩, ⟨45, true, (448529/1000000)⟩, ⟨38, true, (28059/100000)⟩, ⟨13, true, (26511/62500)⟩, ⟨178, true, (72101/500000)⟩, ⟨568, true, (108891/500000)⟩, ⟨567, true, (1523/10000)⟩, ⟨47, true, (130611/1000000)⟩, ⟨456, true, (106821/500000)⟩, ⟨246, true, (69061/500000)⟩, ⟨146, true, (53041/250000)⟩, ⟨36, true, (35839/200000)⟩, ⟨126, true, (30697/250000)⟩, ⟨356, true, (39111/200000)⟩, ⟨145, false, (31657/55000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨247, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 19, 21, 22, 23, 24, 26, 28, 30, 31, 35, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 3,5, true⟩, [33, 25, 58, 4, 33], ⟨356, false, (477991/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [31, 21, 59, 22, 69, 13, 9], ⟨16, true, (153251/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,4, true⟩, [32, 22, 60, 23, 36, 31], ⟨346, false, (277069/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [0, 8, 54, 59, 74, 73, 70], ⟨27, true, (104357/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,3, false⟩, [31, 20, 54, 56, 19, 18], ⟨37, true, (9499/100000)⟩⟩, ⟨.polynomial 28, [0, 24, 61], ⟨34, true, (318601/1000000)⟩⟩, ⟨.polynomial 29, [29, 4, 59], ⟨13, true, (212723/500000)⟩⟩, ⟨.polynomial 54, [2, 70, 57], ⟨38, true, (28099/100000)⟩⟩]
def state24 : List Endpoint := [⟨38, true, (28099/100000)⟩, ⟨13, true, (212723/500000)⟩, ⟨34, true, (318601/1000000)⟩, ⟨37, true, (9499/100000)⟩, ⟨27, true, (104357/1000000)⟩, ⟨346, false, (277069/500000)⟩, ⟨16, true, (153251/1000000)⟩, ⟨356, false, (477991/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 30, [73, 6, 30], ⟨14, true, (91683/200000)⟩⟩, ⟨.polynomial 31, [74, 9, 10], ⟨49, true, (19853/50000)⟩⟩, ⟨.polynomial 32, [14, 68, 35], ⟨235, true, (470553/1000000)⟩⟩, ⟨.polynomial 33, [15, 35, 64], ⟨123, true, (198893/500000)⟩⟩, ⟨.polynomial 34, [70, 15, 30], ⟨257, true, (47553/125000)⟩⟩, ⟨.polynomial 35, [71, 22, 30], ⟨258, true, (47507/100000)⟩⟩, ⟨.polynomial 36, [70, 65, 19], ⟨346, true, (3951/12500)⟩⟩, ⟨.polynomial 37, [66, 65, 17], ⟨368, true, (285323/1000000)⟩⟩]
def state25 : List Endpoint := [⟨368, true, (285323/1000000)⟩, ⟨346, true, (3951/12500)⟩, ⟨258, true, (47507/100000)⟩, ⟨257, true, (47553/125000)⟩, ⟨123, true, (198893/500000)⟩, ⟨235, true, (470553/1000000)⟩, ⟨49, true, (19853/50000)⟩, ⟨14, true, (91683/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 51, [9, 66, 8, 68, 43], ⟨37, true, (19043/200000)⟩⟩, ⟨.polynomial 0, [71, 1, 24, 70, 44], ⟨356, true, (48983/250000)⟩⟩, ⟨.polynomial 38, [12, 66, 31, 73, 47], ⟨48, true, (123949/1000000)⟩⟩, ⟨.polynomial 55, [32, 62, 27, 66, 45], ⟨59, true, (48257/500000)⟩⟩, ⟨.polynomial 56, [28, 73, 18, 74, 59], ⟨156, true, (119519/1000000)⟩⟩, ⟨.polynomial 41, [80, 86, 0, 91, 79, 12, 58], ⟨126, true, (30869/250000)⟩⟩, ⟨.polynomial 3, [16, 80, 7, 91, 87, 11, 52], ⟨36, true, (35993/200000)⟩⟩, ⟨.polynomial 42, [88, 9, 29, 92, 4, 81, 53], ⟨68, true, (5197/50000)⟩⟩]
def state26 : List Endpoint := [⟨68, true, (5197/50000)⟩, ⟨36, true, (35993/200000)⟩, ⟨126, true, (30869/250000)⟩, ⟨156, true, (119519/1000000)⟩, ⟨59, true, (48257/500000)⟩, ⟨48, true, (123949/1000000)⟩, ⟨356, true, (48983/250000)⟩, ⟨37, true, (19043/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 5, [81, 82, 77, 35, 9, 83, 57], ⟨146, true, (53201/250000)⟩⟩, ⟨.polynomial 6, [78, 11, 9, 84, 35, 83, 58], ⟨168, true, (194649/1000000)⟩⟩, ⟨.polynomial 8, [96, 79, 91, 14, 93, 83, 65], ⟨246, true, (69249/500000)⟩⟩, ⟨.polynomial 9, [96, 80, 85, 20, 94, 81, 59], ⟨56, true, (28479/200000)⟩⟩, ⟨.polynomial 10, [41, 81, 0, 85, 93, 82, 67], ⟨456, true, (214577/1000000)⟩⟩, ⟨.polynomial 44, [74, 22, 92, 86, 10, 81, 56], ⟨47, true, (131253/1000000)⟩⟩, ⟨.polynomial 45, [88, 82, 33, 84, 17, 83, 62], ⟨567, true, (38401/250000)⟩⟩, ⟨.polynomial 46, [89, 41, 40, 85, 17, 84, 63], ⟨568, true, (2739/12500)⟩⟩]
def state27 : List Endpoint := [⟨568, true, (2739/12500)⟩, ⟨567, true, (38401/250000)⟩, ⟨47, true, (131253/1000000)⟩, ⟨456, true, (214577/1000000)⟩, ⟨56, true, (28479/200000)⟩, ⟨246, true, (69249/500000)⟩, ⟨168, true, (194649/1000000)⟩, ⟨146, true, (53201/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨568, true, (2739/12500)⟩, ⟨567, true, (38401/250000)⟩, ⟨47, true, (131253/1000000)⟩, ⟨456, true, (214577/1000000)⟩, ⟨56, true, (28479/200000)⟩, ⟨246, true, (69249/500000)⟩, ⟨168, true, (194649/1000000)⟩, ⟨146, true, (53201/250000)⟩, ⟨68, true, (5197/50000)⟩, ⟨36, true, (35993/200000)⟩, ⟨126, true, (30869/250000)⟩, ⟨59, true, (48257/500000)⟩, ⟨48, true, (123949/1000000)⟩, ⟨356, true, (48983/250000)⟩, ⟨37, true, (19043/200000)⟩, ⟨368, true, (285323/1000000)⟩, ⟨346, true, (3951/12500)⟩, ⟨49, true, (19853/50000)⟩, ⟨14, true, (91683/200000)⟩, ⟨13, true, (212723/500000)⟩, ⟨27, true, (104357/1000000)⟩, ⟨16, true, (153251/1000000)⟩, ⟨356, false, (477991/1000000)⟩, ⟨69, true, (4193/31250)⟩, ⟨267, true, (33781/250000)⟩, ⟨236, true, (90999/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨247, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 22, 23, 25, 28, 30, 31, 32, 35, 36, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 47, [46, 9, 64, 16, 17, 53, 36], ⟨369, true, (22061/200000)⟩⟩, ⟨.polynomial 48, [58, 64, 19, 51, 20, 46, 42], ⟨178, true, (453/3125)⟩⟩, ⟨.polynomial 52, [11, 23, 55], ⟨13, true, (53277/125000)⟩⟩, ⟨.polynomial 14, [12, 26, 2], ⟨39, true, (212223/500000)⟩⟩, ⟨.polynomial 53, [18, 67, 54], ⟨38, true, (56243/200000)⟩⟩, ⟨.polynomial 15, [70, 9, 8], ⟨45, true, (112493/250000)⟩⟩, ⟨.polynomial 16, [71, 27, 13], ⟨14, true, (91811/200000)⟩⟩, ⟨.polynomial 19, [32, 65, 20], ⟨235, true, (47093/100000)⟩⟩]
def state28 : List Endpoint := [⟨235, true, (47093/100000)⟩, ⟨14, true, (91811/200000)⟩, ⟨45, true, (112493/250000)⟩, ⟨38, true, (56243/200000)⟩, ⟨39, true, (212223/500000)⟩, ⟨13, true, (53277/125000)⟩, ⟨178, true, (453/3125)⟩, ⟨369, true, (22061/200000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 20, [13, 66, 11], ⟨245, true, (17843/40000)⟩⟩, ⟨.polynomial 22, [67, 33, 10], ⟨257, true, (11929/31250)⟩⟩, ⟨.polynomial 23, [62, 60, 8], ⟨138, true, (4137/12500)⟩⟩, ⟨.polynomial 24, [26, 42], ⟨268, true, (82221/500000)⟩⟩, ⟨.polynomial 25, [5, 49], ⟨15, true, (37357/250000)⟩⟩, ⟨.polynomial 27, [28, 35], ⟨358, true, (152007/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [54, 27, 18, 23, 26, 69, 62], ⟨468, true, (49959/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,6, false⟩, [53, 65, 78, 29, 80, 31, 0], ⟨467, true, (32547/250000)⟩⟩]
def state29 : List Endpoint := [⟨467, true, (32547/250000)⟩, ⟨468, true, (49959/500000)⟩, ⟨358, true, (152007/1000000)⟩, ⟨15, true, (37357/250000)⟩, ⟨268, true, (82221/500000)⟩, ⟨138, true, (4137/12500)⟩, ⟨257, true, (11929/31250)⟩, ⟨245, true, (17843/40000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [53, 19, 20, 81, 87, 78, 8], ⟨236, true, (182323/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,7, false⟩, [54, 20, 21, 82, 37, 77, 7], ⟨267, true, (135447/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [54, 25, 39, 83, 81, 63, 16], ⟨678, true, (99417/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [54, 25, 27, 40, 36, 65, 63], ⟨469, true, (429/2500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [53, 33, 78, 3, 86, 16, 31], ⟨69, true, (134787/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,5, true⟩, [54, 34, 79, 4, 54], ⟨356, false, (238833/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [52, 25, 80, 27, 90, 15, 9], ⟨16, true, (2401/15625)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,3, false⟩, [50, 21, 73, 75, 20, 18], ⟨37, true, (95349/1000000)⟩⟩]
def state30 : List Endpoint := [⟨37, true, (95349/1000000)⟩, ⟨16, true, (2401/15625)⟩, ⟨356, false, (238833/500000)⟩, ⟨69, true, (134787/1000000)⟩, ⟨469, true, (429/2500)⟩, ⟨678, true, (99417/1000000)⟩, ⟨267, true, (135447/1000000)⟩, ⟨236, true, (182323/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 28, [0, 26, 80], ⟨34, true, (159801/500000)⟩⟩, ⟨.polynomial 29, [34, 2, 78], ⟨13, true, (426629/1000000)⟩⟩, ⟨.polynomial 54, [2, 89, 76], ⟨38, true, (281349/1000000)⟩⟩, ⟨.polynomial 30, [92, 4, 34], ⟨14, true, (114867/250000)⟩⟩, ⟨.polynomial 31, [93, 7, 8], ⟨49, true, (399387/1000000)⟩⟩, ⟨.polynomial 32, [12, 87, 42], ⟨235, true, (94251/200000)⟩⟩, ⟨.polynomial 33, [13, 40, 83], ⟨123, true, (398799/1000000)⟩⟩, ⟨.polynomial 34, [89, 13, 32], ⟨257, true, (382051/1000000)⟩⟩]
def state31 : List Endpoint := [⟨257, true, (382051/1000000)⟩, ⟨123, true, (398799/1000000)⟩, ⟨235, true, (94251/200000)⟩, ⟨49, true, (399387/1000000)⟩, ⟨14, true, (114867/250000)⟩, ⟨38, true, (281349/1000000)⟩, ⟨13, true, (426629/1000000)⟩, ⟨34, true, (159801/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨257, true, (382051/1000000)⟩, ⟨123, true, (398799/1000000)⟩, ⟨235, true, (94251/200000)⟩, ⟨49, true, (399387/1000000)⟩, ⟨14, true, (114867/250000)⟩, ⟨38, true, (281349/1000000)⟩, ⟨13, true, (426629/1000000)⟩, ⟨34, true, (159801/500000)⟩, ⟨16, true, (2401/15625)⟩, ⟨356, false, (238833/500000)⟩, ⟨678, true, (99417/1000000)⟩, ⟨267, true, (135447/1000000)⟩, ⟨236, true, (182323/1000000)⟩, ⟨467, true, (32547/250000)⟩, ⟨468, true, (49959/500000)⟩, ⟨358, true, (152007/1000000)⟩, ⟨15, true, (37357/250000)⟩, ⟨268, true, (82221/500000)⟩, ⟨138, true, (4137/12500)⟩, ⟨245, true, (17843/40000)⟩, ⟨45, true, (112493/250000)⟩, ⟨568, true, (2739/12500)⟩, ⟨27, true, (104357/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨247, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 26, 32, 52, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 35, [55, 17, 21], ⟨258, true, (238281/500000)⟩⟩, ⟨.polynomial 36, [54, 49, 14], ⟨346, true, (79047/250000)⟩⟩, ⟨.polynomial 37, [50, 49, 12], ⟨368, true, (285417/1000000)⟩⟩, ⟨.polynomial 51, [9, 50, 8, 52, 27], ⟨37, true, (95423/1000000)⟩⟩, ⟨.polynomial 0, [55, 1, 19, 54, 28], ⟨356, true, (196047/1000000)⟩⟩, ⟨.polynomial 38, [12, 50, 25, 57, 31], ⟨48, true, (15543/125000)⟩⟩, ⟨.polynomial 55, [26, 46, 22, 50, 29], ⟨59, true, (6053/62500)⟩⟩, ⟨.polynomial 56, [23, 57, 15, 58, 43], ⟨156, true, (1873/15625)⟩⟩]
def state32 : List Endpoint := [⟨156, true, (1873/15625)⟩, ⟨59, true, (6053/62500)⟩, ⟨48, true, (15543/125000)⟩, ⟨356, true, (196047/1000000)⟩, ⟨37, true, (95423/1000000)⟩, ⟨368, true, (285417/1000000)⟩, ⟨346, true, (79047/250000)⟩, ⟨258, true, (238281/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 41, [64, 70, 0, 75, 63, 12, 42], ⟨126, true, (123701/1000000)⟩⟩, ⟨.polynomial 3, [16, 64, 7, 75, 71, 11, 36], ⟨36, true, (180219/1000000)⟩⟩, ⟨.polynomial 42, [72, 9, 24, 76, 4, 65, 37], ⟨68, true, (52129/500000)⟩⟩, ⟨.polynomial 5, [65, 66, 61, 30, 9, 67, 41], ⟨146, true, (106501/500000)⟩⟩, ⟨.polynomial 6, [62, 11, 9, 68, 30, 67, 42], ⟨168, true, (97479/500000)⟩⟩, ⟨.polynomial 8, [80, 63, 75, 14, 77, 67, 49], ⟨246, true, (1733/12500)⟩⟩, ⟨.polynomial 9, [80, 64, 69, 20, 78, 65, 43], ⟨56, true, (71281/500000)⟩⟩, ⟨.polynomial 10, [35, 65, 0, 69, 77, 66, 51], ⟨456, true, (26861/125000)⟩⟩]
def state33 : List Endpoint := [⟨456, true, (26861/125000)⟩, ⟨56, true, (71281/500000)⟩, ⟨246, true, (1733/12500)⟩, ⟨168, true, (97479/500000)⟩, ⟨146, true, (106501/500000)⟩, ⟨68, true, (52129/500000)⟩, ⟨36, true, (180219/1000000)⟩, ⟨126, true, (123701/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 44, [58, 22, 76, 70, 10, 65, 40], ⟨47, true, (26293/200000)⟩⟩, ⟨.polynomial 45, [72, 66, 28, 68, 17, 67, 46], ⟨567, true, (154041/1000000)⟩⟩, ⟨.polynomial 46, [73, 36, 35, 69, 17, 68, 47], ⟨568, true, (13721/62500)⟩⟩, ⟨.polynomial 48, [73, 79, 23, 66, 25, 61, 57], ⟨178, true, (18151/125000)⟩⟩, ⟨.polynomial 52, [10, 28, 70], ⟨13, true, (426883/1000000)⟩⟩, ⟨.polynomial 53, [17, 81, 68], ⟨38, true, (281423/1000000)⟩⟩, ⟨.polynomial 15, [84, 7, 6], ⟨45, true, (9009/20000)⟩⟩, ⟨.polynomial 16, [85, 31, 11], ⟨14, true, (229833/500000)⟩⟩]
def state34 : List Endpoint := [⟨14, true, (229833/500000)⟩, ⟨45, true, (9009/20000)⟩, ⟨38, true, (281423/1000000)⟩, ⟨13, true, (426883/1000000)⟩, ⟨178, true, (18151/125000)⟩, ⟨568, true, (13721/62500)⟩, ⟨567, true, (154041/1000000)⟩, ⟨47, true, (26293/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 19, [36, 79, 19], ⟨235, true, (47137/100000)⟩⟩, ⟨.polynomial 20, [11, 80, 9], ⟨245, true, (6977/15625)⟩⟩, ⟨.polynomial 22, [81, 37, 8], ⟨257, true, (47811/125000)⟩⟩, ⟨.polynomial 23, [76, 74, 7], ⟨138, true, (41401/125000)⟩⟩, ⟨.polynomial 24, [25, 56], ⟨268, true, (10281/62500)⟩⟩, ⟨.polynomial 25, [5, 63], ⟨15, true, (149627/1000000)⟩⟩, ⟨.polynomial 27, [27, 39], ⟨358, true, (38037/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [68, 26, 16, 21, 25, 83, 76], ⟨468, true, (10001/100000)⟩⟩]
def state35 : List Endpoint := [⟨468, true, (10001/100000)⟩, ⟨358, true, (38037/250000)⟩, ⟨15, true, (149627/1000000)⟩, ⟨268, true, (10281/62500)⟩, ⟨138, true, (41401/125000)⟩, ⟨257, true, (47811/125000)⟩, ⟨245, true, (6977/15625)⟩, ⟨235, true, (47137/100000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,8), 7, 4,6, false⟩, [67, 79, 92, 28, 94, 30, 0], ⟨467, true, (130223/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [67, 17, 18, 95, 101, 92, 8], ⟨236, true, (182427/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,7, false⟩, [68, 18, 19, 96, 56, 91, 7], ⟨267, true, (67777/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [68, 23, 43, 97, 95, 77, 15], ⟨678, true, (12431/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [68, 23, 25, 44, 39, 79, 77], ⟨469, true, (172327/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,5, true⟩, [67, 32, 92, 3, 67], ⟨356, false, (238781/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [65, 22, 93, 24, 103, 14, 8], ⟨16, true, (76899/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [66, 23, 94, 25, 102, 42, 32], ⟨69, true, (33767/250000)⟩⟩]
def state36 : List Endpoint := [⟨69, true, (33767/250000)⟩, ⟨16, true, (76899/500000)⟩, ⟨356, false, (238781/500000)⟩, ⟨469, true, (172327/1000000)⟩, ⟨678, true, (12431/125000)⟩, ⟨267, true, (67777/500000)⟩, ⟨236, true, (182427/1000000)⟩, ⟨467, true, (130223/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨69, true, (33767/250000)⟩, ⟨16, true, (76899/500000)⟩, ⟨356, false, (238781/500000)⟩, ⟨469, true, (172327/1000000)⟩, ⟨678, true, (12431/125000)⟩, ⟨267, true, (67777/500000)⟩, ⟨236, true, (182427/1000000)⟩, ⟨467, true, (130223/1000000)⟩, ⟨468, true, (10001/100000)⟩, ⟨358, true, (38037/250000)⟩, ⟨15, true, (149627/1000000)⟩, ⟨268, true, (10281/62500)⟩, ⟨138, true, (41401/125000)⟩, ⟨245, true, (6977/15625)⟩, ⟨45, true, (9009/20000)⟩, ⟨38, true, (281423/1000000)⟩, ⟨13, true, (426883/1000000)⟩, ⟨178, true, (18151/125000)⟩, ⟨568, true, (13721/62500)⟩, ⟨567, true, (154041/1000000)⟩, ⟨47, true, (26293/200000)⟩, ⟨456, true, (26861/125000)⟩, ⟨246, true, (1733/12500)⟩, ⟨146, true, (106501/500000)⟩, ⟨36, true, (180219/1000000)⟩, ⟨126, true, (123701/1000000)⟩, ⟨356, true, (196047/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨247, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 30, 31, 35, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 3,4, true⟩, [31, 21, 59, 22, 35, 30], ⟨346, false, (22163/40000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [0, 8, 53, 58, 73, 72, 69], ⟨27, true, (52179/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,3, false⟩, [30, 19, 53, 55, 18, 17], ⟨37, true, (95467/1000000)⟩⟩, ⟨.polynomial 28, [0, 23, 60], ⟨34, true, (79983/250000)⟩⟩, ⟨.polynomial 29, [28, 5, 58], ⟨13, true, (427017/1000000)⟩⟩, ⟨.polynomial 54, [2, 69, 56], ⟨38, true, (281467/1000000)⟩⟩, ⟨.polynomial 30, [72, 7, 29], ⟨14, true, (2299/5000)⟩⟩, ⟨.polynomial 31, [73, 7, 10], ⟨49, true, (80079/200000)⟩⟩]
def state37 : List Endpoint := [⟨49, true, (80079/200000)⟩, ⟨14, true, (2299/5000)⟩, ⟨38, true, (281467/1000000)⟩, ⟨13, true, (427017/1000000)⟩, ⟨34, true, (79983/250000)⟩, ⟨37, true, (95467/1000000)⟩, ⟨27, true, (52179/500000)⟩, ⟨346, false, (22163/40000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 32, [14, 67, 34], ⟨235, true, (235737/500000)⟩⟩, ⟨.polynomial 33, [15, 34, 63], ⟨123, true, (49891/125000)⟩⟩, ⟨.polynomial 34, [69, 15, 29], ⟨257, true, (76519/200000)⟩⟩, ⟨.polynomial 35, [70, 22, 29], ⟨258, true, (59629/125000)⟩⟩, ⟨.polynomial 36, [69, 64, 19], ⟨346, true, (316223/1000000)⟩⟩, ⟨.polynomial 37, [65, 64, 17], ⟨368, true, (35681/125000)⟩⟩, ⟨.polynomial 51, [9, 65, 8, 67, 42], ⟨37, true, (95491/1000000)⟩⟩, ⟨.polynomial 0, [70, 1, 24, 69, 43], ⟨356, true, (39217/200000)⟩⟩]
def state38 : List Endpoint := [⟨356, true, (39217/200000)⟩, ⟨37, true, (95491/1000000)⟩, ⟨368, true, (35681/125000)⟩, ⟨346, true, (316223/1000000)⟩, ⟨258, true, (59629/125000)⟩, ⟨257, true, (76519/200000)⟩, ⟨123, true, (49891/125000)⟩, ⟨235, true, (235737/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 38, [12, 65, 30, 72, 46], ⟨48, true, (62237/500000)⟩⟩, ⟨.polynomial 55, [31, 61, 27, 65, 44], ⟨59, true, (96957/1000000)⟩⟩, ⟨.polynomial 56, [28, 72, 19, 73, 58], ⟨156, true, (59993/500000)⟩⟩, ⟨.polynomial 41, [79, 85, 0, 90, 78, 12, 57], ⟨126, true, (30943/250000)⟩⟩, ⟨.polynomial 3, [16, 79, 7, 90, 86, 11, 51], ⟨36, true, (90151/500000)⟩⟩, ⟨.polynomial 42, [87, 9, 29, 91, 4, 80, 52], ⟨68, true, (2609/25000)⟩⟩, ⟨.polynomial 5, [80, 81, 76, 35, 9, 82, 56], ⟨146, true, (213069/1000000)⟩⟩, ⟨.polynomial 6, [77, 11, 9, 83, 35, 82, 57], ⟨168, true, (195057/1000000)⟩⟩]
def state39 : List Endpoint := [⟨168, true, (195057/1000000)⟩, ⟨146, true, (213069/1000000)⟩, ⟨68, true, (2609/25000)⟩, ⟨36, true, (90151/500000)⟩, ⟨126, true, (30943/250000)⟩, ⟨156, true, (59993/500000)⟩, ⟨59, true, (96957/1000000)⟩, ⟨48, true, (62237/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 8, [95, 78, 90, 14, 92, 82, 64], ⟨246, true, (138687/1000000)⟩⟩, ⟨.polynomial 9, [95, 79, 84, 20, 93, 80, 58], ⟨56, true, (142617/1000000)⟩⟩, ⟨.polynomial 10, [40, 80, 0, 84, 92, 81, 66], ⟨456, true, (214991/1000000)⟩⟩, ⟨.polynomial 44, [73, 22, 91, 85, 10, 80, 55], ⟨47, true, (26307/200000)⟩⟩, ⟨.polynomial 45, [87, 81, 33, 83, 17, 82, 61], ⟨567, true, (154187/1000000)⟩⟩, ⟨.polynomial 46, [88, 41, 40, 84, 17, 83, 62], ⟨568, true, (27459/125000)⟩⟩, ⟨.polynomial 48, [88, 94, 23, 81, 25, 76, 72], ⟨178, true, (18161/125000)⟩⟩, ⟨.polynomial 52, [10, 32, 85], ⟨13, true, (4271/10000)⟩⟩]
def state40 : List Endpoint := [⟨13, true, (4271/10000)⟩, ⟨178, true, (18161/125000)⟩, ⟨568, true, (27459/125000)⟩, ⟨567, true, (154187/1000000)⟩, ⟨47, true, (26307/200000)⟩, ⟨456, true, (214991/1000000)⟩, ⟨56, true, (142617/1000000)⟩, ⟨246, true, (138687/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨13, true, (4271/10000)⟩, ⟨178, true, (18161/125000)⟩, ⟨568, true, (27459/125000)⟩, ⟨567, true, (154187/1000000)⟩, ⟨47, true, (26307/200000)⟩, ⟨456, true, (214991/1000000)⟩, ⟨56, true, (142617/1000000)⟩, ⟨246, true, (138687/1000000)⟩, ⟨168, true, (195057/1000000)⟩, ⟨146, true, (213069/1000000)⟩, ⟨68, true, (2609/25000)⟩, ⟨36, true, (90151/500000)⟩, ⟨126, true, (30943/250000)⟩, ⟨59, true, (96957/1000000)⟩, ⟨48, true, (62237/500000)⟩, ⟨356, true, (39217/200000)⟩, ⟨37, true, (95491/1000000)⟩, ⟨368, true, (35681/125000)⟩, ⟨346, true, (316223/1000000)⟩, ⟨49, true, (80079/200000)⟩, ⟨27, true, (52179/500000)⟩, ⟨16, true, (76899/500000)⟩, ⟨356, false, (238781/500000)⟩, ⟨267, true, (67777/500000)⟩, ⟨236, true, (182427/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨247, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 24, 30, 33, 34, 37, 38, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 53, [16, 62, 49], ⟨38, true, (281491/1000000)⟩⟩, ⟨.polynomial 15, [65, 7, 6], ⟨45, true, (28163/62500)⟩⟩, ⟨.polynomial 16, [66, 23, 11], ⟨14, true, (459867/1000000)⟩⟩, ⟨.polynomial 19, [27, 60, 18], ⟨235, true, (58939/125000)⟩⟩, ⟨.polynomial 20, [11, 61, 9], ⟨245, true, (223339/500000)⟩⟩, ⟨.polynomial 22, [62, 28, 8], ⟨257, true, (382741/1000000)⟩⟩, ⟨.polynomial 23, [57, 55, 7], ⟨138, true, (41411/125000)⟩⟩, ⟨.polynomial 24, [24, 37], ⟨268, true, (82257/500000)⟩⟩]
def state41 : List Endpoint := [⟨268, true, (82257/500000)⟩, ⟨138, true, (41411/125000)⟩, ⟨257, true, (382741/1000000)⟩, ⟨245, true, (223339/500000)⟩, ⟨235, true, (58939/125000)⟩, ⟨14, true, (459867/1000000)⟩, ⟨45, true, (28163/62500)⟩, ⟨38, true, (281491/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 25, [5, 44], ⟨15, true, (37423/250000)⟩⟩, ⟨.polynomial 27, [26, 31], ⟨358, true, (152193/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [49, 25, 16, 21, 24, 64, 57], ⟨468, true, (100041/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,6, false⟩, [48, 60, 73, 27, 75, 29, 0], ⟨467, true, (26047/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [48, 17, 18, 76, 82, 73, 8], ⟨236, true, (182461/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,7, false⟩, [49, 18, 19, 77, 33, 72, 7], ⟨267, true, (13559/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [49, 23, 35, 78, 76, 58, 15], ⟨678, true, (99457/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [49, 23, 25, 36, 34, 60, 58], ⟨469, true, (43157/250000)⟩⟩]
def state42 : List Endpoint := [⟨469, true, (43157/250000)⟩, ⟨678, true, (99457/1000000)⟩, ⟨267, true, (13559/100000)⟩, ⟨236, true, (182461/1000000)⟩, ⟨467, true, (26047/200000)⟩, ⟨468, true, (100041/1000000)⟩, ⟨358, true, (152193/1000000)⟩, ⟨15, true, (37423/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 3,5, true⟩, [48, 31, 73, 3, 48], ⟨356, false, (59691/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [46, 22, 74, 24, 84, 14, 8], ⟨16, true, (76921/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [47, 23, 75, 25, 83, 37, 31], ⟨69, true, (67613/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,3, false⟩, [45, 20, 68, 70, 19, 18], ⟨37, true, (19101/200000)⟩⟩, ⟨.polynomial 28, [0, 24, 75], ⟨34, true, (8001/25000)⟩⟩, ⟨.polynomial 29, [32, 3, 73], ⟨13, true, (53393/125000)⟩⟩, ⟨.polynomial 54, [2, 84, 71], ⟨38, true, (56301/200000)⟩⟩, ⟨.polynomial 30, [87, 5, 32], ⟨14, true, (459911/1000000)⟩⟩]
def state43 : List Endpoint := [⟨14, true, (459911/1000000)⟩, ⟨38, true, (56301/200000)⟩, ⟨13, true, (53393/125000)⟩, ⟨34, true, (8001/25000)⟩, ⟨37, true, (19101/200000)⟩, ⟨69, true, (67613/500000)⟩, ⟨16, true, (76921/500000)⟩, ⟨356, false, (59691/125000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 31, [88, 5, 8], ⟨49, true, (200427/500000)⟩⟩, ⟨.polynomial 32, [12, 82, 40], ⟨235, true, (235773/500000)⟩⟩, ⟨.polynomial 33, [13, 38, 78], ⟨123, true, (399233/1000000)⟩⟩, ⟨.polynomial 34, [84, 13, 30], ⟨257, true, (382777/1000000)⟩⟩, ⟨.polynomial 35, [85, 20, 30], ⟨258, true, (238593/500000)⟩⟩, ⟨.polynomial 36, [84, 79, 17], ⟨346, true, (63247/200000)⟩⟩, ⟨.polynomial 37, [80, 79, 15], ⟨368, true, (285457/1000000)⟩⟩, ⟨.polynomial 51, [9, 80, 8, 82, 57], ⟨37, true, (95513/1000000)⟩⟩]
def state44 : List Endpoint := [⟨37, true, (95513/1000000)⟩, ⟨368, true, (285457/1000000)⟩, ⟨346, true, (63247/200000)⟩, ⟨258, true, (238593/500000)⟩, ⟨257, true, (382777/1000000)⟩, ⟨123, true, (399233/1000000)⟩, ⟨235, true, (235773/500000)⟩, ⟨49, true, (200427/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨37, true, (95513/1000000)⟩, ⟨368, true, (285457/1000000)⟩, ⟨346, true, (63247/200000)⟩, ⟨258, true, (238593/500000)⟩, ⟨257, true, (382777/1000000)⟩, ⟨123, true, (399233/1000000)⟩, ⟨235, true, (235773/500000)⟩, ⟨49, true, (200427/500000)⟩, ⟨14, true, (459911/1000000)⟩, ⟨13, true, (53393/125000)⟩, ⟨34, true, (8001/25000)⟩, ⟨16, true, (76921/500000)⟩, ⟨356, false, (59691/125000)⟩, ⟨267, true, (13559/100000)⟩, ⟨236, true, (182461/1000000)⟩, ⟨468, true, (100041/1000000)⟩, ⟨358, true, (152193/1000000)⟩, ⟨15, true, (37423/250000)⟩, ⟨268, true, (82257/500000)⟩, ⟨138, true, (41411/125000)⟩, ⟨245, true, (223339/500000)⟩, ⟨45, true, (28163/62500)⟩, ⟨27, true, (52179/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨247, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 14, 15, 18, 19, 21, 22, 23, 24, 25, 27, 30, 52, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 0, [51, 1, 16, 50, 24], ⟨356, true, (196097/1000000)⟩⟩, ⟨.polynomial 38, [11, 46, 22, 53, 27], ⟨48, true, (124517/1000000)⟩⟩, ⟨.polynomial 55, [23, 42, 19, 46, 25], ⟨59, true, (96993/1000000)⟩⟩, ⟨.polynomial 56, [20, 53, 14, 54, 39], ⟨156, true, (15003/125000)⟩⟩, ⟨.polynomial 41, [60, 66, 0, 71, 59, 12, 38], ⟨126, true, (30949/250000)⟩⟩, ⟨.polynomial 3, [15, 60, 7, 71, 67, 11, 32], ⟨36, true, (180329/1000000)⟩⟩, ⟨.polynomial 42, [68, 9, 21, 72, 4, 61, 33], ⟨68, true, (52197/500000)⟩⟩, ⟨.polynomial 5, [61, 62, 57, 27, 9, 63, 37], ⟨146, true, (53273/250000)⟩⟩]
def state45 : List Endpoint := [⟨146, true, (53273/250000)⟩, ⟨68, true, (52197/500000)⟩, ⟨36, true, (180329/1000000)⟩, ⟨126, true, (30949/250000)⟩, ⟨156, true, (15003/125000)⟩, ⟨59, true, (96993/1000000)⟩, ⟨48, true, (124517/1000000)⟩, ⟨356, true, (196097/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 6, [58, 11, 9, 64, 27, 63, 38], ⟨168, true, (195089/1000000)⟩⟩, ⟨.polynomial 8, [76, 59, 71, 14, 73, 63, 45], ⟨246, true, (69351/500000)⟩⟩, ⟨.polynomial 9, [76, 60, 65, 19, 74, 61, 39], ⟨56, true, (28527/200000)⟩⟩, ⟨.polynomial 10, [32, 61, 0, 65, 73, 62, 47], ⟨456, true, (8601/40000)⟩⟩, ⟨.polynomial 44, [54, 21, 72, 66, 10, 61, 36], ⟨47, true, (65779/500000)⟩⟩, ⟨.polynomial 45, [68, 62, 26, 64, 17, 63, 42], ⟨567, true, (30847/200000)⟩⟩, ⟨.polynomial 46, [69, 33, 32, 65, 17, 64, 43], ⟨568, true, (54929/250000)⟩⟩, ⟨.polynomial 48, [69, 75, 23, 62, 24, 57, 53], ⟨178, true, (72657/500000)⟩⟩]
def state46 : List Endpoint := [⟨178, true, (72657/500000)⟩, ⟨568, true, (54929/250000)⟩, ⟨567, true, (30847/200000)⟩, ⟨47, true, (65779/500000)⟩, ⟨456, true, (8601/40000)⟩, ⟨56, true, (28527/200000)⟩, ⟨246, true, (69351/500000)⟩, ⟨168, true, (195089/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 52, [10, 27, 66], ⟨13, true, (427171/1000000)⟩⟩, ⟨.polynomial 53, [17, 77, 64], ⟨38, true, (281513/1000000)⟩⟩, ⟨.polynomial 15, [80, 7, 6], ⟨45, true, (22533/50000)⟩⟩, ⟨.polynomial 16, [81, 30, 11], ⟨14, true, (229967/500000)⟩⟩, ⟨.polynomial 19, [34, 75, 19], ⟨235, true, (235779/500000)⟩⟩, ⟨.polynomial 20, [11, 76, 9], ⟨245, true, (446727/1000000)⟩⟩, ⟨.polynomial 22, [77, 35, 8], ⟨257, true, (15313/40000)⟩⟩, ⟨.polynomial 23, [72, 70, 7], ⟨138, true, (165657/500000)⟩⟩]
def state47 : List Endpoint := [⟨138, true, (165657/500000)⟩, ⟨257, true, (15313/40000)⟩, ⟨245, true, (446727/1000000)⟩, ⟨235, true, (235779/500000)⟩, ⟨14, true, (229967/500000)⟩, ⟨45, true, (22533/50000)⟩, ⟨38, true, (281513/1000000)⟩, ⟨13, true, (427171/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 24, [25, 52], ⟨268, true, (164519/1000000)⟩⟩, ⟨.polynomial 25, [5, 59], ⟨15, true, (74857/500000)⟩⟩, ⟨.polynomial 27, [27, 38], ⟨358, true, (9513/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [64, 26, 16, 21, 25, 79, 72], ⟨468, true, (100051/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,6, false⟩, [63, 75, 88, 28, 90, 30, 0], ⟨467, true, (130239/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [63, 17, 18, 91, 97, 88, 8], ⟨236, true, (22809/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,7, false⟩, [64, 18, 19, 92, 52, 87, 7], ⟨267, true, (67801/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [64, 23, 42, 93, 91, 73, 15], ⟨678, true, (99461/1000000)⟩⟩]
def state48 : List Endpoint := [⟨678, true, (99461/1000000)⟩, ⟨267, true, (67801/500000)⟩, ⟨236, true, (22809/125000)⟩, ⟨467, true, (130239/1000000)⟩, ⟨468, true, (100051/1000000)⟩, ⟨358, true, (9513/62500)⟩, ⟨15, true, (74857/500000)⟩, ⟨268, true, (164519/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [64, 23, 25, 43, 39, 75, 73], ⟨469, true, (4319/25000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,5, true⟩, [63, 32, 88, 3, 63], ⟨356, false, (477517/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [61, 22, 89, 24, 99, 14, 8], ⟨16, true, (2404/15625)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [62, 23, 90, 25, 98, 42, 32], ⟨69, true, (2114/15625)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,3, false⟩, [60, 20, 83, 85, 19, 18], ⟨37, true, (47759/500000)⟩⟩, ⟨.polynomial 28, [0, 24, 90], ⟨34, true, (80019/250000)⟩⟩, ⟨.polynomial 29, [32, 3, 88], ⟨13, true, (85437/200000)⟩⟩, ⟨.polynomial 54, [2, 99, 86], ⟨38, true, (140759/500000)⟩⟩]
def state49 : List Endpoint := [⟨38, true, (140759/500000)⟩, ⟨13, true, (85437/200000)⟩, ⟨34, true, (80019/250000)⟩, ⟨37, true, (47759/500000)⟩, ⟨69, true, (2114/15625)⟩, ⟨16, true, (2404/15625)⟩, ⟨356, false, (477517/1000000)⟩, ⟨469, true, (4319/25000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨38, true, (140759/500000)⟩, ⟨13, true, (85437/200000)⟩, ⟨34, true, (80019/250000)⟩, ⟨69, true, (2114/15625)⟩, ⟨16, true, (2404/15625)⟩, ⟨356, false, (477517/1000000)⟩, ⟨469, true, (4319/25000)⟩, ⟨678, true, (99461/1000000)⟩, ⟨267, true, (67801/500000)⟩, ⟨236, true, (22809/125000)⟩, ⟨467, true, (130239/1000000)⟩, ⟨468, true, (100051/1000000)⟩, ⟨358, true, (9513/62500)⟩, ⟨15, true, (74857/500000)⟩, ⟨268, true, (164519/1000000)⟩, ⟨138, true, (165657/500000)⟩, ⟨245, true, (446727/1000000)⟩, ⟨45, true, (22533/50000)⟩, ⟨568, true, (54929/250000)⟩, ⟨567, true, (30847/200000)⟩, ⟨146, true, (53273/250000)⟩, ⟨126, true, (30949/250000)⟩, ⟨356, true, (196097/1000000)⟩, ⟨27, true, (52179/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨247, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 21, 25, 26, 32, 35, 39, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 30, [63, 4, 20], ⟨14, true, (114987/250000)⟩⟩, ⟨.polynomial 31, [64, 4, 7], ⟨49, true, (12533/31250)⟩⟩, ⟨.polynomial 32, [11, 58, 24], ⟨235, true, (471569/1000000)⟩⟩, ⟨.polynomial 33, [12, 24, 54], ⟨123, true, (99817/250000)⟩⟩, ⟨.polynomial 34, [60, 12, 23], ⟨257, true, (382837/1000000)⟩⟩, ⟨.polynomial 35, [61, 19, 23], ⟨258, true, (95447/200000)⟩⟩, ⟨.polynomial 36, [60, 55, 16], ⟨346, true, (316239/1000000)⟩⟩, ⟨.polynomial 37, [56, 55, 14], ⟨368, true, (285461/1000000)⟩⟩]
def state50 : List Endpoint := [⟨368, true, (285461/1000000)⟩, ⟨346, true, (316239/1000000)⟩, ⟨258, true, (95447/200000)⟩, ⟨257, true, (382837/1000000)⟩, ⟨123, true, (99817/250000)⟩, ⟨235, true, (471569/1000000)⟩, ⟨49, true, (12533/31250)⟩, ⟨14, true, (114987/250000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 51, [9, 56, 8, 58, 33], ⟨37, true, (597/6250)⟩⟩, ⟨.polynomial 0, [61, 1, 21, 60, 34], ⟨356, true, (196101/1000000)⟩⟩, ⟨.polynomial 38, [12, 56, 27, 63, 37], ⟨48, true, (31133/250000)⟩⟩, ⟨.polynomial 55, [28, 52, 24, 56, 35], ⟨59, true, (19401/200000)⟩⟩, ⟨.polynomial 56, [25, 63, 16, 64, 49], ⟨156, true, (30009/250000)⟩⟩, ⟨.polynomial 41, [70, 76, 0, 81, 69, 12, 48], ⟨126, true, (123803/1000000)⟩⟩, ⟨.polynomial 3, [16, 70, 7, 81, 77, 11, 42], ⟨36, true, (90169/500000)⟩⟩, ⟨.polynomial 42, [78, 9, 26, 82, 4, 71, 43], ⟨68, true, (20881/200000)⟩⟩]
def state51 : List Endpoint := [⟨68, true, (20881/200000)⟩, ⟨36, true, (90169/500000)⟩, ⟨126, true, (123803/1000000)⟩, ⟨156, true, (30009/250000)⟩, ⟨59, true, (19401/200000)⟩, ⟨48, true, (31133/250000)⟩, ⟨356, true, (196101/1000000)⟩, ⟨37, true, (597/6250)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 5, [71, 72, 67, 32, 9, 73, 47], ⟨146, true, (213099/1000000)⟩⟩, ⟨.polynomial 6, [68, 11, 9, 74, 32, 73, 48], ⟨168, true, (1951/10000)⟩⟩, ⟨.polynomial 8, [86, 69, 81, 14, 83, 73, 55], ⟨246, true, (69353/500000)⟩⟩, ⟨.polynomial 9, [86, 70, 75, 20, 84, 71, 49], ⟨56, true, (1783/12500)⟩⟩, ⟨.polynomial 10, [37, 71, 0, 75, 83, 72, 57], ⟨456, true, (43007/200000)⟩⟩, ⟨.polynomial 44, [64, 22, 82, 76, 10, 71, 46], ⟨47, true, (65783/500000)⟩⟩, ⟨.polynomial 45, [78, 72, 30, 74, 17, 73, 52], ⟨567, true, (38563/250000)⟩⟩, ⟨.polynomial 46, [79, 38, 37, 75, 17, 74, 53], ⟨568, true, (21973/100000)⟩⟩]
def state52 : List Endpoint := [⟨568, true, (21973/100000)⟩, ⟨567, true, (38563/250000)⟩, ⟨47, true, (65783/500000)⟩, ⟨456, true, (43007/200000)⟩, ⟨56, true, (1783/12500)⟩, ⟨246, true, (69353/500000)⟩, ⟨168, true, (1951/10000)⟩, ⟨146, true, (213099/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 48, [79, 85, 23, 72, 25, 67, 63], ⟨178, true, (145323/1000000)⟩⟩, ⟨.polynomial 52, [10, 29, 76], ⟨13, true, (213597/500000)⟩⟩, ⟨.polynomial 53, [17, 87, 74], ⟨38, true, (3519/12500)⟩⟩, ⟨.polynomial 15, [90, 7, 6], ⟨45, true, (18027/40000)⟩⟩, ⟨.polynomial 16, [91, 32, 11], ⟨14, true, (91991/200000)⟩⟩, ⟨.polynomial 19, [38, 85, 19], ⟨235, true, (471573/1000000)⟩⟩, ⟨.polynomial 20, [11, 86, 9], ⟨245, true, (446741/1000000)⟩⟩, ⟨.polynomial 22, [87, 39, 8], ⟨257, true, (191427/500000)⟩⟩]
def state53 : List Endpoint := [⟨257, true, (191427/500000)⟩, ⟨245, true, (446741/1000000)⟩, ⟨235, true, (471573/1000000)⟩, ⟨14, true, (91991/200000)⟩, ⟨45, true, (18027/40000)⟩, ⟨38, true, (3519/12500)⟩, ⟨13, true, (213597/500000)⟩, ⟨178, true, (145323/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 23, [82, 80, 7], ⟨138, true, (331323/1000000)⟩⟩, ⟨.polynomial 24, [25, 62], ⟨268, true, (82261/500000)⟩⟩, ⟨.polynomial 25, [5, 69], ⟨15, true, (149721/1000000)⟩⟩, ⟨.polynomial 27, [27, 40], ⟨358, true, (152213/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [74, 26, 16, 21, 25, 89, 82], ⟨468, true, (50027/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,6, false⟩, [73, 85, 98, 28, 100, 30, 0], ⟨467, true, (407/3125)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [73, 17, 18, 101, 107, 98, 8], ⟨236, true, (7299/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,7, false⟩, [74, 18, 19, 102, 62, 97, 7], ⟨267, true, (67803/500000)⟩⟩]
def state54 : List Endpoint := [⟨267, true, (67803/500000)⟩, ⟨236, true, (7299/40000)⟩, ⟨467, true, (407/3125)⟩, ⟨468, true, (50027/500000)⟩, ⟨358, true, (152213/1000000)⟩, ⟨15, true, (149721/1000000)⟩, ⟨268, true, (82261/500000)⟩, ⟨138, true, (331323/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨267, true, (67803/500000)⟩, ⟨236, true, (7299/40000)⟩, ⟨467, true, (407/3125)⟩, ⟨468, true, (50027/500000)⟩, ⟨358, true, (152213/1000000)⟩, ⟨15, true, (149721/1000000)⟩, ⟨268, true, (82261/500000)⟩, ⟨138, true, (331323/1000000)⟩, ⟨245, true, (446741/1000000)⟩, ⟨14, true, (91991/200000)⟩, ⟨45, true, (18027/40000)⟩, ⟨38, true, (3519/12500)⟩, ⟨13, true, (213597/500000)⟩, ⟨178, true, (145323/1000000)⟩, ⟨568, true, (21973/100000)⟩, ⟨567, true, (38563/250000)⟩, ⟨47, true, (65783/500000)⟩, ⟨456, true, (43007/200000)⟩, ⟨246, true, (69353/500000)⟩, ⟨168, true, (1951/10000)⟩, ⟨146, true, (213099/1000000)⟩, ⟨68, true, (20881/200000)⟩, ⟨36, true, (90169/500000)⟩, ⟨126, true, (123803/1000000)⟩, ⟨59, true, (19401/200000)⟩, ⟨356, true, (196101/1000000)⟩, ⟨49, true, (12533/31250)⟩, ⟨16, true, (2404/15625)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨247, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 28, 30, 38, 44, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [37, 20, 27, 63, 61, 44, 13], ⟨678, true, (49731/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [37, 20, 22, 28, 27, 46, 44], ⟨469, true, (172817/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [37, 56, 60, 61, 67, 24, 65], ⟨67, true, (52653/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [34, 20, 59, 21, 69, 12, 8], ⟨16, true, (153861/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [35, 21, 60, 22, 68, 30, 28], ⟨69, true, (5413/40000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,3, false⟩, [33, 18, 53, 55, 17, 16], ⟨37, true, (47761/500000)⟩⟩, ⟨.polynomial 28, [0, 22, 60], ⟨34, true, (40011/125000)⟩⟩, ⟨.polynomial 29, [29, 3, 58], ⟨13, true, (427199/1000000)⟩⟩]
def state55 : List Endpoint := [⟨13, true, (427199/1000000)⟩, ⟨34, true, (40011/125000)⟩, ⟨37, true, (47761/500000)⟩, ⟨69, true, (5413/40000)⟩, ⟨16, true, (153861/1000000)⟩, ⟨67, true, (52653/500000)⟩, ⟨469, true, (172817/1000000)⟩, ⟨678, true, (49731/500000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 54, [2, 69, 56], ⟨38, true, (140761/500000)⟩⟩, ⟨.polynomial 30, [72, 5, 29], ⟨14, true, (11499/25000)⟩⟩, ⟨.polynomial 31, [73, 5, 8], ⟨49, true, (200571/500000)⟩⟩, ⟨.polynomial 57, [7, 8, 52], ⟨17, true, (352167/1000000)⟩⟩, ⟨.polynomial 32, [13, 68, 37], ⟨235, true, (58947/125000)⟩⟩, ⟨.polynomial 33, [14, 36, 64], ⟨123, true, (199639/500000)⟩⟩, ⟨.polynomial 34, [70, 14, 29], ⟨257, true, (191429/500000)⟩⟩, ⟨.polynomial 35, [71, 21, 29], ⟨258, true, (119313/250000)⟩⟩]
def state56 : List Endpoint := [⟨258, true, (119313/250000)⟩, ⟨257, true, (191429/500000)⟩, ⟨123, true, (199639/500000)⟩, ⟨235, true, (58947/125000)⟩, ⟨17, true, (352167/1000000)⟩, ⟨49, true, (200571/500000)⟩, ⟨14, true, (11499/25000)⟩, ⟨38, true, (140761/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 36, [70, 65, 18], ⟨346, true, (3953/12500)⟩⟩, ⟨.polynomial 37, [66, 65, 16], ⟨368, true, (142731/500000)⟩⟩, ⟨.polynomial 51, [10, 66, 9, 68, 46], ⟨37, true, (95523/1000000)⟩⟩, ⟨.polynomial 0, [71, 1, 23, 70, 47], ⟨356, true, (196103/1000000)⟩⟩, ⟨.polynomial 38, [13, 66, 30, 73, 50], ⟨48, true, (15567/125000)⟩⟩, ⟨.polynomial 3, [14, 77, 4, 88, 84, 8, 52], ⟨36, true, (9017/50000)⟩⟩, ⟨.polynomial 42, [85, 6, 25, 89, 1, 78, 53], ⟨68, true, (13051/125000)⟩⟩, ⟨.polynomial 5, [78, 79, 74, 31, 6, 80, 57], ⟨146, true, (213101/1000000)⟩⟩]
def state57 : List Endpoint := [⟨146, true, (213101/1000000)⟩, ⟨68, true, (13051/125000)⟩, ⟨36, true, (9017/50000)⟩, ⟨48, true, (15567/125000)⟩, ⟨356, true, (196103/1000000)⟩, ⟨37, true, (95523/1000000)⟩, ⟨368, true, (142731/500000)⟩, ⟨346, true, (3953/12500)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨146, true, (213101/1000000)⟩, ⟨68, true, (13051/125000)⟩, ⟨36, true, (9017/50000)⟩, ⟨356, true, (196103/1000000)⟩, ⟨37, true, (95523/1000000)⟩, ⟨368, true, (142731/500000)⟩, ⟨258, true, (119313/250000)⟩, ⟨257, true, (191429/500000)⟩, ⟨123, true, (199639/500000)⟩, ⟨17, true, (352167/1000000)⟩, ⟨49, true, (200571/500000)⟩, ⟨14, true, (11499/25000)⟩, ⟨13, true, (427199/1000000)⟩, ⟨16, true, (153861/1000000)⟩, ⟨678, true, (49731/500000)⟩, ⟨267, true, (67803/500000)⟩, ⟨236, true, (7299/40000)⟩, ⟨268, true, (82261/500000)⟩, ⟨138, true, (331323/1000000)⟩, ⟨45, true, (18027/40000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14, 16, 20, 23, 24, 25, 30, 31, 34, 52, 53, 55, 56, 57, 58, 61, 62, 63, 64, 66, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 6, [37, 6, 5, 43, 18, 42, 25], ⟨168, true, (195103/1000000)⟩⟩, ⟨.polynomial 8, [53, 38, 49, 9, 50, 42, 29], ⟨246, true, (34677/250000)⟩⟩, ⟨.polynomial 9, [53, 39, 44, 14, 51, 40, 26], ⟨56, true, (71321/500000)⟩⟩, ⟨.polynomial 10, [22, 40, 0, 44, 51, 41, 31], ⟨456, true, (215039/1000000)⟩⟩, ⟨.polynomial 45, [46, 40, 19, 42, 11, 41, 28], ⟨567, true, (154257/1000000)⟩⟩, ⟨.polynomial 46, [47, 23, 22, 43, 11, 42, 29], ⟨568, true, (27467/125000)⟩⟩, ⟨.polynomial 48, [47, 52, 17, 40, 18, 37, 35], ⟨178, true, (72663/500000)⟩⟩, ⟨.polynomial 52, [9, 20, 44], ⟨13, true, (427201/1000000)⟩⟩]
def state58 : List Endpoint := [⟨13, true, (427201/1000000)⟩, ⟨178, true, (72663/500000)⟩, ⟨568, true, (27467/125000)⟩, ⟨567, true, (154257/1000000)⟩, ⟨456, true, (215039/1000000)⟩, ⟨56, true, (71321/500000)⟩, ⟨246, true, (34677/250000)⟩, ⟨168, true, (195103/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 53, [12, 54, 42], ⟨38, true, (281523/1000000)⟩⟩, ⟨.polynomial 16, [57, 22, 9], ⟨14, true, (229981/500000)⟩⟩, ⟨.polynomial 58, [23, 11, 9], ⟨18, true, (113343/250000)⟩⟩, ⟨.polynomial 19, [27, 53, 14], ⟨235, true, (235789/500000)⟩⟩, ⟨.polynomial 22, [54, 27, 7], ⟨257, true, (382863/1000000)⟩⟩, ⟨.polynomial 59, [55, 30, 7], ⟨258, true, (238629/500000)⟩⟩, ⟨.polynomial 25, [4, 41], ⟨15, true, (149723/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [42, 11, 12, 63, 68, 60, 3], ⟨236, true, (182477/1000000)⟩⟩]
def state59 : List Endpoint := [⟨236, true, (182477/1000000)⟩, ⟨15, true, (149723/1000000)⟩, ⟨258, true, (238629/500000)⟩, ⟨257, true, (382863/1000000)⟩, ⟨235, true, (235789/500000)⟩, ⟨18, true, (113343/250000)⟩, ⟨14, true, (229981/500000)⟩, ⟨38, true, (281523/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 4,1, true⟩, [43, 12, 13, 64, 42, 49], ⟨146, false, (479189/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,8, true⟩, [42, 20, 59, 1, 40, 38], ⟨368, false, (233733/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [40, 14, 60, 16, 68, 8, 3], ⟨16, true, (76931/500000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 3,1, false⟩, [1, 33, 53, 54, 56, 39], ⟨137, false, (48427/125000)⟩⟩]
def state60 : List Endpoint := [⟨137, false, (48427/125000)⟩, ⟨16, true, (76931/500000)⟩, ⟨368, false, (233733/500000)⟩, ⟨146, false, (479189/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-427201/1000000),[])]
def factor1 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-113343/250000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-200571/500000),[])]
def factor3 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-279/1000),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[1]), ((-235789/500000),[])]
def factor5 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-238629/500000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-182477/1000000),[])]
def factor10 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-76931/500000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-9017/50000),[])]
def factor13 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-352167/1000000),[])]
def factor14 : Polynomial := [(-1,[2, 9]), (-1,[5, 8]), (1,[2, 5]), ((48427/125000),[])]
def factor15 : Polynomial := [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10]), ((-72663/500000),[])]
def factor16 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-49731/500000),[])]
def factor17 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-382863/1000000),[])]
def factor20 : Polynomial := [(1,[8]), (-1,[6]), ((-62/251),[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation21
def factor21 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
def factor22 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-281523/1000000),[])]
def factor23 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-142731/500000),[])]
def factor24 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2]),(-1,[4])]
def factor28 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation34
def rel : Relation := Relation.quad (0,2,3,8) [7] false
end CoordinateRelation34
def factor34 : Polynomial := [(-1,[0, 1]), (1,[2, 11]), (1,[0, 10]), ((-449/1000),[])]
namespace CoordinateRelation35
def terms : SignedPoly := earSupportTerms (1,6,3,8,4) true (20449/15625)
end CoordinateRelation35
def factor35 : Polynomial := [((-479189/1000000),[11]), ((829547/1000000),[5, 10]), ((-829547/1000000),[5]), ((479189/1000000),[3, 10]), ((20449/15625),[7]), ((-20449/15625),[3, 6]), ((20449/15625),[6, 11]), ((-20449/15625),[7, 10])]
def factor36 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor39 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-93/1000),[])]
def factor40 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
namespace CoordinateRelation42
def rel : Relation := Relation.quad (3,8,4,6) [7] false
end CoordinateRelation42
def factor42 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (-1,[11]), (1,[2, 11]), (1,[3, 10]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state60, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (427201/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((427201/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (113343/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((113343/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (200571/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((200571/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (235789/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((235789/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨258, true, (238629/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((238629/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨236, true, (182477/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((182477/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (76931/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((76931/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (9017/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((9017/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (352167/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((352167/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, false, (48427/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,1,7)) ≤ (((48427/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (72663/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)
    change (((72663/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (49731/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((49731/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (382863/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((382863/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.ha_separation.1 (Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel))
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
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
  · have he := hb (⟨38, true, (281523/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((281523/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨368, true, (142731/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((142731/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,8) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation34.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation34.rel.index facts true).getD [] = (CoordinateRelation34.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.rel.terms) hs (by decide +kernel) hr
    unfold factor34
    norm_num [CoordinateRelation34.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 1 6 3 8 4 true (3049/10000) (2671/5000) (3049/10000) (20449/15625)
      (by decide +kernel) (by norm_num)
      (square_floor hs (1,6,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨136, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (6,3,8) true (2671/5000) (142731/500000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨368, true, (142731/500000)⟩) (by decide +kernel)))
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation35.terms) hs (by decide +kernel) hr
    have hU := hb (⟨146, false, (479189/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,6)) ≤ (((479189/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (4,1,8)) :=
      Bracket.read_sound (b := (4,1,8)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (4,1,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor35
    norm_num [CoordinateRelation35.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,4,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation42.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation42.rel.index facts true).getD [] = (CoordinateRelation42.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation42.rel.terms) hs (by decide +kernel) hr
    unfold factor42
    norm_num [CoordinateRelation42.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((647/5000),(29247/125000)), ((26693/200000),(98737/500000)), ((346667/500000),(790809/1000000)), ((657921/1000000),(164881/250000)), ((657921/1000000),(164881/250000)), ((36047/50000),(826209/1000000)), ((363337/1000000),(410097/1000000)), ((180049/500000),(108377/250000)), ((152587/250000),(792151/1000000)), ((133767/1000000),(7727/20000)), ((926751/1000000),1), ((17733/50000),(495967/1000000)), ((26693/200000),(326263/1000000)), ((785141/1000000),1)]

def box0 : Box := [((31/251),(389097/1000000)), ((31/251),(404917/1000000)), ((595083/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((610903/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((602097/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((140453/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(389097/1000000)⟩, ⟨0,2,true,(567341/1000000)⟩, ⟨0,5,true,(610903/1000000)⟩, ⟨1,10,true,(602097/1000000)⟩, ⟨2,13,true,(140453/250000)⟩, ⟨3,1,false,(558181/1000000)⟩, ⟨4,1,false,(404917/1000000)⟩, ⟨4,2,true,(595083/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(389097/1000000)), ((31/251),(404917/1000000)), ((595083/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((610903/1000000),(220/251)), ((40867/200000),(528053/1000000)), ((242337/1000000),(113211/200000)), ((31/251),(220/251)), ((31/251),(220/251)), ((189561/250000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((385917/500000),1)]
def cutGroup1 : List Cut := [⟨5,10,true,(79741/125000)⟩, ⟨6,10,true,(189561/250000)⟩, ⟨7,13,true,(119313/200000)⟩, ⟨8,13,true,(385917/500000)⟩, ⟨9,7,true,(242337/1000000)⟩, ⟨10,6,true,(40867/200000)⟩, ⟨11,6,false,(528053/1000000)⟩, ⟨11,7,false,(113211/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(389097/1000000)), ((31/251),(404917/1000000)), ((595083/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((610903/1000000),(220/251)), ((300157/1000000),(528053/1000000)), ((34749/125000),(113211/200000)), ((543533/1000000),(220/251)), ((31/251),(464489/1000000)), ((189561/250000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((385917/500000),1)]
def cutGroup2 : List Cut := [⟨12,7,true,(5097/20000)⟩, ⟨13,8,true,(116923/250000)⟩, ⟨14,9,false,(850809/1000000)⟩, ⟨15,9,false,(295217/500000)⟩, ⟨16,9,false,(464489/1000000)⟩, ⟨17,7,true,(34749/125000)⟩, ⟨18,6,true,(300157/1000000)⟩, ⟨19,8,true,(543533/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(389097/1000000)), ((31/251),(404917/1000000)), ((595083/1000000),(430407/500000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((610903/1000000),(220/251)), ((300157/1000000),(481691/1000000)), ((34749/125000),(462833/1000000)), ((17099/31250),(220/251)), ((31/251),(464489/1000000)), ((199357/250000),1), ((8333/40000),(31657/55000)), ((31/251),(31657/55000)), ((385917/500000),1)]
def cutGroup3 : List Cut := [⟨20,8,true,(17099/31250)⟩, ⟨21,3,true,(529671/1000000)⟩, ⟨22,11,true,(8333/40000)⟩, ⟨6,2,false,(430407/500000)⟩, ⟨6,10,true,(199357/250000)⟩, ⟨23,6,false,(501743/1000000)⟩, ⟨11,6,false,(481691/1000000)⟩, ⟨11,7,false,(462833/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(1883/6250)), ((31/251),(23151/62500)), ((595083/1000000),(430407/500000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((610903/1000000),(220/251)), ((15917/50000),(481691/1000000)), ((338419/1000000),(462833/1000000)), ((17099/31250),(82847/100000)), ((63067/500000),(405827/1000000)), ((199357/250000),1), ((8333/40000),(31657/55000)), ((31/251),(31657/55000)), ((385917/500000),1)]
def cutGroup4 : List Cut := [⟨24,9,true,(63067/500000)⟩, ⟨25,8,false,(430407/500000)⟩, ⟨26,8,false,(82847/100000)⟩, ⟨16,9,false,(405827/1000000)⟩, ⟨17,0,false,(1883/6250)⟩, ⟨17,7,true,(338419/1000000)⟩, ⟨18,1,false,(23151/62500)⟩, ⟨18,6,true,(15917/50000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((63067/500000),(1883/6250)), ((15547/125000),(23151/62500)), ((595083/1000000),(430407/500000)), ((529671/1000000),(430407/500000)), ((23343/55000),(430407/500000)), ((610903/1000000),(436933/500000)), ((15917/50000),(481691/1000000)), ((338419/1000000),(462833/1000000)), ((565351/1000000),(82847/100000)), ((63067/500000),(405827/1000000)), ((199357/250000),1), ((8333/40000),(31657/55000)), ((15547/125000),(31657/55000)), ((385917/500000),1)]
def cutGroup5 : List Cut := [⟨27,4,false,(430407/500000)⟩, ⟨28,0,true,(63067/500000)⟩, ⟨29,3,false,(436933/500000)⟩, ⟨30,5,false,(436933/500000)⟩, ⟨31,12,true,(15547/125000)⟩, ⟨32,1,true,(15547/125000)⟩, ⟨20,8,true,(565351/1000000)⟩, ⟨33,3,false,(430407/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((126283/1000000),(1883/6250)), ((311/2500),(23151/62500)), ((595083/1000000),(430407/500000)), ((273487/500000),(430407/500000)), ((529671/1000000),(430407/500000)), ((311279/500000),(436933/500000)), ((15917/50000),(481691/1000000)), ((338419/1000000),(462833/1000000)), ((565351/1000000),(82847/100000)), ((63067/500000),(405827/1000000)), ((217789/250000),1), ((268079/1000000),(31657/55000)), ((15547/125000),(31657/55000)), ((385917/500000),1)]
def cutGroup6 : List Cut := [⟨33,4,true,(529671/1000000)⟩, ⟨34,11,true,(43027/200000)⟩, ⟨21,3,true,(273487/500000)⟩, ⟨35,10,true,(217789/250000)⟩, ⟨36,0,true,(126283/1000000)⟩, ⟨37,1,true,(311/2500)⟩, ⟨22,11,true,(268079/1000000)⟩, ⟨0,5,true,(311279/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((126283/1000000),(1883/6250)), ((311/2500),(23151/62500)), ((346667/500000),(843101/1000000)), ((273487/500000),(430407/500000)), ((529671/1000000),(430407/500000)), ((311279/500000),(873713/1000000)), ((15917/50000),(14791/31250)), ((338419/1000000),(462833/1000000)), ((565351/1000000),(82847/100000)), ((63067/500000),(405827/1000000)), ((217789/250000),1), ((17733/50000),(31657/55000)), ((311/2500),(31657/55000)), ((785141/1000000),1)]
def cutGroup7 : List Cut := [⟨38,12,true,(311/2500)⟩, ⟨4,2,true,(297989/500000)⟩, ⟨6,2,false,(843101/1000000)⟩, ⟨8,5,false,(873713/1000000)⟩, ⟨8,13,true,(785141/1000000)⟩, ⟨23,6,false,(14791/31250)⟩, ⟨23,11,true,(17733/50000)⟩, ⟨11,2,true,(346667/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((126283/1000000),(1883/6250)), ((311/2500),(23151/62500)), ((346667/500000),(843101/1000000)), ((4549/8000),(430407/500000)), ((529671/1000000),(430407/500000)), ((36047/50000),(873713/1000000)), ((15917/50000),(410097/1000000)), ((338419/1000000),(108377/250000)), ((565351/1000000),(792151/1000000)), ((133767/1000000),(7727/20000)), ((217789/250000),1), ((17733/50000),(31657/55000)), ((311/2500),(31657/55000)), ((785141/1000000),1)]
def cutGroup8 : List Cut := [⟨11,5,true,(36047/50000)⟩, ⟨11,6,false,(410097/1000000)⟩, ⟨11,7,false,(108377/250000)⟩, ⟨24,9,true,(647/5000)⟩, ⟨39,8,false,(792151/1000000)⟩, ⟨25,3,true,(4549/8000)⟩, ⟨40,9,true,(133767/1000000)⟩, ⟨16,9,false,(7727/20000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((647/5000),(29247/125000)), ((311/2500),(98737/500000)), ((346667/500000),(790809/1000000)), ((4549/8000),(199807/250000)), ((529671/1000000),(164881/250000)), ((36047/50000),(873713/1000000)), ((363337/1000000),(410097/1000000)), ((180049/500000),(108377/250000)), ((565351/1000000),(792151/1000000)), ((133767/1000000),(7727/20000)), ((217789/250000),1), ((17733/50000),(31657/55000)), ((311/2500),(31657/55000)), ((785141/1000000),1)]
def cutGroup9 : List Cut := [⟨17,0,false,(29247/125000)⟩, ⟨17,3,false,(199807/250000)⟩, ⟨17,7,true,(180049/500000)⟩, ⟨18,1,false,(98737/500000)⟩, ⟨18,4,false,(164881/250000)⟩, ⟨18,6,true,(363337/1000000)⟩, ⟨28,0,true,(647/5000)⟩, ⟨41,2,false,(790809/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((647/5000),(29247/125000)), ((26693/200000),(98737/500000)), ((346667/500000),(790809/1000000)), ((657921/1000000),(199807/250000)), ((529671/1000000),(164881/250000)), ((36047/50000),(826209/1000000)), ((363337/1000000),(410097/1000000)), ((180049/500000),(108377/250000)), ((152587/250000),(792151/1000000)), ((133767/1000000),(7727/20000)), ((217789/250000),1), ((17733/50000),(495967/1000000)), ((26693/200000),(326263/1000000)), ((785141/1000000),1)]
def cutGroup10 : List Cut := [⟨41,3,true,(657921/1000000)⟩, ⟨41,11,false,(495967/1000000)⟩, ⟨29,12,false,(387657/1000000)⟩, ⟨30,5,false,(826209/1000000)⟩, ⟨30,12,false,(326263/1000000)⟩, ⟨31,12,true,(26693/200000)⟩, ⟨32,1,true,(26693/200000)⟩, ⟨20,8,true,(152587/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨33,3,false,(164881/250000)⟩, ⟨33,4,true,(657921/1000000)⟩, ⟨21,10,true,(926751/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state60, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state60, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor42.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor42 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : False := by
  have hs := signs_hold p hc hAFP hAEP hAQR hBEQ hBFP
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
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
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
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  exact coordinate_false p hs hstate60

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rmppmm
