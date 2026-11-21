module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the CR/SH route BoundsRpmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRpmmmp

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

open UpperSigns.CR_SH (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (5,7,8) true, Bracket.fact (7,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (4,7,9) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,9,0) true, Bracket.fact (4,6,9) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,4) true, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (7,2,4) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (4,6,0) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central false, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht8 (by rfl)
  let tb17 := (Bracket.fact (5,7,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central true, .hull 2, .hull 3, false, true⟩]) ht16 (by rfl)
  exact ht17

def seeds : List Endpoint := [⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨124, true, (23343/55000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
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
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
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
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (2,5,1) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.supportPent (8,7,1,0,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C5

namespace C6
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 6 2 4 1 7
def clause : Clause := [[(-1,[124, 367]), (-1,[147, 236]), (-1,[127, 346]), (1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 7 0 4 6 8
def clause : Clause := [[(1,[46, 378]), (-1,[468, 37]), (-1,[68, 347]), (-1,[48, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (-1,[14, 347]), (1,[47, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 5 6 7 9
def clause : Clause := [[(1,[567, 149]), (-1,[679, 145]), (-1,[579, 146]), (-1,[569, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 2 3 6 7
def clause : Clause := [[(-1,[236, 147]), (-1,[367, 124]), (1,[267, 134]), (-1,[237, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,7,1,0,3) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C5.terms (by
      have h := p.upper_area.1
      norm_num [C5.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [45, 34, 42, 36, 4], ⟨148, true, (22731/200000)⟩⟩, ⟨.polynomial 1, [71, 32, 55, 49, 6], ⟨14, true, (22731/200000)⟩⟩, ⟨.polynomial 2, [50, 28, 49, 34, 3], ⟨127, true, (54583/500000)⟩⟩, ⟨.polynomial 3, [48, 61, 35, 71, 46, 63, 12], ⟨137, true, (38003/250000)⟩⟩, ⟨.polynomial 4, [41, 15], ⟨78, true, (122023/1000000)⟩⟩, ⟨.polynomial 5, [41], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, false⟩, [17, 44, 58, 72, 16, 13], ⟨69, false, (72887/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [18, 45, 59, 73, 71, 53, 41], ⟨456, true, (63991/500000)⟩⟩]
def state0 : List Endpoint := [⟨456, true, (63991/500000)⟩, ⟨69, false, (72887/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨78, true, (122023/1000000)⟩, ⟨137, true, (38003/250000)⟩, ⟨127, true, (54583/500000)⟩, ⟨14, true, (22731/200000)⟩, ⟨148, true, (22731/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [19, 46, 60, 74, 6, 53, 7], ⟨146, true, (81933/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [20, 47, 61, 75, 71, 52, 38], ⟨467, true, (123053/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [21, 48, 62, 76, 66, 6, 27], ⟨167, true, (51267/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [20, 46, 69, 73, 25, 17], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, true⟩, [21, 47, 70, 74, 25, 16], ⟨347, false, (345327/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [22, 48, 71, 75, 67, 44, 37], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [22, 35, 9, 72, 25, 17], ⟨378, false, (51451/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [8, 31, 66, 68, 79, 7, 48], ⟨457, true, (30299/250000)⟩⟩]
def state1 : List Endpoint := [⟨457, true, (30299/250000)⟩, ⟨378, false, (51451/100000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨347, false, (345327/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨167, true, (51267/500000)⟩, ⟨467, true, (123053/1000000)⟩, ⟨146, true, (81933/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [10, 7, 56, 60, 18, 16], ⟨169, false, (586241/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [4, 7, 56, 61, 84, 15, 73], ⟨16, true, (95781/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [19, 44, 50, 2, 87, 86, 85], ⟨37, true, (88301/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [20, 45, 51, 3, 82, 78, 1], ⟨67, true, (61819/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [21, 46, 52, 4, 81, 77, 75], ⟨78, true, (123053/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [22, 47, 53, 5, 25, 15], ⟨347, false, (36313/62500)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [5, 38, 8, 11, 58, 14, 55], ⟨457, true, (8097/62500)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [6, 39, 9, 12, 22, 53, 50], ⟨478, true, (24069/250000)⟩⟩]
def state2 : List Endpoint := [⟨478, true, (24069/250000)⟩, ⟨457, true, (8097/62500)⟩, ⟨347, false, (36313/62500)⟩, ⟨78, true, (123053/1000000)⟩, ⟨67, true, (61819/500000)⟩, ⟨37, true, (88301/500000)⟩, ⟨16, true, (95781/1000000)⟩, ⟨169, false, (586241/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def kept3 : List Endpoint := [⟨478, true, (24069/250000)⟩, ⟨457, true, (8097/62500)⟩, ⟨347, false, (36313/62500)⟩, ⟨78, true, (123053/1000000)⟩, ⟨67, true, (61819/500000)⟩, ⟨37, true, (88301/500000)⟩, ⟨169, false, (586241/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨167, true, (51267/500000)⟩, ⟨467, true, (123053/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨127, true, (54583/500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨124, true, (23343/55000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked3 : references state2 [0, 1, 2, 3, 4, 5, 7, 9, 10, 12, 13, 14, 18, 21, 24, 25, 26, 27, 28, 29, 33, 35, 36, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 62, 63, 65, 66, 68, 69, 70, 72, 73, 74, 75, 76, 78, 79, 80, 82, 84, 86, 89, 90, 91, 92, 94] = some kept3 := by decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [6, 24, 8, 10, 32, 30, 27], ⟨578, true, (61253/500000)⟩⟩, ⟨.polynomial 6, [58, 56, 2], ⟨45, true, (9861/31250)⟩⟩, ⟨.polynomial 7, [57, 5, 1], ⟨58, true, (338559/1000000)⟩⟩, ⟨.polynomial 8, [7, 53, 27], ⟨69, true, (154819/500000)⟩⟩, ⟨.polynomial 9, [48, 45, 15], ⟨347, true, (309053/1000000)⟩⟩, ⟨.polynomial 10, [6, 42, 38], ⟨145, true, (9861/31250)⟩⟩, ⟨.polynomial 11, [43, 41, 14], ⟨149, true, (304069/1000000)⟩⟩, ⟨.polynomial 12, [40, 6, 32], ⟨158, true, (154253/500000)⟩⟩]
def state3 : List Endpoint := [⟨158, true, (154253/500000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨145, true, (9861/31250)⟩, ⟨347, true, (309053/1000000)⟩, ⟨69, true, (154819/500000)⟩, ⟨58, true, (338559/1000000)⟩, ⟨45, true, (9861/31250)⟩, ⟨578, true, (61253/500000)⟩] ++ kept3
theorem checked3 : replayWithCorners facts clauses kept3 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 0, [53, 47, 51, 2, 26], ⟨148, true, (119561/1000000)⟩⟩, ⟨.polynomial 1, [71, 2, 61, 56, 28], ⟨14, true, (23541/200000)⟩⟩, ⟨.polynomial 13, [68, 49, 7, 53, 27], ⟨48, true, (49891/500000)⟩⟩, ⟨.polynomial 3, [56, 66, 48, 72, 6, 67, 31], ⟨137, true, (156063/1000000)⟩⟩, ⟨.polynomial 14, [59, 53, 49, 61, 25, 56, 21], ⟨136, true, (12201/125000)⟩⟩, ⟨.polynomial 15, [49, 18, 64, 8, 2, 54, 20], ⟨46, true, (5291/50000)⟩⟩, ⟨.polynomial 16, [60, 40, 8, 54, 56, 50, 26], ⟨568, true, (111377/1000000)⟩⟩, ⟨.polynomial 17, [74, 1, 59], ⟨34, true, (14591/50000)⟩⟩]
def state4 : List Endpoint := [⟨34, true, (14591/50000)⟩, ⟨568, true, (111377/1000000)⟩, ⟨46, true, (5291/50000)⟩, ⟨136, true, (12201/125000)⟩, ⟨137, true, (156063/1000000)⟩, ⟨48, true, (49891/500000)⟩, ⟨14, true, (23541/200000)⟩, ⟨148, true, (119561/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 5, [10], ⟨134, false, (21389/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [38, 57, 68, 76, 15, 63, 56], ⟨456, true, (2092/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [39, 58, 69, 77, 8, 63, 9], ⟨146, true, (83781/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [40, 59, 70, 78, 76, 14, 19], ⟨467, true, (64219/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [41, 60, 71, 79, 74, 8, 45], ⟨167, true, (103189/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [41, 22, 76, 78, 73, 14, 52], ⟨179, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,5, false⟩, [5, 3, 9, 66, 44, 42, 78], ⟨56, false, (89771/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [6, 4, 10, 67, 39, 37], ⟨169, false, (579929/1000000)⟩⟩]
def state5 : List Endpoint := [⟨169, false, (579929/1000000)⟩, ⟨56, false, (89771/125000)⟩, ⟨179, true, (15181/125000)⟩, ⟨167, true, (103189/1000000)⟩, ⟨467, true, (64219/500000)⟩, ⟨146, true, (83781/500000)⟩, ⟨456, true, (2092/15625)⟩, ⟨134, false, (21389/31250)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [26, 4, 65, 68, 84, 14, 78], ⟨16, true, (48477/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [40, 58, 62, 26, 9, 86, 85], ⟨37, true, (178673/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [41, 59, 63, 27, 15, 23, 79], ⟨78, true, (33443/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [42, 60, 64, 28, 45, 10], ⟨347, false, (139067/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [42, 6, 63, 65, 14, 3, 24], ⟨67, true, (133189/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [5, 53, 7, 8, 23, 11, 67], ⟨457, true, (34313/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [6, 54, 8, 9, 21, 66, 64], ⟨478, true, (97259/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [7, 55, 9, 10, 23, 16, 58], ⟨578, true, (131407/1000000)⟩⟩]
def state6 : List Endpoint := [⟨578, true, (131407/1000000)⟩, ⟨478, true, (97259/1000000)⟩, ⟨457, true, (34313/250000)⟩, ⟨67, true, (133189/1000000)⟩, ⟨347, false, (139067/250000)⟩, ⟨78, true, (33443/250000)⟩, ⟨37, true, (178673/1000000)⟩, ⟨16, true, (48477/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨578, true, (131407/1000000)⟩, ⟨478, true, (97259/1000000)⟩, ⟨457, true, (34313/250000)⟩, ⟨67, true, (133189/1000000)⟩, ⟨347, false, (139067/250000)⟩, ⟨78, true, (33443/250000)⟩, ⟨37, true, (178673/1000000)⟩, ⟨56, false, (89771/125000)⟩, ⟨179, true, (15181/125000)⟩, ⟨167, true, (103189/1000000)⟩, ⟨467, true, (64219/500000)⟩, ⟨146, true, (83781/500000)⟩, ⟨134, false, (21389/31250)⟩, ⟨34, true, (14591/50000)⟩, ⟨136, true, (12201/125000)⟩, ⟨14, true, (23541/200000)⟩, ⟨378, false, (51451/100000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨124, true, (23343/55000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 15, 16, 19, 22, 39, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.polynomial 7, [56, 5, 0], ⟨58, true, (358179/1000000)⟩⟩, ⟨.polynomial 8, [4, 52, 28], ⟨69, true, (319189/1000000)⟩⟩, ⟨.polynomial 9, [47, 44, 12], ⟨347, true, (157219/500000)⟩⟩, ⟨.polynomial 10, [5, 41, 37], ⟨145, true, (80813/250000)⟩⟩, ⟨.polynomial 11, [42, 40, 12], ⟨149, true, (38431/125000)⟩⟩, ⟨.polynomial 12, [39, 5, 33], ⟨158, true, (317407/1000000)⟩⟩, ⟨.polynomial 18, [15, 14, 33], ⟨169, true, (317637/1000000)⟩⟩, ⟨.polynomial 19, [20, 45, 22, 4, 19], ⟨47, true, (3749/40000)⟩⟩]
def state7 : List Endpoint := [⟨47, true, (3749/40000)⟩, ⟨169, true, (317637/1000000)⟩, ⟨158, true, (317407/1000000)⟩, ⟨149, true, (38431/125000)⟩, ⟨145, true, (80813/250000)⟩, ⟨347, true, (157219/500000)⟩, ⟨69, true, (319189/1000000)⟩, ⟨58, true, (358179/1000000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 0, [54, 48, 52, 4, 29], ⟨148, true, (24161/200000)⟩⟩, ⟨.polynomial 1, [71, 4, 62, 57, 31], ⟨14, true, (118251/1000000)⟩⟩, ⟨.polynomial 13, [68, 50, 9, 54, 30], ⟨48, true, (12869/125000)⟩⟩, ⟨.polynomial 3, [57, 67, 49, 72, 8, 68, 34], ⟨137, true, (156789/1000000)⟩⟩, ⟨.polynomial 15, [49, 18, 64, 9, 1, 54, 28], ⟨46, true, (107741/1000000)⟩⟩, ⟨.polynomial 20, [40, 9, 44, 24, 45, 51, 30], ⟨567, true, (9433/100000)⟩⟩, ⟨.polynomial 16, [61, 43, 10, 55, 57, 51, 26], ⟨568, true, (118371/1000000)⟩⟩, ⟨.polynomial 17, [74, 2, 60], ⟨34, true, (293741/1000000)⟩⟩]
def state8 : List Endpoint := [⟨34, true, (293741/1000000)⟩, ⟨568, true, (118371/1000000)⟩, ⟨567, true, (9433/100000)⟩, ⟨46, true, (107741/1000000)⟩, ⟨137, true, (156789/1000000)⟩, ⟨48, true, (12869/125000)⟩, ⟨14, true, (118251/1000000)⟩, ⟨148, true, (24161/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 21, [8, 72, 18], ⟨45, true, (323977/1000000)⟩⟩, ⟨.polynomial 5, [13], ⟨134, false, (169187/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [42, 59, 70, 77, 1, 65, 58], ⟨456, true, (135249/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [43, 60, 71, 78, 9, 65, 10], ⟨146, true, (42033/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [44, 61, 72, 79, 12, 17, 21], ⟨467, true, (129957/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [45, 62, 73, 80, 76, 9, 49], ⟨167, true, (51653/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [29, 8, 25, 78, 75, 55, 15], ⟨179, true, (122089/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,5, false⟩, [5, 3, 37, 68, 48, 46, 80], ⟨56, false, (716367/1000000)⟩⟩]
def state9 : List Endpoint := [⟨56, false, (716367/1000000)⟩, ⟨179, true, (122089/1000000)⟩, ⟨167, true, (51653/500000)⟩, ⟨467, true, (129957/1000000)⟩, ⟨146, true, (42033/250000)⟩, ⟨456, true, (135249/1000000)⟩, ⟨134, false, (169187/250000)⟩, ⟨45, true, (323977/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [6, 4, 38, 69, 43, 41], ⟨169, false, (578677/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [29, 4, 67, 70, 85, 15, 80], ⟨16, true, (97221/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [44, 60, 64, 28, 10, 87, 86], ⟨37, true, (178983/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [45, 61, 65, 29, 16, 26, 81], ⟨78, true, (68727/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [46, 62, 66, 30, 49, 10], ⟨347, false, (551057/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [46, 6, 65, 67, 16, 3, 27], ⟨67, true, (135317/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [5, 57, 7, 8, 26, 11, 69], ⟨457, true, (138917/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [6, 58, 8, 9, 22, 68, 66], ⟨478, true, (24367/250000)⟩⟩]
def state10 : List Endpoint := [⟨478, true, (24367/250000)⟩, ⟨457, true, (138917/1000000)⟩, ⟨67, true, (135317/1000000)⟩, ⟨347, false, (551057/1000000)⟩, ⟨78, true, (68727/500000)⟩, ⟨37, true, (178983/1000000)⟩, ⟨16, true, (97221/1000000)⟩, ⟨169, false, (578677/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [7, 59, 9, 10, 26, 17, 62], ⟨578, true, (134417/1000000)⟩⟩, ⟨.polynomial 7, [89, 5, 0], ⟨58, true, (364871/1000000)⟩⟩, ⟨.polynomial 8, [4, 85, 61], ⟨69, true, (321317/1000000)⟩⟩, ⟨.polynomial 9, [80, 77, 14], ⟨347, true, (315957/1000000)⟩⟩, ⟨.polynomial 10, [5, 74, 70], ⟨145, true, (324917/1000000)⟩⟩, ⟨.polynomial 11, [75, 73, 14], ⟨149, true, (308089/1000000)⟩⟩, ⟨.polynomial 12, [72, 5, 66], ⟨158, true, (320417/1000000)⟩⟩, ⟨.polynomial 18, [17, 16, 66], ⟨169, true, (63679/200000)⟩⟩]
def state11 : List Endpoint := [⟨169, true, (63679/200000)⟩, ⟨158, true, (320417/1000000)⟩, ⟨149, true, (308089/1000000)⟩, ⟨145, true, (324917/1000000)⟩, ⟨347, true, (315957/1000000)⟩, ⟨69, true, (321317/1000000)⟩, ⟨58, true, (364871/1000000)⟩, ⟨578, true, (134417/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨169, true, (63679/200000)⟩, ⟨158, true, (320417/1000000)⟩, ⟨149, true, (308089/1000000)⟩, ⟨145, true, (324917/1000000)⟩, ⟨347, true, (315957/1000000)⟩, ⟨69, true, (321317/1000000)⟩, ⟨58, true, (364871/1000000)⟩, ⟨478, true, (24367/250000)⟩, ⟨457, true, (138917/1000000)⟩, ⟨67, true, (135317/1000000)⟩, ⟨347, false, (551057/1000000)⟩, ⟨37, true, (178983/1000000)⟩, ⟨56, false, (716367/1000000)⟩, ⟨146, true, (42033/250000)⟩, ⟨134, false, (169187/250000)⟩, ⟨34, true, (293741/1000000)⟩, ⟨137, true, (156789/1000000)⟩, ⟨14, true, (118251/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨124, true, (23343/55000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 16, 20, 22, 24, 28, 30, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 22, [48, 44, 47, 16, 10], ⟨136, true, (12261/125000)⟩⟩, ⟨.polynomial 19, [16, 41, 18, 5, 15], ⟨47, true, (47787/500000)⟩⟩, ⟨.polynomial 0, [50, 44, 48, 5, 25], ⟨148, true, (60537/500000)⟩⟩, ⟨.polynomial 1, [67, 5, 58, 53, 27], ⟨14, true, (23671/200000)⟩⟩, ⟨.polynomial 13, [64, 46, 10, 50, 26], ⟨48, true, (104033/1000000)⟩⟩, ⟨.polynomial 3, [53, 63, 45, 68, 9, 64, 30], ⟨137, true, (156993/1000000)⟩⟩, ⟨.polynomial 15, [45, 17, 60, 10, 1, 50, 24], ⟨46, true, (108267/1000000)⟩⟩, ⟨.polynomial 20, [36, 10, 40, 20, 41, 47, 26], ⟨567, true, (94691/1000000)⟩⟩]
def state12 : List Endpoint := [⟨567, true, (94691/1000000)⟩, ⟨46, true, (108267/1000000)⟩, ⟨137, true, (156993/1000000)⟩, ⟨48, true, (104033/1000000)⟩, ⟨14, true, (23671/200000)⟩, ⟨148, true, (60537/500000)⟩, ⟨47, true, (47787/500000)⟩, ⟨136, true, (12261/125000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 16, [57, 39, 11, 51, 53, 47, 22], ⟨568, true, (119947/1000000)⟩⟩, ⟨.polynomial 17, [70, 2, 56], ⟨34, true, (294267/1000000)⟩⟩, ⟨.polynomial 21, [8, 68, 18], ⟨45, true, (327491/1000000)⟩⟩, ⟨.polynomial 5, [14], ⟨134, false, (675083/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [38, 55, 66, 73, 1, 61, 54], ⟨456, true, (135817/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [39, 56, 67, 74, 9, 61, 10], ⟨146, true, (84123/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [40, 57, 68, 75, 12, 18, 21], ⟨467, true, (4109/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [41, 58, 69, 76, 72, 9, 45], ⟨167, true, (103339/1000000)⟩⟩]
def state13 : List Endpoint := [⟨167, true, (103339/1000000)⟩, ⟨467, true, (4109/31250)⟩, ⟨146, true, (84123/500000)⟩, ⟨456, true, (135817/1000000)⟩, ⟨134, false, (675083/1000000)⟩, ⟨45, true, (327491/1000000)⟩, ⟨34, true, (294267/1000000)⟩, ⟨568, true, (119947/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [28, 8, 25, 74, 71, 51, 16], ⟨179, true, (122261/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,5, false⟩, [5, 3, 16, 64, 44, 42, 76], ⟨56, false, (715839/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [6, 4, 17, 65, 39, 37], ⟨169, false, (578321/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [29, 4, 63, 66, 81, 15, 76], ⟨16, true, (97279/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [40, 56, 60, 28, 10, 83, 82], ⟨37, true, (44767/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [41, 57, 61, 29, 16, 27, 77], ⟨78, true, (13871/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [42, 58, 62, 30, 45, 10], ⟨347, false, (54993/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [42, 6, 61, 63, 16, 3, 28], ⟨67, true, (33953/250000)⟩⟩]
def state14 : List Endpoint := [⟨67, true, (33953/250000)⟩, ⟨347, false, (54993/100000)⟩, ⟨78, true, (13871/100000)⟩, ⟨37, true, (44767/250000)⟩, ⟨16, true, (97279/1000000)⟩, ⟨169, false, (578321/1000000)⟩, ⟨56, false, (715839/1000000)⟩, ⟨179, true, (122261/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [5, 53, 7, 8, 27, 11, 65], ⟨457, true, (69673/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [6, 54, 8, 9, 22, 64, 62], ⟨478, true, (48757/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [7, 55, 9, 10, 27, 17, 58], ⟨578, true, (135267/1000000)⟩⟩, ⟨.polynomial 7, [85, 5, 0], ⟨58, true, (366977/1000000)⟩⟩, ⟨.polynomial 8, [4, 81, 57], ⟨69, true, (80453/250000)⟩⟩, ⟨.polynomial 9, [76, 73, 14], ⟨347, true, (19843/62500)⟩⟩, ⟨.polynomial 10, [5, 70, 66], ⟨145, true, (162673/500000)⟩⟩, ⟨.polynomial 11, [71, 69, 14], ⟨149, true, (308261/1000000)⟩⟩]
def state15 : List Endpoint := [⟨149, true, (308261/1000000)⟩, ⟨145, true, (162673/500000)⟩, ⟨347, true, (19843/62500)⟩, ⟨69, true, (80453/250000)⟩, ⟨58, true, (366977/1000000)⟩, ⟨578, true, (135267/1000000)⟩, ⟨478, true, (48757/500000)⟩, ⟨457, true, (69673/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 12, [68, 5, 62], ⟨158, true, (321267/1000000)⟩⟩, ⟨.polynomial 18, [17, 16, 62], ⟨169, true, (1593/5000)⟩⟩, ⟨.polynomial 22, [82, 78, 81, 28, 11], ⟨136, true, (98323/1000000)⟩⟩, ⟨.polynomial 19, [25, 75, 31, 5, 23], ⟨47, true, (481/5000)⟩⟩, ⟨.polynomial 0, [84, 78, 82, 5, 59], ⟨148, true, (121143/1000000)⟩⟩, ⟨.polynomial 1, [101, 5, 92, 87, 61], ⟨14, true, (118383/1000000)⟩⟩, ⟨.polynomial 13, [98, 80, 10, 84, 60], ⟨48, true, (52187/500000)⟩⟩, ⟨.polynomial 3, [87, 97, 79, 102, 9, 98, 64], ⟨137, true, (393/2500)⟩⟩]
def state16 : List Endpoint := [⟨137, true, (393/2500)⟩, ⟨48, true, (52187/500000)⟩, ⟨14, true, (118383/1000000)⟩, ⟨148, true, (121143/1000000)⟩, ⟨47, true, (481/5000)⟩, ⟨136, true, (98323/1000000)⟩, ⟨169, true, (1593/5000)⟩, ⟨158, true, (321267/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨137, true, (393/2500)⟩, ⟨48, true, (52187/500000)⟩, ⟨14, true, (118383/1000000)⟩, ⟨148, true, (121143/1000000)⟩, ⟨47, true, (481/5000)⟩, ⟨136, true, (98323/1000000)⟩, ⟨169, true, (1593/5000)⟩, ⟨158, true, (321267/1000000)⟩, ⟨145, true, (162673/500000)⟩, ⟨347, true, (19843/62500)⟩, ⟨69, true, (80453/250000)⟩, ⟨58, true, (366977/1000000)⟩, ⟨478, true, (48757/500000)⟩, ⟨457, true, (69673/500000)⟩, ⟨67, true, (33953/250000)⟩, ⟨347, false, (54993/100000)⟩, ⟨37, true, (44767/250000)⟩, ⟨56, false, (715839/1000000)⟩, ⟨146, true, (84123/500000)⟩, ⟨134, false, (675083/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨124, true, (23343/55000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 19, 22, 26, 28, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 15, [41, 16, 56, 9, 1, 46, 20], ⟨46, true, (5431/50000)⟩⟩, ⟨.polynomial 20, [32, 9, 36, 19, 37, 43, 22], ⟨567, true, (47389/500000)⟩⟩, ⟨.polynomial 16, [53, 35, 10, 47, 49, 43, 21], ⟨568, true, (60151/500000)⟩⟩, ⟨.polynomial 17, [66, 2, 52], ⟨34, true, (14731/50000)⟩⟩, ⟨.polynomial 21, [8, 64, 17], ⟨45, true, (164273/500000)⟩⟩, ⟨.polynomial 5, [13], ⟨134, false, (337327/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [34, 51, 62, 69, 1, 57, 50], ⟨456, true, (135987/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [35, 52, 63, 70, 9, 57, 10], ⟨146, true, (42069/250000)⟩⟩]
def state17 : List Endpoint := [⟨146, true, (42069/250000)⟩, ⟨456, true, (135987/1000000)⟩, ⟨134, false, (337327/500000)⟩, ⟨45, true, (164273/500000)⟩, ⟨34, true, (14731/50000)⟩, ⟨568, true, (60151/500000)⟩, ⟨567, true, (47389/500000)⟩, ⟨46, true, (5431/50000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [36, 53, 64, 71, 12, 17, 20], ⟨467, true, (132167/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [37, 54, 65, 72, 68, 9, 41], ⟨167, true, (103373/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [27, 8, 24, 70, 67, 47, 16], ⟨179, true, (122309/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,5, false⟩, [5, 3, 16, 60, 40, 38, 72], ⟨56, false, (89459/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [6, 4, 17, 61, 35, 33], ⟨169, false, (57821/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [28, 4, 59, 62, 77, 15, 72], ⟨16, true, (24323/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [36, 52, 56, 27, 10, 79, 78], ⟨37, true, (1433/8000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [37, 53, 57, 28, 16, 26, 73], ⟨78, true, (27821/200000)⟩⟩]
def state18 : List Endpoint := [⟨78, true, (27821/200000)⟩, ⟨37, true, (1433/8000)⟩, ⟨16, true, (24323/250000)⟩, ⟨169, false, (57821/100000)⟩, ⟨56, false, (89459/125000)⟩, ⟨179, true, (122309/1000000)⟩, ⟨167, true, (103373/1000000)⟩, ⟨467, true, (132167/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [38, 54, 58, 29, 41, 10], ⟨347, false, (549639/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [38, 6, 57, 59, 16, 3, 27], ⟨67, true, (16997/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [5, 49, 7, 8, 26, 11, 61], ⟨457, true, (139463/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [6, 50, 8, 9, 22, 60, 58], ⟨478, true, (48763/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [7, 51, 9, 10, 27, 17, 54], ⟨578, true, (135489/1000000)⟩⟩, ⟨.polynomial 7, [81, 5, 0], ⟨58, true, (183797/500000)⟩⟩, ⟨.polynomial 8, [4, 77, 53], ⟨69, true, (40247/125000)⟩⟩, ⟨.polynomial 9, [72, 69, 14], ⟨347, true, (318167/1000000)⟩⟩]
def state19 : List Endpoint := [⟨347, true, (318167/1000000)⟩, ⟨69, true, (40247/125000)⟩, ⟨58, true, (183797/500000)⟩, ⟨578, true, (135489/1000000)⟩, ⟨478, true, (48763/500000)⟩, ⟨457, true, (139463/1000000)⟩, ⟨67, true, (16997/125000)⟩, ⟨347, false, (549639/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 10, [5, 66, 62], ⟨145, true, (325463/1000000)⟩⟩, ⟨.polynomial 11, [67, 65, 14], ⟨149, true, (308309/1000000)⟩⟩, ⟨.polynomial 12, [64, 5, 58], ⟨158, true, (321489/1000000)⟩⟩, ⟨.polynomial 18, [17, 16, 58], ⟨169, true, (159341/500000)⟩⟩, ⟨.polynomial 22, [78, 74, 77, 28, 11], ⟨136, true, (9841/100000)⟩⟩, ⟨.polynomial 19, [25, 71, 31, 5, 23], ⟨47, true, (48221/500000)⟩⟩, ⟨.polynomial 0, [80, 74, 78, 5, 55], ⟨148, true, (60581/500000)⟩⟩, ⟨.polynomial 1, [97, 5, 88, 83, 57], ⟨14, true, (11839/100000)⟩⟩]
def state20 : List Endpoint := [⟨14, true, (11839/100000)⟩, ⟨148, true, (60581/500000)⟩, ⟨47, true, (48221/500000)⟩, ⟨136, true, (9841/100000)⟩, ⟨169, true, (159341/500000)⟩, ⟨158, true, (321489/1000000)⟩, ⟨149, true, (308309/1000000)⟩, ⟨145, true, (325463/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨14, true, (11839/100000)⟩, ⟨148, true, (60581/500000)⟩, ⟨47, true, (48221/500000)⟩, ⟨136, true, (9841/100000)⟩, ⟨169, true, (159341/500000)⟩, ⟨158, true, (321489/1000000)⟩, ⟨145, true, (325463/1000000)⟩, ⟨347, true, (318167/1000000)⟩, ⟨69, true, (40247/125000)⟩, ⟨58, true, (183797/500000)⟩, ⟨478, true, (48763/500000)⟩, ⟨457, true, (139463/1000000)⟩, ⟨67, true, (16997/125000)⟩, ⟨347, false, (549639/1000000)⟩, ⟨37, true, (1433/8000)⟩, ⟨56, false, (89459/125000)⟩, ⟨146, true, (42069/250000)⟩, ⟨134, false, (337327/500000)⟩, ⟨378, false, (51451/100000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨124, true, (23343/55000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 17, 20, 24, 26, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 13, [60, 42, 9, 46, 22], ⟨48, true, (104473/1000000)⟩⟩, ⟨.polynomial 3, [49, 59, 41, 64, 8, 60, 26], ⟨137, true, (157291/1000000)⟩⟩, ⟨.polynomial 15, [41, 16, 56, 9, 1, 46, 20], ⟨46, true, (108771/1000000)⟩⟩, ⟨.polynomial 20, [32, 9, 36, 19, 37, 43, 22], ⟨567, true, (47401/500000)⟩⟩, ⟨.polynomial 16, [53, 35, 10, 47, 49, 43, 21], ⟨568, true, (24079/200000)⟩⟩, ⟨.polynomial 17, [66, 2, 52], ⟨34, true, (294771/1000000)⟩⟩, ⟨.polynomial 21, [8, 64, 17], ⟨45, true, (65781/200000)⟩⟩, ⟨.polynomial 5, [13], ⟨134, false, (674537/1000000)⟩⟩]
def state21 : List Endpoint := [⟨134, false, (674537/1000000)⟩, ⟨45, true, (65781/200000)⟩, ⟨34, true, (294771/1000000)⟩, ⟨568, true, (24079/200000)⟩, ⟨567, true, (47401/500000)⟩, ⟨46, true, (108771/1000000)⟩, ⟨137, true, (157291/1000000)⟩, ⟨48, true, (104473/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [34, 51, 62, 69, 1, 57, 50], ⟨456, true, (27209/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [35, 52, 63, 70, 9, 57, 10], ⟨146, true, (42071/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [36, 53, 64, 71, 12, 17, 20], ⟨467, true, (66221/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [37, 54, 65, 72, 68, 9, 41], ⟨167, true, (103387/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [27, 8, 24, 70, 67, 47, 16], ⟨179, true, (61163/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,5, false⟩, [5, 3, 16, 60, 40, 38, 72], ⟨56, false, (35781/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [6, 4, 17, 61, 35, 33], ⟨169, false, (9034/15625)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [28, 4, 59, 62, 77, 15, 72], ⟨16, true, (6081/62500)⟩⟩]
def state22 : List Endpoint := [⟨16, true, (6081/62500)⟩, ⟨169, false, (9034/15625)⟩, ⟨56, false, (35781/50000)⟩, ⟨179, true, (61163/500000)⟩, ⟨167, true, (103387/1000000)⟩, ⟨467, true, (66221/500000)⟩, ⟨146, true, (42071/250000)⟩, ⟨456, true, (27209/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [36, 52, 56, 27, 10, 79, 78], ⟨37, true, (3583/20000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [37, 53, 57, 28, 16, 26, 73], ⟨78, true, (139221/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [38, 54, 58, 29, 41, 10], ⟨347, false, (13739/25000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [38, 6, 57, 59, 16, 3, 27], ⟨67, true, (136037/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [5, 49, 7, 8, 26, 11, 61], ⟨457, true, (69749/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [6, 50, 8, 9, 22, 60, 58], ⟨478, true, (97529/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [7, 51, 9, 10, 27, 17, 54], ⟨578, true, (33887/250000)⟩⟩, ⟨.polynomial 7, [81, 5, 0], ⟨58, true, (367769/1000000)⟩⟩]
def state23 : List Endpoint := [⟨58, true, (367769/1000000)⟩, ⟨578, true, (33887/250000)⟩, ⟨478, true, (97529/1000000)⟩, ⟨457, true, (69749/500000)⟩, ⟨67, true, (136037/1000000)⟩, ⟨347, false, (13739/25000)⟩, ⟨78, true, (139221/1000000)⟩, ⟨37, true, (3583/20000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 8, [4, 77, 53], ⟨69, true, (322037/1000000)⟩⟩, ⟨.polynomial 9, [72, 69, 14], ⟨347, true, (159221/500000)⟩⟩, ⟨.polynomial 10, [5, 66, 62], ⟨145, true, (162749/500000)⟩⟩, ⟨.polynomial 11, [67, 65, 14], ⟨149, true, (154163/500000)⟩⟩, ⟨.polynomial 12, [64, 5, 58], ⟨158, true, (80387/250000)⟩⟩, ⟨.polynomial 18, [17, 16, 58], ⟨169, true, (318713/1000000)⟩⟩, ⟨.polynomial 22, [78, 74, 77, 28, 11], ⟨136, true, (2461/25000)⟩⟩, ⟨.polynomial 19, [25, 71, 31, 5, 23], ⟨47, true, (96531/1000000)⟩⟩]
def state24 : List Endpoint := [⟨47, true, (96531/1000000)⟩, ⟨136, true, (2461/25000)⟩, ⟨169, true, (318713/1000000)⟩, ⟨158, true, (80387/250000)⟩, ⟨149, true, (154163/500000)⟩, ⟨145, true, (162749/500000)⟩, ⟨347, true, (159221/500000)⟩, ⟨69, true, (322037/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨47, true, (96531/1000000)⟩, ⟨136, true, (2461/25000)⟩, ⟨169, true, (318713/1000000)⟩, ⟨158, true, (80387/250000)⟩, ⟨149, true, (154163/500000)⟩, ⟨145, true, (162749/500000)⟩, ⟨347, true, (159221/500000)⟩, ⟨69, true, (322037/1000000)⟩, ⟨58, true, (367769/1000000)⟩, ⟨478, true, (97529/1000000)⟩, ⟨457, true, (69749/500000)⟩, ⟨67, true, (136037/1000000)⟩, ⟨347, false, (13739/25000)⟩, ⟨37, true, (3583/20000)⟩, ⟨56, false, (35781/50000)⟩, ⟨146, true, (42071/250000)⟩, ⟨134, false, (674537/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨124, true, (23343/55000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 18, 22, 24, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 0, [47, 41, 45, 5, 22], ⟨148, true, (7573/62500)⟩⟩, ⟨.polynomial 1, [64, 5, 55, 50, 24], ⟨14, true, (118393/1000000)⟩⟩, ⟨.polynomial 13, [61, 43, 10, 47, 23], ⟨48, true, (52251/500000)⟩⟩, ⟨.polynomial 3, [50, 60, 42, 65, 9, 61, 27], ⟨137, true, (9833/62500)⟩⟩, ⟨.polynomial 15, [42, 17, 57, 10, 1, 47, 21], ⟨46, true, (108831/1000000)⟩⟩, ⟨.polynomial 20, [33, 10, 37, 20, 38, 44, 23], ⟨567, true, (94809/1000000)⟩⟩, ⟨.polynomial 16, [54, 36, 11, 48, 50, 44, 22], ⟨568, true, (6021/50000)⟩⟩, ⟨.polynomial 17, [67, 2, 53], ⟨34, true, (294831/1000000)⟩⟩]
def state25 : List Endpoint := [⟨34, true, (294831/1000000)⟩, ⟨568, true, (6021/50000)⟩, ⟨567, true, (94809/1000000)⟩, ⟨46, true, (108831/1000000)⟩, ⟨137, true, (9833/62500)⟩, ⟨48, true, (52251/500000)⟩, ⟨14, true, (118393/1000000)⟩, ⟨148, true, (7573/62500)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 21, [8, 65, 18], ⟨45, true, (329029/1000000)⟩⟩, ⟨.polynomial 5, [14], ⟨134, false, (337251/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [35, 52, 63, 70, 1, 58, 51], ⟨456, true, (27213/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [36, 53, 64, 71, 9, 58, 10], ⟨146, true, (168287/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [37, 54, 65, 72, 12, 18, 21], ⟨467, true, (132547/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [38, 55, 66, 73, 69, 9, 42], ⟨167, true, (103393/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [28, 8, 25, 71, 68, 48, 16], ⟨179, true, (122333/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,5, false⟩, [5, 3, 16, 61, 41, 39, 73], ⟨56, false, (715603/1000000)⟩⟩]
def state26 : List Endpoint := [⟨56, false, (715603/1000000)⟩, ⟨179, true, (122333/1000000)⟩, ⟨167, true, (103393/1000000)⟩, ⟨467, true, (132547/1000000)⟩, ⟨146, true, (168287/1000000)⟩, ⟨456, true, (27213/200000)⟩, ⟨134, false, (337251/500000)⟩, ⟨45, true, (329029/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [6, 4, 17, 62, 36, 34], ⟨169, false, (115633/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [29, 4, 60, 63, 78, 15, 73], ⟨16, true, (97297/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [37, 53, 57, 28, 10, 80, 79], ⟨37, true, (4479/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [38, 54, 58, 29, 16, 27, 74], ⟨78, true, (69627/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [39, 55, 59, 30, 42, 10], ⟨347, false, (17173/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [39, 6, 58, 60, 16, 3, 28], ⟨67, true, (6803/50000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [5, 50, 7, 8, 27, 11, 62], ⟨457, true, (13951/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [6, 51, 8, 9, 22, 61, 59], ⟨478, true, (9753/100000)⟩⟩]
def state27 : List Endpoint := [⟨478, true, (9753/100000)⟩, ⟨457, true, (13951/100000)⟩, ⟨67, true, (6803/50000)⟩, ⟨347, false, (17173/31250)⟩, ⟨78, true, (69627/500000)⟩, ⟨37, true, (4479/25000)⟩, ⟨16, true, (97297/1000000)⟩, ⟨169, false, (115633/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [7, 52, 9, 10, 27, 17, 55], ⟨578, true, (33891/250000)⟩⟩, ⟨.polynomial 7, [82, 5, 0], ⟨58, true, (183909/500000)⟩⟩, ⟨.polynomial 8, [4, 78, 54], ⟨69, true, (16103/50000)⟩⟩, ⟨.polynomial 9, [73, 70, 14], ⟨347, true, (318547/1000000)⟩⟩, ⟨.polynomial 10, [5, 67, 63], ⟨145, true, (32551/100000)⟩⟩, ⟨.polynomial 11, [68, 66, 14], ⟨149, true, (308333/1000000)⟩⟩, ⟨.polynomial 12, [65, 5, 59], ⟨158, true, (80391/250000)⟩⟩, ⟨.polynomial 18, [17, 16, 59], ⟨169, true, (159363/500000)⟩⟩]
def state28 : List Endpoint := [⟨169, true, (159363/500000)⟩, ⟨158, true, (80391/250000)⟩, ⟨149, true, (308333/1000000)⟩, ⟨145, true, (32551/100000)⟩, ⟨347, true, (318547/1000000)⟩, ⟨69, true, (16103/50000)⟩, ⟨58, true, (183909/500000)⟩, ⟨578, true, (33891/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 22, [79, 75, 78, 28, 11], ⟨136, true, (98451/1000000)⟩⟩, ⟨.polynomial 19, [25, 72, 31, 5, 23], ⟨47, true, (24141/250000)⟩⟩, ⟨.polynomial 0, [81, 75, 79, 5, 56], ⟨148, true, (12117/100000)⟩⟩, ⟨.polynomial 1, [98, 5, 89, 84, 58], ⟨14, true, (59197/500000)⟩⟩, ⟨.polynomial 13, [95, 77, 10, 81, 57], ⟨48, true, (10451/100000)⟩⟩, ⟨.polynomial 3, [84, 94, 76, 99, 9, 95, 61], ⟨137, true, (78671/500000)⟩⟩, ⟨.polynomial 15, [76, 19, 91, 10, 1, 81, 55], ⟨46, true, (108853/1000000)⟩⟩, ⟨.polynomial 20, [67, 10, 71, 27, 72, 78, 57], ⟨567, true, (23703/250000)⟩⟩]
def state29 : List Endpoint := [⟨567, true, (23703/250000)⟩, ⟨46, true, (108853/1000000)⟩, ⟨137, true, (78671/500000)⟩, ⟨48, true, (10451/100000)⟩, ⟨14, true, (59197/500000)⟩, ⟨148, true, (12117/100000)⟩, ⟨47, true, (24141/250000)⟩, ⟨136, true, (98451/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨567, true, (23703/250000)⟩, ⟨46, true, (108853/1000000)⟩, ⟨137, true, (78671/500000)⟩, ⟨48, true, (10451/100000)⟩, ⟨14, true, (59197/500000)⟩, ⟨148, true, (12117/100000)⟩, ⟨47, true, (24141/250000)⟩, ⟨136, true, (98451/1000000)⟩, ⟨169, true, (159363/500000)⟩, ⟨158, true, (80391/250000)⟩, ⟨145, true, (32551/100000)⟩, ⟨347, true, (318547/1000000)⟩, ⟨69, true, (16103/50000)⟩, ⟨58, true, (183909/500000)⟩, ⟨478, true, (9753/100000)⟩, ⟨457, true, (13951/100000)⟩, ⟨67, true, (6803/50000)⟩, ⟨16, true, (97297/1000000)⟩, ⟨56, false, (715603/1000000)⟩, ⟨134, false, (337251/500000)⟩, ⟨378, false, (51451/100000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨124, true, (23343/55000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 22, 24, 30, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 16, [51, 33, 10, 45, 47, 41, 19], ⟨568, true, (30107/250000)⟩⟩, ⟨.polynomial 17, [64, 2, 50], ⟨34, true, (294853/1000000)⟩⟩, ⟨.polynomial 21, [8, 62, 17], ⟨45, true, (164537/500000)⟩⟩, ⟨.polynomial 5, [13], ⟨134, false, (67449/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [32, 49, 60, 67, 1, 55, 48], ⟨456, true, (17009/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [33, 50, 61, 68, 9, 55, 10], ⟨146, true, (5259/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [34, 51, 62, 69, 12, 17, 20], ⟨467, true, (132587/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [35, 52, 63, 70, 66, 9, 39], ⟨167, true, (25849/250000)⟩⟩]
def state30 : List Endpoint := [⟨167, true, (25849/250000)⟩, ⟨467, true, (132587/1000000)⟩, ⟨146, true, (5259/31250)⟩, ⟨456, true, (17009/125000)⟩, ⟨134, false, (67449/100000)⟩, ⟨45, true, (164537/500000)⟩, ⟨34, true, (294853/1000000)⟩, ⟨568, true, (30107/250000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [26, 8, 24, 68, 65, 45, 16], ⟨179, true, (24467/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,5, false⟩, [5, 3, 16, 58, 38, 36, 70], ⟨56, false, (715597/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [6, 4, 17, 59, 33, 31], ⟨169, false, (578161/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [33, 49, 53, 26, 9, 76, 75], ⟨37, true, (179163/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [34, 50, 54, 27, 15, 25, 70], ⟨78, true, (139263/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [35, 51, 55, 28, 38, 9], ⟨347, false, (68691/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [35, 5, 54, 56, 15, 31, 26], ⟨67, true, (136069/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [4, 46, 6, 7, 25, 10, 58], ⟨457, true, (69757/500000)⟩⟩]
def state31 : List Endpoint := [⟨457, true, (69757/500000)⟩, ⟨67, true, (136069/1000000)⟩, ⟨347, false, (68691/125000)⟩, ⟨78, true, (139263/1000000)⟩, ⟨37, true, (179163/1000000)⟩, ⟨169, false, (578161/1000000)⟩, ⟨56, false, (715597/1000000)⟩, ⟨179, true, (24467/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [5, 47, 7, 8, 21, 57, 55], ⟨478, true, (97531/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [6, 48, 8, 9, 26, 16, 51], ⟨578, true, (135569/1000000)⟩⟩, ⟨.polynomial 7, [78, 5, 0], ⟨58, true, (45979/125000)⟩⟩, ⟨.polynomial 8, [4, 74, 50], ⟨69, true, (322069/1000000)⟩⟩, ⟨.polynomial 9, [69, 66, 13], ⟨347, true, (318587/1000000)⟩⟩, ⟨.polynomial 10, [5, 63, 59], ⟨145, true, (162757/500000)⟩⟩, ⟨.polynomial 11, [64, 62, 13], ⟨149, true, (61667/200000)⟩⟩, ⟨.polynomial 12, [61, 5, 55], ⟨158, true, (321569/1000000)⟩⟩]
def state32 : List Endpoint := [⟨158, true, (321569/1000000)⟩, ⟨149, true, (61667/200000)⟩, ⟨145, true, (162757/500000)⟩, ⟨347, true, (318587/1000000)⟩, ⟨69, true, (322069/1000000)⟩, ⟨58, true, (45979/125000)⟩, ⟨578, true, (135569/1000000)⟩, ⟨478, true, (97531/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 18, [16, 15, 55], ⟨169, true, (318731/1000000)⟩⟩, ⟨.polynomial 22, [75, 71, 74, 27, 11], ⟨136, true, (49227/500000)⟩⟩, ⟨.polynomial 19, [24, 68, 30, 5, 22], ⟨47, true, (1509/15625)⟩⟩, ⟨.polynomial 1, [93, 4, 84, 79, 53], ⟨14, true, (23679/200000)⟩⟩, ⟨.polynomial 13, [90, 72, 9, 76, 52], ⟨48, true, (1633/15625)⟩⟩, ⟨.polynomial 3, [79, 89, 71, 94, 8, 90, 56], ⟨137, true, (39337/250000)⟩⟩, ⟨.polynomial 15, [71, 18, 86, 9, 1, 76, 50], ⟨46, true, (108861/1000000)⟩⟩, ⟨.polynomial 16, [82, 64, 9, 76, 78, 72, 27], ⟨568, true, (120431/1000000)⟩⟩]
def state33 : List Endpoint := [⟨568, true, (120431/1000000)⟩, ⟨46, true, (108861/1000000)⟩, ⟨137, true, (39337/250000)⟩, ⟨48, true, (1633/15625)⟩, ⟨14, true, (23679/200000)⟩, ⟨47, true, (1509/15625)⟩, ⟨136, true, (49227/500000)⟩, ⟨169, true, (318731/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨568, true, (120431/1000000)⟩, ⟨46, true, (108861/1000000)⟩, ⟨137, true, (39337/250000)⟩, ⟨14, true, (23679/200000)⟩, ⟨47, true, (1509/15625)⟩, ⟨136, true, (49227/500000)⟩, ⟨169, true, (318731/1000000)⟩, ⟨158, true, (321569/1000000)⟩, ⟨145, true, (162757/500000)⟩, ⟨347, true, (318587/1000000)⟩, ⟨69, true, (322069/1000000)⟩, ⟨478, true, (97531/1000000)⟩, ⟨457, true, (69757/500000)⟩, ⟨67, true, (136069/1000000)⟩, ⟨56, false, (715597/1000000)⟩, ⟨567, true, (23703/250000)⟩, ⟨148, true, (12117/100000)⟩, ⟨16, true, (97297/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨38, false, (31657/55000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨124, true, (23343/55000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 15, 16, 17, 22, 32, 37, 49, 53, 54, 55, 57, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 95] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 21, [4, 51, 12], ⟨45, true, (32909/100000)⟩⟩, ⟨.polynomial 5, [9], ⟨134, false, (337243/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [24, 39, 50, 54, 1, 45, 38], ⟨456, true, (5443/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [25, 40, 51, 55, 6, 45, 19], ⟨146, true, (168289/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [26, 41, 52, 56, 8, 13, 15], ⟨467, true, (132601/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [27, 42, 53, 57, 55, 7, 30], ⟨167, true, (103397/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [20, 21, 19, 57, 55, 36, 12], ⟨179, true, (3823/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [5, 3, 12, 48, 27, 25], ⟨169, false, (7227/12500)⟩⟩]
def state34 : List Endpoint := [⟨169, false, (7227/12500)⟩, ⟨179, true, (3823/31250)⟩, ⟨167, true, (103397/1000000)⟩, ⟨467, true, (132601/1000000)⟩, ⟨146, true, (168289/1000000)⟩, ⟨456, true, (5443/40000)⟩, ⟨134, false, (337243/500000)⟩, ⟨45, true, (32909/100000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [27, 39, 42, 20, 29, 6], ⟨347, false, (21981/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [27, 2, 41, 43, 10, 26, 19], ⟨67, true, (17009/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [2, 34, 3, 4, 18, 7, 45], ⟨457, true, (27903/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [3, 35, 4, 5, 18, 11, 38], ⟨578, true, (13557/100000)⟩⟩, ⟨.polynomial 8, [2, 59, 36], ⟨69, true, (40259/125000)⟩⟩, ⟨.polynomial 9, [54, 51, 8], ⟨347, true, (318601/1000000)⟩⟩, ⟨.polynomial 10, [3, 48, 45], ⟨145, true, (65103/200000)⟩⟩, ⟨.polynomial 11, [49, 47, 8], ⟨149, true, (19271/62500)⟩⟩]
def state35 : List Endpoint := [⟨149, true, (19271/62500)⟩, ⟨145, true, (65103/200000)⟩, ⟨347, true, (318601/1000000)⟩, ⟨69, true, (40259/125000)⟩, ⟨578, true, (13557/100000)⟩, ⟨457, true, (27903/200000)⟩, ⟨67, true, (17009/125000)⟩, ⟨347, false, (21981/40000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨149, true, (19271/62500)⟩, ⟨145, true, (65103/200000)⟩, ⟨347, true, (318601/1000000)⟩, ⟨69, true, (40259/125000)⟩, ⟨578, true, (13557/100000)⟩, ⟨347, false, (21981/40000)⟩, ⟨179, true, (3823/31250)⟩, ⟨167, true, (103397/1000000)⟩, ⟨146, true, (168289/1000000)⟩, ⟨134, false, (337243/500000)⟩, ⟨137, true, (39337/250000)⟩, ⟨16, true, (97297/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨124, true, (23343/55000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 7, 9, 10, 12, 14, 18, 33, 34, 36, 39, 40, 41, 42, 43, 44, 45, 47, 49, 50, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 12, [21, 4, 16], ⟨158, true, (32157/100000)⟩⟩, ⟨.polynomial 23, [17, 7, 15], ⟨189, true, (19271/62500)⟩⟩, ⟨.polynomial 22, [31, 27, 30, 12, 7], ⟨136, true, (12307/125000)⟩⟩, ⟨.polynomial 24, [36, 26, 28, 34, 35, 11, 12], ⟨267, true, (94547/1000000)⟩⟩, ⟨.polynomial 20, [19, 5, 23, 12, 24, 27, 16], ⟨567, true, (94813/1000000)⟩⟩, ⟨.polynomial 16, [35, 22, 6, 29, 31, 27, 14], ⟨568, true, (7527/62500)⟩⟩, ⟨.polynomial 5, [7], ⟨134, false, (134897/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [0, 15, 4, 35, 20, 19], ⟨169, false, (578159/1000000)⟩⟩]
def state36 : List Endpoint := [⟨169, false, (578159/1000000)⟩, ⟨134, false, (134897/200000)⟩, ⟨568, true, (7527/62500)⟩, ⟨567, true, (94813/1000000)⟩, ⟨267, true, (94547/1000000)⟩, ⟨136, true, (12307/125000)⟩, ⟨189, true, (19271/62500)⟩, ⟨158, true, (32157/100000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [0, 23, 14, 15, 7, 2, 26], ⟨578, true, (135571/1000000)⟩⟩]
def state37 : List Endpoint := [⟨578, true, (135571/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-19271/62500),[])]
def factor2 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-19271/62500),[])]
def factor3 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-97297/1000000),[])]
def factor4 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-318601/1000000),[])]
def factor5 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-168289/1000000),[])]
def factor6 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-40259/125000),[])]
def factor9 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10]), ((-135571/1000000),[])]
namespace CoordinateRelation11
def rel : Relation := Relation.quad (3,8,9,1) [6, 7] false
end CoordinateRelation11
def factor11 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-93/125),[])]
def factor12 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-94547/1000000),[])]
def factor13 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-94813/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state37, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (19271/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((19271/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (19271/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((19271/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (97297/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((97297/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (318601/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((318601/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (168289/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((168289/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (40259/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((40259/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨578, true, (135571/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)
    change (((135571/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,9,1) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation11.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation11.rel.index facts true).getD [] = (CoordinateRelation11.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation11.rel.terms) hs (by decide +kernel) hr
    unfold factor11
    norm_num [CoordinateRelation11.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨267, true, (94547/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((94547/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (94813/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((94813/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(31657/55000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((233733/1000000),(220/251)), ((31/251),(604709/1000000)), ((140243/1000000),(384161/500000)), ((258709/500000),(220/251)), ((25207/40000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((366377/500000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((64607/500000),(220/251)), ((31/251),(309651/500000)), ((31/251),(431207/500000)), ((258709/500000),(220/251)), ((611627/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((366377/500000),1)]
def cutGroup0 : List Cut := [⟨0,10,true,(611627/1000000)⟩, ⟨1,13,true,(279777/500000)⟩, ⟨2,13,true,(366377/500000)⟩, ⟨3,6,true,(64607/500000)⟩, ⟨4,8,false,(431207/500000)⟩, ⟨5,7,false,(354103/500000)⟩, ⟨6,9,true,(258709/500000)⟩, ⟨7,7,false,(309651/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨8,6,true,(29153/200000)⟩, ⟨9,8,true,(140243/1000000)⟩, ⟨10,8,false,(789821/1000000)⟩, ⟨11,10,true,(25207/40000)⟩, ⟨12,6,true,(233733/1000000)⟩, ⟨13,8,false,(384161/500000)⟩, ⟨7,7,false,(604709/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state37, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hEHP hEHQ hAFP hAFQ hAPR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hkept3 := retain_endpoints hstate2 retainChecked3
  have hstate3 := replayWithCorners_sound hs hx hr hkept3 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hkept7 := retain_endpoints hstate6 retainChecked7
  have hstate7 := replayWithCorners_sound hs hx hr hkept7 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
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
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  exact coordinate_bounds p hs hstate37


end Stage0

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8))) : Stage0.terminalBox.Holds (coords a h b c e f X) := by
  exact Stage0.phaseOne_box p hc hEHP hEHQ hAFP hAFQ hAPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRpmmmp
