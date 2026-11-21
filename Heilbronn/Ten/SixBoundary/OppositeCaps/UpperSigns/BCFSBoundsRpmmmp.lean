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

/-! The scalar contradiction of the BC/FS route BoundsRpmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmp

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

def facts : List SFact := [Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (4,6,9) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (7,2,4) true, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,9) false, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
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
  let tb8 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (6,0,9) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,2,4) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,2,1) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central false, .hull 5, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
  let tb17 := (Bracket.fact (7,8,1) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht16 (by rfl)
  exact ht17

def seeds : List Endpoint := [⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨235, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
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
    cap_seed hs (3,4,5) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((31657/55000))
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
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,5,6,7⟩
def clause : Clause := [[(-1,[35, 367]), (-1,[36, 357]), (1,[37, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C12

namespace C13
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C13

namespace C14
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C14

namespace C15
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 0 1 6 8
def clause : Clause := [[(-1,[16, 358]), (1,[168, 35]), (-1,[68, 135]), (-1,[18, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    signed_clause hs C12.terms (by simpa [C12.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C13.terms (by
      have h := p.upper_area.1
      norm_num [C13.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C14.terms (by
      have h := p.upper_area.2
      norm_num [C14.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 53, 32], ⟨56, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [10, 48, 32], ⟨37, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [58, 51, 57, 56, 13], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [57, 31, 56, 34, 1], ⟨356, true, (105997/1000000)⟩⟩, ⟨.polynomial 4, [39, 28, 38, 30, 10], ⟨148, true, (22731/200000)⟩⟩, ⟨.polynomial 5, [59, 23, 52, 1, 4], ⟨357, true, (26937/250000)⟩⟩, ⟨.polynomial 6, [3, 25, 50, 39, 9], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 7, [43, 49, 58, 34, 61, 29, 17], ⟨568, true, (24299/200000)⟩⟩]
def state0 : List Endpoint := [⟨568, true, (24299/200000)⟩, ⟨15, true, (21567/200000)⟩, ⟨357, true, (26937/250000)⟩, ⟨148, true, (22731/200000)⟩, ⟨356, true, (105997/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨37, false, (138099/200000)⟩, ⟨56, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [41, 50, 1, 35, 5, 0, 17], ⟨168, true, (99781/1000000)⟩⟩, ⟨.polynomial 9, [18, 62, 5], ⟨56, false, (338749/500000)⟩⟩, ⟨.polynomial 10, [19, 57, 4], ⟨37, false, (675747/1000000)⟩⟩, ⟨.polynomial 11, [41, 38, 2], ⟨138, true, (285781/1000000)⟩⟩, ⟨.polynomial 12, [5], ⟨13, true, (21567/200000)⟩⟩, ⟨.polynomial 13, [39], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 14, [47], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [24, 9, 62, 67, 27, 22], ⟨237, false, (633807/1000000)⟩⟩]
def state1 : List Endpoint := [⟨237, false, (633807/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (21567/200000)⟩, ⟨138, true, (285781/1000000)⟩, ⟨37, false, (675747/1000000)⟩, ⟨56, false, (338749/500000)⟩, ⟨168, true, (99781/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [25, 10, 63, 68, 3, 21], ⟨137, false, (66249/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [6, 45, 60, 70, 71, 11], ⟨356, true, (5517/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [26, 45, 60, 71, 64, 47, 32], ⟨167, true, (123053/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [9, 37, 62, 66, 73, 1], ⟨357, true, (110411/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [4, 48, 58, 60, 75, 7, 66], ⟨16, true, (11897/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [26, 42, 51, 3, 30, 14], ⟨56, false, (659579/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [27, 43, 52, 4, 27], ⟨156, false, (134631/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,9, true⟩, [28, 44, 53, 5, 27, 23], ⟨569, false, (316431/500000)⟩⟩]
def state2 : List Endpoint := [⟨569, false, (316431/500000)⟩, ⟨156, false, (134631/200000)⟩, ⟨56, false, (659579/1000000)⟩, ⟨16, true, (11897/125000)⟩, ⟨357, true, (110411/1000000)⟩, ⟨167, true, (123053/1000000)⟩, ⟨356, true, (5517/50000)⟩, ⟨137, false, (66249/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [29, 44, 53, 4, 58, 48, 19], ⟨478, true, (95601/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [8, 6, 53, 55, 58, 5], ⟨356, true, (56461/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [9, 7, 54, 56, 60, 21, 1], ⟨468, true, (12033/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [29, 47, 50, 52, 77, 75, 6], ⟨67, true, (30851/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [5, 9, 46, 48, 61, 2], ⟨357, true, (2787/25000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [5, 42, 44, 47, 22, 8, 73], ⟨17, true, (95499/1000000)⟩⟩, ⟨.polynomial 15, [83, 2, 58], ⟨37, true, (77351/250000)⟩⟩, ⟨.polynomial 16, [78, 3, 49], ⟨56, true, (77351/250000)⟩⟩]
def state3 : List Endpoint := [⟨56, true, (77351/250000)⟩, ⟨37, true, (77351/250000)⟩, ⟨17, true, (95499/1000000)⟩, ⟨357, true, (2787/25000)⟩, ⟨67, true, (30851/250000)⟩, ⟨468, true, (12033/125000)⟩, ⟨356, true, (56461/500000)⟩, ⟨478, true, (95601/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨56, true, (77351/250000)⟩, ⟨37, true, (77351/250000)⟩, ⟨17, true, (95499/1000000)⟩, ⟨357, true, (2787/25000)⟩, ⟨468, true, (12033/125000)⟩, ⟨56, false, (659579/1000000)⟩, ⟨16, true, (11897/125000)⟩, ⟨167, true, (123053/1000000)⟩, ⟨137, false, (66249/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨138, true, (285781/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 5, 10, 11, 13, 15, 17, 18, 20, 25, 32, 33, 35, 36, 37, 39, 40, 41, 43, 44, 45, 47, 48, 49, 50, 51, 52, 55, 56, 58, 59, 60, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 79, 85, 86, 87, 88] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 17, [35, 34, 7], ⟨137, true, (309053/1000000)⟩⟩, ⟨.polynomial 18, [30, 28, 8], ⟨156, true, (309053/1000000)⟩⟩, ⟨.polynomial 2, [54, 14, 53, 52, 23], ⟨13, true, (108073/1000000)⟩⟩, ⟨.polynomial 19, [42, 14, 40, 39, 13], ⟨358, true, (138471/1000000)⟩⟩, ⟨.polynomial 20, [40, 38, 7, 39, 12], ⟨356, true, (7067/62500)⟩⟩, ⟨.polynomial 4, [43, 36, 42, 37, 14], ⟨148, true, (213783/1000000)⟩⟩, ⟨.polynomial 5, [56, 33, 54, 1, 11], ⟨357, true, (28449/250000)⟩⟩, ⟨.polynomial 6, [4, 35, 53, 43, 22], ⟨15, true, (21621/200000)⟩⟩]
def state4 : List Endpoint := [⟨15, true, (21621/200000)⟩, ⟨357, true, (28449/250000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨356, true, (7067/62500)⟩, ⟨358, true, (138471/1000000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨156, true, (309053/1000000)⟩, ⟨137, true, (309053/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 21, [14, 4, 53, 44, 55, 3, 28], ⟨168, true, (10067/100000)⟩⟩, ⟨.polynomial 22, [40, 8, 5, 39, 46, 38, 18], ⟨178, true, (41069/250000)⟩⟩, ⟨.polynomial 23, [49, 1, 42, 43, 46, 14, 20], ⟨568, true, (145891/1000000)⟩⟩, ⟨.polynomial 24, [28, 6, 46], ⟨156, false, (670423/1000000)⟩⟩, ⟨.polynomial 11, [47, 45, 3], ⟨138, true, (28667/100000)⟩⟩, ⟨.polynomial 12, [5], ⟨13, true, (21621/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [34, 7, 62, 15, 36, 32], ⟨237, false, (315801/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [35, 8, 63, 16, 1, 32], ⟨137, false, (655663/1000000)⟩⟩]
def state5 : List Endpoint := [⟨137, false, (655663/1000000)⟩, ⟨237, false, (315801/500000)⟩, ⟨13, true, (21621/200000)⟩, ⟨138, true, (28667/100000)⟩, ⟨156, false, (670423/1000000)⟩, ⟨568, true, (145891/1000000)⟩, ⟨178, true, (41069/250000)⟩, ⟨168, true, (10067/100000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [35, 49, 61, 65, 18, 15, 6], ⟨167, true, (35279/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [2, 51, 58, 60, 68, 3, 19], ⟨16, true, (11949/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [35, 16, 53, 13, 38, 10], ⟨56, false, (164119/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,9, true⟩, [36, 17, 54, 14, 35, 32], ⟨569, false, (126373/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [37, 49, 19, 13, 57, 51, 14], ⟨478, true, (108681/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 4, 55, 56, 57, 14], ⟨356, true, (57289/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 5, 56, 57, 59, 16, 1], ⟨468, true, (28089/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [11, 6, 50, 52, 54, 17, 0], ⟨478, true, (112439/1000000)⟩⟩]
def state6 : List Endpoint := [⟨478, true, (112439/1000000)⟩, ⟨468, true, (28089/250000)⟩, ⟨356, true, (57289/500000)⟩, ⟨478, true, (108681/1000000)⟩, ⟨569, false, (126373/200000)⟩, ⟨56, false, (164119/250000)⟩, ⟨16, true, (11949/125000)⟩, ⟨167, true, (35279/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [38, 14, 49, 53, 24, 6, 69], ⟨67, true, (67821/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [5, 48, 49, 52, 17, 7, 71], ⟨17, true, (23901/250000)⟩⟩, ⟨.polynomial 15, [75, 1, 60], ⟨37, true, (160821/500000)⟩⟩, ⟨.polynomial 16, [75, 2, 54], ⟨56, true, (160821/500000)⟩⟩, ⟨.polynomial 25, [45, 6, 63], ⟨156, false, (668917/1000000)⟩⟩, ⟨.polynomial 17, [64, 63, 12], ⟨137, true, (81779/250000)⟩⟩, ⟨.polynomial 18, [59, 57, 13], ⟨156, true, (81779/250000)⟩⟩, ⟨.polynomial 2, [83, 23, 82, 81, 52], ⟨13, true, (108109/1000000)⟩⟩]
def state7 : List Endpoint := [⟨13, true, (108109/1000000)⟩, ⟨156, true, (81779/250000)⟩, ⟨137, true, (81779/250000)⟩, ⟨156, false, (668917/1000000)⟩, ⟨56, true, (160821/500000)⟩, ⟨37, true, (160821/500000)⟩, ⟨17, true, (23901/250000)⟩, ⟨67, true, (67821/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨13, true, (108109/1000000)⟩, ⟨156, true, (81779/250000)⟩, ⟨137, true, (81779/250000)⟩, ⟨156, false, (668917/1000000)⟩, ⟨56, true, (160821/500000)⟩, ⟨37, true, (160821/500000)⟩, ⟨17, true, (23901/250000)⟩, ⟨478, true, (112439/1000000)⟩, ⟨468, true, (28089/250000)⟩, ⟨356, true, (57289/500000)⟩, ⟨56, false, (164119/250000)⟩, ⟨138, true, (28667/100000)⟩, ⟨568, true, (145891/1000000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 13, 19, 21, 26, 41, 42, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 19, [40, 11, 39, 38, 15], ⟨358, true, (138623/1000000)⟩⟩, ⟨.polynomial 5, [51, 30, 49, 10, 11], ⟨357, true, (114547/1000000)⟩⟩, ⟨.polynomial 6, [2, 32, 49, 40, 20], ⟨15, true, (10811/100000)⟩⟩, ⟨.polynomial 22, [36, 5, 2, 35, 42, 34, 17], ⟨178, true, (42453/250000)⟩⟩, ⟨.polynomial 8, [42, 50, 1, 39, 4, 16, 27], ⟨168, true, (51551/500000)⟩⟩, ⟨.polynomial 23, [45, 0, 39, 40, 43, 13, 20], ⟨568, true, (161797/1000000)⟩⟩, ⟨.polynomial 11, [43, 41, 1], ⟨138, true, (144551/500000)⟩⟩, ⟨.polynomial 12, [4], ⟨13, true, (10811/100000)⟩⟩]
def state8 : List Endpoint := [⟨13, true, (10811/100000)⟩, ⟨138, true, (144551/500000)⟩, ⟨568, true, (161797/1000000)⟩, ⟨168, true, (51551/500000)⟩, ⟨178, true, (42453/250000)⟩, ⟨15, true, (10811/100000)⟩, ⟨357, true, (114547/1000000)⟩, ⟨358, true, (138623/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [31, 6, 56, 13, 32, 29], ⟨237, false, (19729/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [32, 7, 57, 14, 1, 29], ⟨137, false, (654819/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [32, 45, 56, 59, 16, 12, 6], ⟨167, true, (29/200)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [2, 47, 53, 55, 62, 3, 17], ⟨16, true, (95609/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [32, 13, 49, 21, 35, 9], ⟨56, false, (10231/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,9, true⟩, [33, 14, 50, 22, 32, 29], ⟨569, false, (157829/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [4, 3, 50, 51, 52, 12], ⟨356, true, (114833/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [5, 4, 51, 52, 54, 28, 22], ⟨468, true, (56457/500000)⟩⟩]
def state9 : List Endpoint := [⟨468, true, (56457/500000)⟩, ⟨356, true, (114833/1000000)⟩, ⟨569, false, (157829/250000)⟩, ⟨56, false, (10231/15625)⟩, ⟨16, true, (95609/1000000)⟩, ⟨167, true, (29/200)⟩, ⟨137, false, (654819/1000000)⟩, ⟨237, false, (19729/31250)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [19, 5, 45, 47, 49, 29, 0], ⟨478, true, (112561/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [34, 13, 44, 48, 21, 5, 63], ⟨67, true, (139547/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [4, 43, 44, 47, 15, 6, 65], ⟨17, true, (9561/100000)⟩⟩, ⟨.polynomial 15, [68, 1, 55], ⟨37, true, (325547/1000000)⟩⟩, ⟨.polynomial 16, [68, 2, 49], ⟨56, true, (325547/1000000)⟩⟩, ⟨.polynomial 17, [58, 57, 10], ⟨137, true, (331/1000)⟩⟩, ⟨.polynomial 18, [53, 51, 11], ⟨156, true, (331/1000)⟩⟩, ⟨.polynomial 19, [63, 16, 62, 61, 38], ⟨358, true, (139039/1000000)⟩⟩]
def state10 : List Endpoint := [⟨358, true, (139039/1000000)⟩, ⟨156, true, (331/1000)⟩, ⟨137, true, (331/1000)⟩, ⟨56, true, (325547/1000000)⟩, ⟨37, true, (325547/1000000)⟩, ⟨17, true, (9561/100000)⟩, ⟨67, true, (139547/1000000)⟩, ⟨478, true, (112561/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 5, [74, 53, 72, 9, 11], ⟨357, true, (114879/1000000)⟩⟩, ⟨.polynomial 22, [58, 3, 1, 57, 64, 56, 39], ⟨178, true, (171119/1000000)⟩⟩, ⟨.polynomial 8, [64, 72, 23, 61, 18, 20, 49], ⟨168, true, (13133/125000)⟩⟩, ⟨.polynomial 23, [67, 0, 61, 62, 65, 11, 42], ⟨568, true, (16267/100000)⟩⟩, ⟨.polynomial 11, [65, 63, 1], ⟨138, true, (36383/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [52, 4, 77, 9, 53, 50], ⟨237, false, (631207/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [53, 5, 78, 10, 22, 50], ⟨137, false, (327223/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [53, 66, 77, 80, 12, 9, 5], ⟨167, true, (145843/1000000)⟩⟩]
def state11 : List Endpoint := [⟨167, true, (145843/1000000)⟩, ⟨137, false, (327223/500000)⟩, ⟨237, false, (631207/1000000)⟩, ⟨138, true, (36383/125000)⟩, ⟨568, true, (16267/100000)⟩, ⟨168, true, (13133/125000)⟩, ⟨178, true, (171119/1000000)⟩, ⟨357, true, (114879/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨167, true, (145843/1000000)⟩, ⟨137, false, (327223/500000)⟩, ⟨237, false, (631207/1000000)⟩, ⟨138, true, (36383/125000)⟩, ⟨568, true, (16267/100000)⟩, ⟨178, true, (171119/1000000)⟩, ⟨357, true, (114879/1000000)⟩, ⟨156, true, (331/1000)⟩, ⟨56, true, (325547/1000000)⟩, ⟨17, true, (9561/100000)⟩, ⟨478, true, (112561/1000000)⟩, ⟨356, true, (114833/1000000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨135, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 6, 7, 9, 11, 13, 15, 17, 24, 29, 45, 46, 47, 49, 52, 54, 55, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [2, 30, 36, 38, 44, 12, 9], ⟨16, true, (9561/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [19, 8, 32, 12, 21, 14], ⟨56, false, (327249/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [3, 2, 32, 33, 34, 8], ⟨356, true, (22989/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [4, 3, 33, 34, 36, 17, 13], ⟨468, true, (112943/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [21, 9, 25, 29, 12, 3, 44], ⟨67, true, (140699/1000000)⟩⟩, ⟨.polynomial 15, [47, 0, 35], ⟨37, true, (326699/1000000)⟩⟩, ⟨.polynomial 16, [47, 1, 29], ⟨56, true, (326699/1000000)⟩⟩, ⟨.polynomial 17, [38, 37, 7], ⟨137, true, (331843/1000000)⟩⟩]
def state12 : List Endpoint := [⟨137, true, (331843/1000000)⟩, ⟨56, true, (326699/1000000)⟩, ⟨37, true, (326699/1000000)⟩, ⟨67, true, (140699/1000000)⟩, ⟨468, true, (112943/1000000)⟩, ⟨356, true, (22989/200000)⟩, ⟨56, false, (327249/500000)⟩, ⟨16, true, (9561/100000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 18, [33, 31, 8], ⟨156, true, (331843/1000000)⟩⟩, ⟨.polynomial 19, [43, 12, 42, 41, 25], ⟨358, true, (8711/62500)⟩⟩, ⟨.polynomial 5, [53, 33, 51, 7, 8], ⟨357, true, (22989/200000)⟩⟩, ⟨.polynomial 22, [38, 3, 1, 37, 44, 36, 26], ⟨178, true, (85739/500000)⟩⟩, ⟨.polynomial 8, [44, 52, 25, 41, 24, 16, 32], ⟨168, true, (105171/1000000)⟩⟩, ⟨.polynomial 23, [47, 0, 41, 42, 45, 9, 29], ⟨568, true, (40679/250000)⟩⟩, ⟨.polynomial 11, [45, 43, 1], ⟨138, true, (291171/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [35, 4, 56, 9, 27, 33], ⟨137, false, (163593/250000)⟩⟩]
def state13 : List Endpoint := [⟨137, false, (163593/250000)⟩, ⟨138, true, (291171/1000000)⟩, ⟨568, true, (40679/250000)⟩, ⟨168, true, (105171/1000000)⟩, ⟨178, true, (85739/500000)⟩, ⟨357, true, (22989/200000)⟩, ⟨358, true, (8711/62500)⟩, ⟨156, true, (331843/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [35, 45, 56, 58, 25, 8, 4], ⟨167, true, (146037/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [35, 8, 48, 14, 37, 30], ⟨56, false, (163593/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [2, 1, 48, 49, 50, 7], ⟨356, true, (14371/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [36, 7, 40, 44, 12, 18, 59], ⟨67, true, (70517/500000)⟩⟩, ⟨.polynomial 15, [62, 0, 50], ⟨37, true, (163517/500000)⟩⟩, ⟨.polynomial 16, [62, 1, 44], ⟨56, true, (163517/500000)⟩⟩, ⟨.polynomial 17, [53, 52, 5], ⟨137, true, (332037/1000000)⟩⟩, ⟨.polynomial 18, [48, 46, 6], ⟨156, true, (332037/1000000)⟩⟩]
def state14 : List Endpoint := [⟨156, true, (332037/1000000)⟩, ⟨137, true, (332037/1000000)⟩, ⟨56, true, (163517/500000)⟩, ⟨37, true, (163517/500000)⟩, ⟨67, true, (70517/500000)⟩, ⟨356, true, (14371/125000)⟩, ⟨56, false, (163593/250000)⟩, ⟨167, true, (146037/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 19, [58, 9, 57, 56, 40], ⟨358, true, (69697/500000)⟩⟩, ⟨.polynomial 5, [68, 48, 66, 6, 7], ⟨357, true, (114971/1000000)⟩⟩, ⟨.polynomial 22, [53, 3, 1, 52, 59, 51, 41], ⟨178, true, (85771/500000)⟩⟩, ⟨.polynomial 8, [59, 67, 40, 56, 39, 13, 47], ⟨168, true, (105177/1000000)⟩⟩, ⟨.polynomial 11, [59, 57, 0], ⟨138, true, (291177/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [49, 3, 70, 8, 41, 47], ⟨137, false, (654343/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [49, 59, 70, 72, 39, 7, 3], ⟨167, true, (146079/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [49, 7, 62, 12, 51, 44], ⟨56, false, (327173/500000)⟩⟩]
def state15 : List Endpoint := [⟨56, false, (327173/500000)⟩, ⟨167, true, (146079/1000000)⟩, ⟨137, false, (654343/1000000)⟩, ⟨138, true, (291177/1000000)⟩, ⟨168, true, (105177/1000000)⟩, ⟨178, true, (85771/500000)⟩, ⟨357, true, (114971/1000000)⟩, ⟨358, true, (69697/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨56, false, (327173/500000)⟩, ⟨167, true, (146079/1000000)⟩, ⟨137, false, (654343/1000000)⟩, ⟨138, true, (291177/1000000)⟩, ⟨178, true, (85771/500000)⟩, ⟨357, true, (114971/1000000)⟩, ⟨56, true, (163517/500000)⟩, ⟨16, true, (9561/100000)⟩, ⟨17, true, (9561/100000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨135, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 5, 6, 10, 31, 41, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [2, 1, 25, 26, 27, 5], ⟨356, true, (3593/31250)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [14, 5, 18, 22, 7, 8, 35], ⟨67, true, (141121/1000000)⟩⟩, ⟨.polynomial 15, [38, 0, 27], ⟨37, true, (327121/1000000)⟩⟩, ⟨.polynomial 16, [38, 1, 22], ⟨56, true, (327121/1000000)⟩⟩, ⟨.polynomial 17, [30, 29, 5], ⟨137, true, (332079/1000000)⟩⟩, ⟨.polynomial 18, [26, 24, 6], ⟨156, true, (332079/1000000)⟩⟩, ⟨.polynomial 19, [35, 9, 34, 33, 18], ⟨358, true, (27879/200000)⟩⟩, ⟨.polynomial 5, [44, 26, 42, 6, 7], ⟨357, true, (114977/1000000)⟩⟩]
def state16 : List Endpoint := [⟨357, true, (114977/1000000)⟩, ⟨358, true, (27879/200000)⟩, ⟨156, true, (332079/1000000)⟩, ⟨137, true, (332079/1000000)⟩, ⟨56, true, (327121/1000000)⟩, ⟨37, true, (327121/1000000)⟩, ⟨67, true, (141121/1000000)⟩, ⟨356, true, (3593/31250)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 22, [31, 3, 1, 30, 36, 29, 19], ⟨178, true, (34311/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [25, 1, 44, 6, 18, 23], ⟨137, false, (10224/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [25, 34, 44, 46, 18, 5, 1], ⟨167, true, (18261/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [25, 5, 37, 10, 27, 21], ⟨56, false, (654337/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [2, 1, 37, 38, 39, 4], ⟨356, true, (57489/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [26, 4, 30, 34, 9, 20, 47], ⟨67, true, (70571/500000)⟩⟩, ⟨.polynomial 15, [50, 0, 39], ⟨37, true, (163571/500000)⟩⟩, ⟨.polynomial 17, [41, 40, 4], ⟨137, true, (41511/125000)⟩⟩]
def state17 : List Endpoint := [⟨137, true, (41511/125000)⟩, ⟨37, true, (163571/500000)⟩, ⟨67, true, (70571/500000)⟩, ⟨356, true, (57489/500000)⟩, ⟨56, false, (654337/1000000)⟩, ⟨167, true, (18261/125000)⟩, ⟨137, false, (10224/15625)⟩, ⟨178, true, (34311/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 18, [37, 35, 5], ⟨156, true, (41511/125000)⟩⟩, ⟨.polynomial 5, [54, 36, 52, 4, 5], ⟨357, true, (57489/500000)⟩⟩, ⟨.polynomial 22, [41, 2, 11, 40, 46, 39, 29], ⟨178, true, (85779/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [35, 1, 54, 4, 28, 33], ⟨137, false, (130867/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [35, 44, 54, 56, 28, 4, 1], ⟨167, true, (14609/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [35, 4, 47, 8, 37, 31], ⟨56, false, (130867/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [2, 1, 47, 48, 49, 4], ⟨356, true, (114979/1000000)⟩⟩, ⟨.polynomial 5, [60, 42, 58, 0, 1], ⟨357, true, (114979/1000000)⟩⟩]
def state18 : List Endpoint := [⟨357, true, (114979/1000000)⟩, ⟨356, true, (114979/1000000)⟩, ⟨56, false, (130867/200000)⟩, ⟨167, true, (14609/100000)⟩, ⟨137, false, (130867/200000)⟩, ⟨178, true, (85779/500000)⟩, ⟨357, true, (57489/500000)⟩, ⟨156, true, (41511/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-347/500),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor2 : Polynomial := [((-347/500),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor3 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-279/1000),[])]
def factor5 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-9561/100000),[])]
def factor6 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-279/1000),[])]
def factor7 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-9561/100000),[])]
def factor8 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-114979/1000000),[])]
def factor9 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-114979/1000000),[])]
def factor10 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state18, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨35, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (9561/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((9561/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (9561/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((9561/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (114979/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((114979/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (114979/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((114979/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(31657/55000)), ((31/251),(558181/1000000)), ((446507/1000000),(220/251)), ((23343/55000),(220/251)), ((446507/1000000),(220/251)), ((23343/55000),(220/251)), ((14519/62500),(753011/1000000)), ((31/251),(257929/500000)), ((35657/250000),(75299/100000)), ((258709/500000),(220/251)), ((630603/1000000),1), ((31/251),(31657/55000)), ((31/251),(558181/1000000)), ((611627/1000000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(558181/1000000)), ((446507/1000000),(220/251)), ((23343/55000),(220/251)), ((446507/1000000),(220/251)), ((23343/55000),(220/251)), ((63487/500000),(220/251)), ((31/251),(326619/500000)), ((31/251),(220/251)), ((31/251),(220/251)), ((630603/1000000),1), ((31/251),(31657/55000)), ((31/251),(558181/1000000)), ((611627/1000000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(446507/1000000)⟩, ⟨1,10,true,(630603/1000000)⟩, ⟨2,4,true,(446507/1000000)⟩, ⟨3,13,true,(611627/1000000)⟩, ⟨4,7,false,(326619/500000)⟩, ⟨4,12,false,(558181/1000000)⟩, ⟨5,6,true,(63487/500000)⟩, ⟨6,1,false,(558181/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(558181/1000000)), ((446507/1000000),(220/251)), ((23343/55000),(220/251)), ((446507/1000000),(220/251)), ((23343/55000),(220/251)), ((43301/200000),(190379/250000)), ((31/251),(104391/200000)), ((35657/250000),(190379/250000)), ((258709/500000),(220/251)), ((630603/1000000),1), ((31/251),(31657/55000)), ((31/251),(558181/1000000)), ((611627/1000000),1)]
def cutGroup1 : List Cut := [⟨6,9,true,(370523/1000000)⟩, ⟨7,8,true,(63487/500000)⟩, ⟨8,6,false,(190379/250000)⟩, ⟨9,8,false,(190379/250000)⟩, ⟨10,6,true,(43301/200000)⟩, ⟨11,9,true,(258709/500000)⟩, ⟨12,7,false,(104391/200000)⟩, ⟨13,8,true,(35657/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨14,6,true,(14519/62500)⟩, ⟨15,6,false,(754189/1000000)⟩, ⟨16,8,false,(188289/250000)⟩, ⟨12,7,false,(516703/1000000)⟩, ⟨15,6,false,(753011/1000000)⟩, ⟨16,8,false,(75299/100000)⟩, ⟨12,7,false,(257929/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state18, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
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
  exact coordinate_bounds p hs hstate18


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,8,1) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (7,2,4) true, Bracket.fact (6,2,1) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,8) false, Bracket.fact (6,0,9) false, Bracket.fact (4,6,9) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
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
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-107381655899/3451250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((127014951606953/1380500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,8) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((9464811469421/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((1104437834181/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (4,6,9) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  let tb12 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (6,0,9) false) :: tb4
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩]) ht4 (by rfl)
  let tb17 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,2,4) true) :: (Bracket.fact (6,2,1) false) :: tb12
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht12 (by rfl)
  exact ht17

def seeds : List Endpoint := [⟨367, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (_hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

def clauses : List Clause := []
theorem clauses_hold (_p : UpperPlacement a h b c e f X) (_hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  exact List.forall_mem_nil _

def factor0 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ seeds, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(31657/55000)), ((31/251),(558181/1000000)), ((446507/1000000),(220/251)), ((23343/55000),(220/251)), ((446507/1000000),(220/251)), ((23343/55000),(220/251)), ((14519/62500),(752987/1000000)), ((31/251),(515841/1000000)), ((35657/250000),(75299/100000)), ((258709/500000),(220/251)), ((630603/1000000),1), ((31/251),(31657/55000)), ((31/251),(558181/1000000)), ((611627/1000000),1)]

def cutGroup0 : List Cut := [⟨0,6,false,(752987/1000000)⟩, ⟨1,7,false,(515841/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ seeds, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  exact coordinate_bounds p hbox hs hb


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHP hEHQ hAFP hAFQ hAPR
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmp
