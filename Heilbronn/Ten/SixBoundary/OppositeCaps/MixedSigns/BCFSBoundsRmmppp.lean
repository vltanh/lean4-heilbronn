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

/-! The scalar contradiction of the BC/FS route BoundsRmmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRmmppp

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

namespace Stage0

def facts : List SFact := [Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,5) true, Bracket.fact (4,6,1) false, Bracket.fact (7,2,4) true, Bracket.fact (7,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,4) false, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (7,2,4) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (2,6,4) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (4,6,1) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
  let tb20 := (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: tb16
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨459, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨247, false, (48400/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨237, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨47, false, (2480368117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (279/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,9) true (27134527/55220000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((27134527/55220000))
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
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (48400/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((48400/63001))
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
    cap_seed hs (2,3,7) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((41580/63001))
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
    cap_seed hs (0,4,7) true (2480368117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 7 true
              [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8])] ((2480368117/3465055000))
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
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(-1,[134, 156]), (1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 0 4 3 5 1 6
def clause : Clause := [[(-1,[135, 46]), (-1,[156, 34]), (-1,[136, 45]), (1,[356, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (1,[246, 13]), (-1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 6 9 3 4 5 1
def clause : Clause := [[(-1,[345, 169]), (-1,[145, 369]), (1,[135, 469]), (-1,[134, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(-1,[46]), (-1,[67]), (1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.supportPent (7,4,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C17

namespace C18
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (0,4,7) 6
def clause : Clause := [[(1,[47]), (-1,[46]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [[(1,[126, 47]), (-1,[167, 24]), (-1,[267, 14]), (-1,[127, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (1,[124, 36]), (-1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 9 0 5 1 6
def clause : Clause := [[(-1,[15, 679]), (1,[156, 79]), (-1,[16, 579]), (-1,[56, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 0 4 2 6 7 9
def clause : Clause := [[(-1,[267, 49]), (-1,[679, 24]), (-1,[279, 46]), (1,[269, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (-1,[134, 57]), (1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,4,8,3,2) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C17.terms (by
      have h := p.upper_area.1
      norm_num [C17.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [47, 34, 45, 35, 2], ⟨234, true, (11851/125000)⟩⟩, ⟨.polynomial 1, [61, 25, 52, 34, 13], ⟨139, true, (99119/1000000)⟩⟩, ⟨.polynomial 2, [46, 27, 44, 29, 3], ⟨127, true, (22731/200000)⟩⟩, ⟨.polynomial 3, [38, 29, 35, 32, 6], ⟨146, true, (164701/1000000)⟩⟩, ⟨.polynomial 4, [39, 29, 37, 31, 5], ⟨137, true, (137151/1000000)⟩⟩, ⟨.polynomial 5, [38, 62, 31, 66, 37, 63, 19], ⟨356, true, (4499/25000)⟩⟩, ⟨.polynomial 6, [71, 38, 63, 53, 69, 41, 22], ⟨246, true, (121759/1000000)⟩⟩, ⟨.polynomial 7, [65, 39, 62, 42, 64, 40, 23], ⟨456, true, (39731/250000)⟩⟩]
def state0 : List Endpoint := [⟨456, true, (39731/250000)⟩, ⟨246, true, (121759/1000000)⟩, ⟨356, true, (4499/25000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨146, true, (164701/1000000)⟩, ⟨127, true, (22731/200000)⟩, ⟨139, true, (99119/1000000)⟩, ⟨234, true, (11851/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [1, 3, 46, 43, 51, 40, 17], ⟨467, true, (62211/500000)⟩⟩, ⟨.polynomial 9, [45, 28, 38, 39, 44, 31, 12], ⟨469, true, (35561/200000)⟩⟩, ⟨.polynomial 10, [67, 65, 2], ⟨45, true, (86231/250000)⟩⟩, ⟨.polynomial 11, [68, 64, 7], ⟨14, true, (350701/1000000)⟩⟩, ⟨.polynomial 12, [69, 62, 3], ⟨47, true, (155211/500000)⟩⟩, ⟨.polynomial 13, [70, 62, 3], ⟨49, true, (72761/200000)⟩⟩, ⟨.polynomial 14, [7, 52, 5], ⟨247, true, (339181/1000000)⟩⟩, ⟨.polynomial 15, [56, 12, 40], ⟨125, true, (59931/200000)⟩⟩]
def state1 : List Endpoint := [⟨125, true, (59931/200000)⟩, ⟨247, true, (339181/1000000)⟩, ⟨49, true, (72761/200000)⟩, ⟨47, true, (155211/500000)⟩, ⟨14, true, (350701/1000000)⟩, ⟨45, true, (86231/250000)⟩, ⟨469, true, (35561/200000)⟩, ⟨467, true, (62211/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [1, 24], ⟨347, true, (60179/500000)⟩⟩, ⟨.polynomial 17, [46], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [34, 50, 71, 77, 7, 54, 47], ⟨456, true, (176617/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [35, 51, 72, 78, 6, 2, 46], ⟨467, true, (31873/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,1, true⟩, [35, 1, 75, 77, 32, 21], ⟨156, false, (279829/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,9, true⟩, [36, 2, 76, 78, 32, 21], ⟨569, false, (548311/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,4, false⟩, [36, 18, 75, 79, 83, 57], ⟨346, true, (13421/125000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,3, false⟩, [36, 3, 73, 80, 89, 22, 69], ⟨236, true, (587/5000)⟩⟩]
def state2 : List Endpoint := [⟨236, true, (587/5000)⟩, ⟨346, true, (13421/125000)⟩, ⟨569, false, (548311/1000000)⟩, ⟨156, false, (279829/500000)⟩, ⟨467, true, (31873/250000)⟩, ⟨456, true, (176617/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨347, true, (60179/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [36, 49, 76, 78, 85, 60, 59], ⟨347, true, (5747/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [34, 57, 65, 1, 10, 0, 52], ⟨467, true, (140499/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [34, 57, 64, 2, 65, 24, 44], ⟨169, true, (46931/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [32, 1, 65, 20, 91, 15, 79], ⟨16, true, (31049/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,9, true⟩, [33, 2, 66, 21, 90, 14, 76], ⟨69, true, (62891/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,3, true⟩, [33, 54, 26, 70, 39, 38], ⟨237, false, (659251/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,4, true⟩, [31, 55, 57, 58, 45, 44], ⟨47, false, (621147/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, true⟩, [32, 56, 58, 59, 38, 37], ⟨247, false, (352371/500000)⟩⟩]
def state3 : List Endpoint := [⟨247, false, (352371/500000)⟩, ⟨47, false, (621147/1000000)⟩, ⟨237, false, (659251/1000000)⟩, ⟨69, true, (62891/500000)⟩, ⟨16, true, (31049/250000)⟩, ⟨169, true, (46931/500000)⟩, ⟨467, true, (140499/1000000)⟩, ⟨347, true, (5747/31250)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨247, false, (352371/500000)⟩, ⟨47, false, (621147/1000000)⟩, ⟨237, false, (659251/1000000)⟩, ⟨69, true, (62891/500000)⟩, ⟨16, true, (31049/250000)⟩, ⟨169, true, (46931/500000)⟩, ⟨467, true, (140499/1000000)⟩, ⟨347, true, (5747/31250)⟩, ⟨236, true, (587/5000)⟩, ⟨346, true, (13421/125000)⟩, ⟨569, false, (548311/1000000)⟩, ⟨156, false, (279829/500000)⟩, ⟨456, true, (176617/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨125, true, (59931/200000)⟩, ⟨469, true, (35561/200000)⟩, ⟨356, true, (4499/25000)⟩, ⟨146, true, (164701/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 22, 26, 28, 33, 34, 35, 38, 41, 44, 46, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 77, 80, 82, 83, 86, 87, 88, 89, 91, 93, 94, 95, 96, 97, 98] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [18, 33, 35, 36, 9, 16, 38], ⟨367, true, (27343/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [11, 27, 30, 32, 55, 5, 52], ⟨17, true, (64919/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [12, 28, 31, 33, 16, 48, 47], ⟨127, true, (128051/1000000)⟩⟩, ⟨.polynomial 18, [59, 7, 41], ⟨13, true, (77549/250000)⟩⟩, ⟨.polynomial 19, [59, 57, 16], ⟨45, true, (362617/1000000)⟩⟩, ⟨.polynomial 20, [60, 9, 22], ⟨14, true, (381897/1000000)⟩⟩, ⟨.polynomial 21, [61, 56, 12], ⟨47, true, (326499/1000000)⟩⟩, ⟨.polynomial 22, [62, 10, 22], ⟨49, true, (396587/1000000)⟩⟩]
def state4 : List Endpoint := [⟨49, true, (396587/1000000)⟩, ⟨47, true, (326499/1000000)⟩, ⟨14, true, (381897/1000000)⟩, ⟨45, true, (362617/1000000)⟩, ⟨13, true, (77549/250000)⟩, ⟨127, true, (128051/1000000)⟩, ⟨17, true, (64919/500000)⟩, ⟨367, true, (27343/250000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 23, [60, 6, 41], ⟨15, true, (157919/500000)⟩⟩, ⟨.polynomial 24, [17, 55, 47], ⟨123, true, (1517/5000)⟩⟩, ⟨.polynomial 25, [18, 54, 9], ⟨237, true, (79943/250000)⟩⟩, ⟨.polynomial 26, [58, 8, 44], ⟨125, true, (314051/1000000)⟩⟩, ⟨.polynomial 1, [8, 44, 63, 51, 35], ⟨139, true, (20703/200000)⟩⟩, ⟨.polynomial 27, [41, 74, 57, 7, 10, 68, 14], ⟨126, true, (100407/1000000)⟩⟩, ⟨.polynomial 5, [53, 69, 48, 71, 52, 9, 38], ⟨356, true, (190287/1000000)⟩⟩, ⟨.polynomial 28, [53, 7, 20, 72, 2, 70, 39], ⟨369, true, (93081/1000000)⟩⟩]
def state5 : List Endpoint := [⟨369, true, (93081/1000000)⟩, ⟨356, true, (190287/1000000)⟩, ⟨126, true, (100407/1000000)⟩, ⟨139, true, (20703/200000)⟩, ⟨125, true, (314051/1000000)⟩, ⟨237, true, (79943/250000)⟩, ⟨123, true, (1517/5000)⟩, ⟨15, true, (157919/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 6, [77, 54, 71, 6, 75, 57, 41], ⟨246, true, (62599/500000)⟩⟩, ⟨.polynomial 9, [59, 22, 54, 1, 58, 47, 37], ⟨469, true, (177953/1000000)⟩⟩, ⟨.polynomial 13, [73, 21, 0], ⟨49, true, (79347/200000)⟩⟩, ⟨.polynomial 14, [2, 63, 25], ⟨247, true, (358697/1000000)⟩⟩, ⟨.polynomial 29, [9, 20], ⟨234, true, (99481/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [46, 59, 25, 77, 16, 63, 58], ⟨456, true, (17911/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [47, 60, 26, 78, 15, 29, 57], ⟨467, true, (4469/31250)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,3, false⟩, [24, 0, 73, 78, 85, 2, 12], ⟨236, true, (127923/1000000)⟩⟩]
def state6 : List Endpoint := [⟨236, true, (127923/1000000)⟩, ⟨467, true, (4469/31250)⟩, ⟨456, true, (17911/100000)⟩, ⟨234, true, (99481/1000000)⟩, ⟨247, true, (358697/1000000)⟩, ⟨49, true, (79347/200000)⟩, ⟨469, true, (177953/1000000)⟩, ⟨246, true, (62599/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [46, 62, 10, 0, 4, 31, 59], ⟨467, true, (144269/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [27, 24, 69, 1, 70, 12, 52], ⟨169, true, (94483/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [26, 1, 70, 9, 86, 20, 24], ⟨16, true, (34417/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,9, true⟩, [27, 2, 71, 10, 85, 8, 76], ⟨69, true, (133081/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [46, 61, 63, 64, 37, 13, 66], ⟨367, true, (347/3125)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [39, 55, 58, 60, 20, 2, 80], ⟨17, true, (34593/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [40, 56, 59, 61, 18, 16, 75], ⟨127, true, (131749/1000000)⟩⟩, ⟨.polynomial 18, [87, 4, 69], ⟨13, true, (80917/250000)⟩⟩]
def state7 : List Endpoint := [⟨13, true, (80917/250000)⟩, ⟨127, true, (131749/1000000)⟩, ⟨17, true, (34593/250000)⟩, ⟨367, true, (347/3125)⟩, ⟨69, true, (133081/1000000)⟩, ⟨16, true, (34417/250000)⟩, ⟨169, true, (94483/1000000)⟩, ⟨467, true, (144269/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨13, true, (80917/250000)⟩, ⟨127, true, (131749/1000000)⟩, ⟨17, true, (34593/250000)⟩, ⟨367, true, (347/3125)⟩, ⟨69, true, (133081/1000000)⟩, ⟨16, true, (34417/250000)⟩, ⟨169, true, (94483/1000000)⟩, ⟨467, true, (144269/1000000)⟩, ⟨236, true, (127923/1000000)⟩, ⟨456, true, (17911/100000)⟩, ⟨469, true, (177953/1000000)⟩, ⟨126, true, (100407/1000000)⟩, ⟨247, false, (352371/500000)⟩, ⟨47, false, (621147/1000000)⟩, ⟨237, false, (659251/1000000)⟩, ⟨347, true, (5747/31250)⟩, ⟨346, true, (13421/125000)⟩, ⟨569, false, (548311/1000000)⟩, ⟨156, false, (279829/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨146, true, (164701/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 14, 18, 32, 33, 34, 39, 41, 42, 43, 45, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 87, 89, 90, 91, 92, 93, 94] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 19, [56, 55, 9], ⟨45, true, (36511/100000)⟩⟩, ⟨.polynomial 20, [57, 6, 21], ⟨14, true, (395369/1000000)⟩⟩, ⟨.polynomial 21, [58, 54, 9], ⟨47, true, (330269/1000000)⟩⟩, ⟨.polynomial 22, [59, 7, 13], ⟨49, true, (202017/500000)⟩⟩, ⟨.polynomial 23, [58, 6, 40], ⟨15, true, (81093/250000)⟩⟩, ⟨.polynomial 24, [13, 16, 46], ⟨123, true, (32133/100000)⟩⟩, ⟨.polynomial 25, [14, 53, 9], ⟨237, true, (331963/1000000)⟩⟩, ⟨.polynomial 26, [56, 8, 43], ⟨125, true, (317749/1000000)⟩⟩]
def state8 : List Endpoint := [⟨125, true, (317749/1000000)⟩, ⟨237, true, (331963/1000000)⟩, ⟨123, true, (32133/100000)⟩, ⟨15, true, (81093/250000)⟩, ⟨49, true, (202017/500000)⟩, ⟨47, true, (330269/1000000)⟩, ⟨14, true, (395369/1000000)⟩, ⟨45, true, (36511/100000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 0, [2, 51, 58, 52, 30], ⟨234, true, (100513/1000000)⟩⟩, ⟨.polynomial 1, [9, 44, 62, 51, 35], ⟨139, true, (105413/1000000)⟩⟩, ⟨.polynomial 27, [41, 71, 57, 8, 11, 66, 23], ⟨126, true, (102977/1000000)⟩⟩, ⟨.polynomial 5, [53, 67, 48, 68, 52, 10, 38], ⟨356, true, (38119/200000)⟩⟩, ⟨.polynomial 28, [53, 8, 18, 69, 2, 68, 39], ⟨369, true, (94443/1000000)⟩⟩, ⟨.polynomial 30, [4, 18, 57, 72, 7, 69, 37], ⟨36, true, (47457/500000)⟩⟩, ⟨.polynomial 6, [75, 55, 70, 8, 73, 58, 42], ⟨246, true, (31931/250000)⟩⟩, ⟨.polynomial 9, [60, 21, 55, 2, 59, 48, 38], ⟨469, true, (89237/500000)⟩⟩]
def state9 : List Endpoint := [⟨469, true, (89237/500000)⟩, ⟨246, true, (31931/250000)⟩, ⟨36, true, (47457/500000)⟩, ⟨369, true, (94443/1000000)⟩, ⟨356, true, (38119/200000)⟩, ⟨126, true, (102977/1000000)⟩, ⟨139, true, (105413/1000000)⟩, ⟨234, true, (100513/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 13, [72, 20, 0], ⟨49, true, (80911/200000)⟩⟩, ⟨.polynomial 14, [2, 64, 24], ⟨247, true, (364993/1000000)⟩⟩, ⟨.polynomial 29, [11, 30], ⟨234, true, (51637/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [47, 60, 24, 5, 18, 64, 59], ⟨456, true, (22489/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [48, 61, 25, 6, 17, 35, 58], ⟨467, true, (29079/200000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,3, false⟩, [34, 0, 73, 77, 83, 2, 14], ⟨236, true, (32579/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [47, 63, 11, 0, 4, 37, 60], ⟨467, true, (14551/100000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [37, 26, 70, 1, 71, 13, 53], ⟨169, true, (94751/1000000)⟩⟩]
def state10 : List Endpoint := [⟨169, true, (94751/1000000)⟩, ⟨467, true, (14551/100000)⟩, ⟨236, true, (32579/250000)⟩, ⟨467, true, (29079/200000)⟩, ⟨456, true, (22489/125000)⟩, ⟨234, true, (51637/500000)⟩, ⟨247, true, (364993/1000000)⟩, ⟨49, true, (80911/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [36, 1, 71, 9, 84, 22, 26], ⟨16, true, (35281/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,9, true⟩, [37, 2, 72, 10, 83, 8, 76], ⟨69, true, (134113/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [47, 62, 64, 65, 42, 14, 67], ⟨367, true, (11109/100000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [44, 56, 59, 61, 22, 2, 80], ⟨17, true, (28081/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [45, 57, 60, 62, 20, 17, 76], ⟨127, true, (33203/250000)⟩⟩, ⟨.polynomial 18, [15, 4, 70], ⟨13, true, (164519/500000)⟩⟩, ⟨.polynomial 19, [86, 85, 10], ⟨45, true, (45739/125000)⟩⟩, ⟨.polynomial 20, [87, 6, 51], ⟨14, true, (15953/40000)⟩⟩]
def state11 : List Endpoint := [⟨14, true, (15953/40000)⟩, ⟨45, true, (45739/125000)⟩, ⟨13, true, (164519/500000)⟩, ⟨127, true, (33203/250000)⟩, ⟨17, true, (28081/200000)⟩, ⟨367, true, (11109/100000)⟩, ⟨69, true, (134113/1000000)⟩, ⟨16, true, (35281/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨14, true, (15953/40000)⟩, ⟨45, true, (45739/125000)⟩, ⟨13, true, (164519/500000)⟩, ⟨127, true, (33203/250000)⟩, ⟨17, true, (28081/200000)⟩, ⟨367, true, (11109/100000)⟩, ⟨69, true, (134113/1000000)⟩, ⟨16, true, (35281/250000)⟩, ⟨169, true, (94751/1000000)⟩, ⟨467, true, (14551/100000)⟩, ⟨236, true, (32579/250000)⟩, ⟨234, true, (51637/500000)⟩, ⟨469, true, (89237/500000)⟩, ⟨126, true, (102977/1000000)⟩, ⟨247, false, (352371/500000)⟩, ⟨47, false, (621147/1000000)⟩, ⟨237, false, (659251/1000000)⟩, ⟨347, true, (5747/31250)⟩, ⟨346, true, (13421/125000)⟩, ⟨569, false, (548311/1000000)⟩, ⟨156, false, (279829/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨146, true, (164701/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 16, 21, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 21, [54, 50, 9], ⟨47, true, (33151/100000)⟩⟩, ⟨.polynomial 22, [55, 7, 13], ⟨49, true, (405587/1000000)⟩⟩, ⟨.polynomial 23, [54, 6, 38], ⟨15, true, (65281/200000)⟩⟩, ⟨.polynomial 24, [13, 16, 44], ⟨123, true, (326293/1000000)⟩⟩, ⟨.polynomial 25, [14, 51, 9], ⟨237, true, (167203/500000)⟩⟩, ⟨.polynomial 26, [54, 8, 41], ⟨125, true, (79703/250000)⟩⟩, ⟨.polynomial 1, [8, 41, 57, 48, 32], ⟨139, true, (10617/100000)⟩⟩, ⟨.polynomial 27, [38, 66, 54, 7, 10, 61, 22], ⟨126, true, (51827/500000)⟩⟩]
def state12 : List Endpoint := [⟨126, true, (51827/500000)⟩, ⟨139, true, (10617/100000)⟩, ⟨125, true, (79703/250000)⟩, ⟨237, true, (167203/500000)⟩, ⟨123, true, (326293/1000000)⟩, ⟨15, true, (65281/200000)⟩, ⟨49, true, (405587/1000000)⟩, ⟨47, true, (33151/100000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 5, [50, 62, 45, 63, 49, 9, 35], ⟨356, true, (95347/500000)⟩⟩, ⟨.polynomial 28, [50, 7, 17, 64, 2, 63, 36], ⟨369, true, (94817/1000000)⟩⟩, ⟨.polynomial 30, [21, 17, 54, 67, 6, 64, 35], ⟨36, true, (96281/1000000)⟩⟩, ⟨.polynomial 6, [70, 52, 65, 7, 68, 55, 39], ⟨246, true, (128423/1000000)⟩⟩, ⟨.polynomial 9, [57, 20, 52, 2, 56, 45, 36], ⟨469, true, (17863/100000)⟩⟩, ⟨.polynomial 31, [10, 42, 20, 45, 66, 43, 33], ⟨79, true, (11643/125000)⟩⟩, ⟨.polynomial 13, [68, 20, 1], ⟨49, true, (405743/1000000)⟩⟩, ⟨.polynomial 29, [10, 29], ⟨234, true, (52017/500000)⟩⟩]
def state13 : List Endpoint := [⟨234, true, (52017/500000)⟩, ⟨49, true, (405743/1000000)⟩, ⟨79, true, (11643/125000)⟩, ⟨469, true, (17863/100000)⟩, ⟨246, true, (128423/1000000)⟩, ⟨36, true, (96281/1000000)⟩, ⟨369, true, (94817/1000000)⟩, ⟨356, true, (95347/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [44, 57, 23, 5, 17, 61, 56], ⟨456, true, (180347/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [45, 58, 24, 6, 16, 34, 55], ⟨467, true, (73023/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,3, false⟩, [33, 0, 68, 72, 78, 2, 13], ⟨236, true, (32699/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [35, 24, 66, 0, 67, 12, 49], ⟨169, true, (94857/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [34, 2, 67, 8, 78, 20, 24], ⟨16, true, (35499/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,9, true⟩, [35, 3, 68, 9, 77, 6, 7], ⟨69, true, (16787/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [45, 58, 60, 61, 40, 13, 63], ⟨367, true, (55553/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [42, 52, 55, 57, 20, 2, 74], ⟨17, true, (70449/500000)⟩⟩]
def state14 : List Endpoint := [⟨17, true, (70449/500000)⟩, ⟨367, true, (55553/500000)⟩, ⟨69, true, (16787/125000)⟩, ⟨16, true, (35499/250000)⟩, ⟨169, true, (94857/1000000)⟩, ⟨236, true, (32699/250000)⟩, ⟨467, true, (73023/500000)⟩, ⟨456, true, (180347/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [43, 53, 56, 58, 18, 16, 72], ⟨127, true, (133107/1000000)⟩⟩, ⟨.polynomial 18, [14, 4, 66], ⟨13, true, (331277/1000000)⟩⟩, ⟨.polynomial 19, [80, 79, 9], ⟨45, true, (366347/1000000)⟩⟩, ⟨.polynomial 20, [81, 6, 49], ⟨14, true, (399697/1000000)⟩⟩, ⟨.polynomial 21, [82, 78, 10], ⟨47, true, (166023/500000)⟩⟩, ⟨.polynomial 22, [83, 7, 16], ⟨49, true, (202963/500000)⟩⟩, ⟨.polynomial 23, [82, 6, 66], ⟨15, true, (163449/500000)⟩⟩, ⟨.polynomial 24, [12, 23, 72], ⟨123, true, (6549/20000)⟩⟩]
def state15 : List Endpoint := [⟨123, true, (6549/20000)⟩, ⟨15, true, (163449/500000)⟩, ⟨49, true, (202963/500000)⟩, ⟨47, true, (166023/500000)⟩, ⟨14, true, (399697/1000000)⟩, ⟨45, true, (366347/1000000)⟩, ⟨13, true, (331277/1000000)⟩, ⟨127, true, (133107/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 25, [13, 79, 9], ⟨237, true, (167451/500000)⟩⟩, ⟨.polynomial 26, [82, 8, 69], ⟨125, true, (319107/1000000)⟩⟩, ⟨.polynomial 1, [8, 69, 85, 76, 60], ⟨139, true, (53243/500000)⟩⟩, ⟨.polynomial 27, [66, 94, 82, 7, 10, 89, 50], ⟨126, true, (103829/1000000)⟩⟩, ⟨.polynomial 5, [78, 90, 73, 91, 77, 9, 63], ⟨356, true, (47687/250000)⟩⟩, ⟨.polynomial 28, [78, 7, 17, 92, 2, 91, 64], ⟨369, true, (94933/1000000)⟩⟩, ⟨.polynomial 30, [22, 17, 82, 95, 6, 92, 63], ⟨36, true, (9663/100000)⟩⟩, ⟨.polynomial 6, [98, 80, 93, 7, 96, 83, 67], ⟨246, true, (128587/1000000)⟩⟩]
def state16 : List Endpoint := [⟨246, true, (128587/1000000)⟩, ⟨36, true, (9663/100000)⟩, ⟨369, true, (94933/1000000)⟩, ⟨356, true, (47687/250000)⟩, ⟨126, true, (103829/1000000)⟩, ⟨139, true, (53243/500000)⟩, ⟨125, true, (319107/1000000)⟩, ⟨237, true, (167451/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨246, true, (128587/1000000)⟩, ⟨36, true, (9663/100000)⟩, ⟨369, true, (94933/1000000)⟩, ⟨356, true, (47687/250000)⟩, ⟨126, true, (103829/1000000)⟩, ⟨139, true, (53243/500000)⟩, ⟨125, true, (319107/1000000)⟩, ⟨237, true, (167451/500000)⟩, ⟨15, true, (163449/500000)⟩, ⟨47, true, (166023/500000)⟩, ⟨14, true, (399697/1000000)⟩, ⟨45, true, (366347/1000000)⟩, ⟨17, true, (70449/500000)⟩, ⟨367, true, (55553/500000)⟩, ⟨69, true, (16787/125000)⟩, ⟨16, true, (35499/250000)⟩, ⟨169, true, (94857/1000000)⟩, ⟨247, false, (352371/500000)⟩, ⟨47, false, (621147/1000000)⟩, ⟨237, false, (659251/1000000)⟩, ⟨347, true, (5747/31250)⟩, ⟨346, true, (13421/125000)⟩, ⟨569, false, (548311/1000000)⟩, ⟨156, false, (279829/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨146, true, (164701/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 16, 17, 18, 19, 20, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 9, [48, 16, 43, 2, 47, 36, 27], ⟨469, true, (89341/500000)⟩⟩, ⟨.polynomial 31, [9, 33, 16, 36, 57, 34, 24], ⟨79, true, (93371/1000000)⟩⟩, ⟨.polynomial 13, [59, 16, 1], ⟨49, true, (202989/500000)⟩⟩, ⟨.polynomial 29, [10, 20], ⟨234, true, (26047/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [35, 48, 19, 5, 15, 52, 47], ⟨456, true, (180491/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [36, 49, 20, 6, 14, 25, 46], ⟨467, true, (73121/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,3, false⟩, [24, 0, 59, 63, 69, 2, 13], ⟨236, true, (130893/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [26, 20, 57, 0, 58, 12, 40], ⟨169, true, (47451/500000)⟩⟩]
def state17 : List Endpoint := [⟨169, true, (47451/500000)⟩, ⟨236, true, (130893/1000000)⟩, ⟨467, true, (73121/500000)⟩, ⟨456, true, (180491/1000000)⟩, ⟨234, true, (26047/250000)⟩, ⟨49, true, (202989/500000)⟩, ⟨79, true, (93371/1000000)⟩, ⟨469, true, (89341/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [25, 2, 58, 8, 69, 18, 20], ⟨16, true, (35553/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,9, true⟩, [26, 3, 59, 9, 68, 6, 7], ⟨69, true, (134369/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [36, 49, 51, 52, 31, 13, 54], ⟨367, true, (22223/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [33, 43, 46, 48, 19, 2, 65], ⟨17, true, (70509/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [34, 44, 47, 49, 18, 16, 63], ⟨127, true, (133187/1000000)⟩⟩, ⟨.polynomial 18, [14, 4, 57], ⟨13, true, (165921/500000)⟩⟩, ⟨.polynomial 19, [71, 70, 9], ⟨45, true, (366491/1000000)⟩⟩, ⟨.polynomial 20, [72, 6, 40], ⟨14, true, (399913/1000000)⟩⟩]
def state18 : List Endpoint := [⟨14, true, (399913/1000000)⟩, ⟨45, true, (366491/1000000)⟩, ⟨13, true, (165921/500000)⟩, ⟨127, true, (133187/1000000)⟩, ⟨17, true, (70509/500000)⟩, ⟨367, true, (22223/200000)⟩, ⟨69, true, (134369/1000000)⟩, ⟨16, true, (35553/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 21, [73, 69, 10], ⟨47, true, (166121/500000)⟩⟩, ⟨.polynomial 22, [74, 7, 16], ⟨49, true, (406051/1000000)⟩⟩, ⟨.polynomial 23, [73, 6, 57], ⟨15, true, (163509/500000)⟩⟩, ⟨.polynomial 24, [12, 23, 63], ⟨123, true, (163861/500000)⟩⟩, ⟨.polynomial 25, [13, 70, 9], ⟨237, true, (10469/31250)⟩⟩, ⟨.polynomial 26, [73, 8, 60], ⟨125, true, (319187/1000000)⟩⟩, ⟨.polynomial 1, [8, 60, 76, 67, 51], ⟨139, true, (21313/200000)⟩⟩, ⟨.polynomial 27, [57, 85, 73, 7, 10, 80, 41], ⟨126, true, (103873/1000000)⟩⟩]
def state19 : List Endpoint := [⟨126, true, (103873/1000000)⟩, ⟨139, true, (21313/200000)⟩, ⟨125, true, (319187/1000000)⟩, ⟨237, true, (10469/31250)⟩, ⟨123, true, (163861/500000)⟩, ⟨15, true, (163509/500000)⟩, ⟨49, true, (406051/1000000)⟩, ⟨47, true, (166121/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 5, [69, 81, 64, 82, 68, 9, 54], ⟨356, true, (95383/500000)⟩⟩, ⟨.polynomial 28, [69, 7, 17, 83, 2, 82, 55], ⟨369, true, (47487/500000)⟩⟩, ⟨.polynomial 30, [22, 17, 73, 86, 6, 83, 54], ⟨36, true, (9671/100000)⟩⟩, ⟨.polynomial 6, [89, 71, 84, 7, 87, 74, 58], ⟨246, true, (1029/8000)⟩⟩, ⟨.polynomial 9, [76, 20, 71, 2, 75, 64, 55], ⟨469, true, (89351/500000)⟩⟩, ⟨.polynomial 31, [10, 61, 20, 64, 85, 62, 52], ⟨79, true, (93427/1000000)⟩⟩, ⟨.polynomial 13, [87, 20, 1], ⟨49, true, (406071/1000000)⟩⟩, ⟨.polynomial 29, [10, 48], ⟨234, true, (104221/1000000)⟩⟩]
def state20 : List Endpoint := [⟨234, true, (104221/1000000)⟩, ⟨49, true, (406071/1000000)⟩, ⟨79, true, (93427/1000000)⟩, ⟨469, true, (89351/500000)⟩, ⟨246, true, (1029/8000)⟩, ⟨36, true, (9671/100000)⟩, ⟨369, true, (47487/500000)⟩, ⟨356, true, (95383/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [63, 76, 23, 5, 17, 80, 75], ⟨456, true, (18053/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [64, 77, 24, 6, 16, 53, 74], ⟨467, true, (146299/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,3, false⟩, [52, 0, 87, 91, 97, 2, 13], ⟨236, true, (65457/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [54, 24, 85, 0, 86, 12, 68], ⟨169, true, (94913/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [53, 2, 86, 8, 97, 20, 24], ⟨16, true, (28453/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,9, true⟩, [54, 3, 87, 9, 96, 6, 7], ⟨69, true, (134391/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [64, 77, 79, 80, 59, 13, 82], ⟨367, true, (55559/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [61, 71, 74, 76, 20, 2, 93], ⟨17, true, (17631/125000)⟩⟩]
def state21 : List Endpoint := [⟨17, true, (17631/125000)⟩, ⟨367, true, (55559/500000)⟩, ⟨69, true, (134391/1000000)⟩, ⟨16, true, (28453/200000)⟩, ⟨169, true, (94913/1000000)⟩, ⟨236, true, (65457/500000)⟩, ⟨467, true, (146299/1000000)⟩, ⟨456, true, (18053/100000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨17, true, (17631/125000)⟩, ⟨367, true, (55559/500000)⟩, ⟨69, true, (134391/1000000)⟩, ⟨16, true, (28453/200000)⟩, ⟨169, true, (94913/1000000)⟩, ⟨236, true, (65457/500000)⟩, ⟨467, true, (146299/1000000)⟩, ⟨456, true, (18053/100000)⟩, ⟨234, true, (104221/1000000)⟩, ⟨469, true, (89351/500000)⟩, ⟨36, true, (9671/100000)⟩, ⟨126, true, (103873/1000000)⟩, ⟨125, true, (319187/1000000)⟩, ⟨247, false, (352371/500000)⟩, ⟨47, false, (621147/1000000)⟩, ⟨237, false, (659251/1000000)⟩, ⟨347, true, (5747/31250)⟩, ⟨346, true, (13421/125000)⟩, ⟨569, false, (548311/1000000)⟩, ⟨156, false, (279829/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨146, true, (164701/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 16, 18, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [18, 28, 31, 33, 12, 11, 47], ⟨127, true, (16651/125000)⟩⟩, ⟨.polynomial 18, [11, 4, 41], ⟨13, true, (13279/40000)⟩⟩, ⟨.polynomial 19, [55, 54, 9], ⟨45, true, (36653/100000)⟩⟩, ⟨.polynomial 20, [56, 6, 24], ⟨14, true, (199983/500000)⟩⟩, ⟨.polynomial 21, [57, 53, 10], ⟨47, true, (332299/1000000)⟩⟩, ⟨.polynomial 22, [58, 7, 14], ⟨49, true, (406093/1000000)⟩⟩, ⟨.polynomial 23, [57, 6, 41], ⟨15, true, (40881/125000)⟩⟩, ⟨.polynomial 24, [12, 18, 47], ⟨123, true, (327787/1000000)⟩⟩]
def state22 : List Endpoint := [⟨123, true, (327787/1000000)⟩, ⟨15, true, (40881/125000)⟩, ⟨49, true, (406093/1000000)⟩, ⟨47, true, (332299/1000000)⟩, ⟨14, true, (199983/500000)⟩, ⟨45, true, (36653/100000)⟩, ⟨13, true, (13279/40000)⟩, ⟨127, true, (16651/125000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 25, [13, 54, 9], ⟨237, true, (41879/125000)⟩⟩, ⟨.polynomial 26, [57, 8, 44], ⟨125, true, (39901/125000)⟩⟩, ⟨.polynomial 1, [8, 44, 60, 51, 35], ⟨139, true, (13323/125000)⟩⟩, ⟨.polynomial 27, [41, 69, 57, 7, 10, 64, 25], ⟨126, true, (25971/250000)⟩⟩, ⟨.polynomial 28, [52, 6, 16, 66, 1, 65, 38], ⟨369, true, (18997/200000)⟩⟩, ⟨.polynomial 30, [21, 16, 56, 69, 5, 66, 37], ⟨36, true, (12091/125000)⟩⟩, ⟨.polynomial 6, [72, 54, 67, 6, 70, 57, 41], ⟨246, true, (64317/500000)⟩⟩, ⟨.polynomial 9, [59, 19, 54, 2, 58, 47, 38], ⟨469, true, (178707/1000000)⟩⟩]
def state23 : List Endpoint := [⟨469, true, (178707/1000000)⟩, ⟨246, true, (64317/500000)⟩, ⟨36, true, (12091/125000)⟩, ⟨369, true, (18997/200000)⟩, ⟨126, true, (25971/250000)⟩, ⟨139, true, (13323/125000)⟩, ⟨125, true, (39901/125000)⟩, ⟨237, true, (41879/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 31, [9, 44, 19, 47, 68, 45, 35], ⟨79, true, (93441/1000000)⟩⟩, ⟨.polynomial 13, [70, 19, 1], ⟨49, true, (203049/500000)⟩⟩, ⟨.polynomial 29, [9, 31], ⟨234, true, (104229/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [46, 59, 22, 5, 16, 63, 58], ⟨456, true, (9027/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [47, 60, 23, 6, 15, 36, 57], ⟨467, true, (73157/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,3, false⟩, [35, 0, 70, 74, 80, 2, 12], ⟨236, true, (65459/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [37, 23, 68, 0, 69, 11, 51], ⟨169, true, (23729/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [36, 2, 69, 8, 80, 19, 23], ⟨16, true, (71139/500000)⟩⟩]
def state24 : List Endpoint := [⟨16, true, (71139/500000)⟩, ⟨169, true, (23729/250000)⟩, ⟨236, true, (65459/500000)⟩, ⟨467, true, (73157/500000)⟩, ⟨456, true, (9027/50000)⟩, ⟨234, true, (104229/1000000)⟩, ⟨49, true, (203049/500000)⟩, ⟨79, true, (93441/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,9, true⟩, [37, 3, 70, 9, 79, 6, 7], ⟨69, true, (134397/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [43, 53, 56, 58, 18, 1, 75], ⟨17, true, (28211/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [44, 54, 57, 59, 16, 14, 73], ⟨127, true, (133213/1000000)⟩⟩, ⟨.polynomial 18, [13, 3, 67], ⟨13, true, (166003/500000)⟩⟩, ⟨.polynomial 19, [81, 80, 8], ⟨45, true, (18327/50000)⟩⟩, ⟨.polynomial 20, [82, 5, 50], ⟨14, true, (399979/1000000)⟩⟩, ⟨.polynomial 21, [83, 79, 9], ⟨47, true, (166157/500000)⟩⟩, ⟨.polynomial 22, [84, 6, 15], ⟨49, true, (50763/125000)⟩⟩]
def state25 : List Endpoint := [⟨49, true, (50763/125000)⟩, ⟨47, true, (166157/500000)⟩, ⟨14, true, (399979/1000000)⟩, ⟨45, true, (18327/50000)⟩, ⟨13, true, (166003/500000)⟩, ⟨127, true, (133213/1000000)⟩, ⟨17, true, (28211/200000)⟩, ⟨69, true, (134397/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨49, true, (50763/125000)⟩, ⟨47, true, (166157/500000)⟩, ⟨14, true, (399979/1000000)⟩, ⟨45, true, (18327/50000)⟩, ⟨13, true, (166003/500000)⟩, ⟨127, true, (133213/1000000)⟩, ⟨17, true, (28211/200000)⟩, ⟨69, true, (134397/1000000)⟩, ⟨16, true, (71139/500000)⟩, ⟨169, true, (23729/250000)⟩, ⟨236, true, (65459/500000)⟩, ⟨234, true, (104229/1000000)⟩, ⟨126, true, (25971/250000)⟩, ⟨367, true, (55559/500000)⟩, ⟨247, false, (352371/500000)⟩, ⟨47, false, (621147/1000000)⟩, ⟨347, true, (5747/31250)⟩, ⟨346, true, (13421/125000)⟩, ⟨569, false, (548311/1000000)⟩, ⟨156, false, (279829/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨146, true, (164701/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 20, 33, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 23, [51, 6, 35], ⟨15, true, (65411/200000)⟩⟩, ⟨.polynomial 24, [11, 13, 41], ⟨123, true, (163901/500000)⟩⟩, ⟨.polynomial 25, [12, 48, 15], ⟨237, true, (83759/250000)⟩⟩, ⟨.polynomial 26, [51, 8, 38], ⟨125, true, (319213/1000000)⟩⟩, ⟨.polynomial 1, [8, 38, 54, 45, 29], ⟨139, true, (26647/250000)⟩⟩, ⟨.polynomial 27, [35, 63, 51, 7, 10, 58, 20], ⟨126, true, (103887/1000000)⟩⟩, ⟨.polynomial 32, [52, 6, 34, 64, 51, 59, 21], ⟨269, true, (98783/1000000)⟩⟩, ⟨.polynomial 5, [48, 60, 43, 61, 47, 10, 33], ⟨356, true, (47693/250000)⟩⟩]
def state26 : List Endpoint := [⟨356, true, (47693/250000)⟩, ⟨269, true, (98783/1000000)⟩, ⟨126, true, (103887/1000000)⟩, ⟨139, true, (26647/250000)⟩, ⟨125, true, (319213/1000000)⟩, ⟨237, true, (83759/250000)⟩, ⟨123, true, (163901/500000)⟩, ⟨15, true, (65411/200000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 28, [48, 8, 17, 62, 3, 61, 34], ⟨369, true, (23747/250000)⟩⟩, ⟨.polynomial 30, [20, 17, 52, 65, 7, 62, 33], ⟨36, true, (96733/1000000)⟩⟩, ⟨.polynomial 6, [68, 50, 63, 8, 66, 53, 37], ⟨246, true, (32159/250000)⟩⟩, ⟨.polynomial 9, [55, 20, 50, 2, 54, 43, 34], ⟨469, true, (44677/250000)⟩⟩, ⟨.polynomial 31, [11, 40, 20, 43, 64, 41, 31], ⟨79, true, (23361/250000)⟩⟩, ⟨.polynomial 13, [66, 20, 1], ⟨49, true, (81221/200000)⟩⟩, ⟨.polynomial 29, [11, 28], ⟨234, true, (10423/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [42, 55, 23, 5, 16, 31, 52], ⟨467, true, (73159/500000)⟩⟩]
def state27 : List Endpoint := [⟨467, true, (73159/500000)⟩, ⟨234, true, (10423/100000)⟩, ⟨49, true, (81221/200000)⟩, ⟨79, true, (23361/250000)⟩, ⟨469, true, (44677/250000)⟩, ⟨246, true, (32159/250000)⟩, ⟨36, true, (96733/1000000)⟩, ⟨369, true, (23747/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,4,7), 6, 2,3, false⟩, [31, 0, 65, 69, 75, 1, 13], ⟨236, true, (130919/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [31, 1, 63, 6, 74, 19, 23], ⟨16, true, (142281/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,9, true⟩, [32, 2, 64, 7, 73, 4, 5], ⟨69, true, (134399/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [41, 54, 56, 57, 36, 11, 59], ⟨367, true, (111119/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [38, 48, 51, 53, 19, 2, 70], ⟨17, true, (141057/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [39, 49, 52, 54, 17, 15, 68], ⟨127, true, (66607/500000)⟩⟩, ⟨.polynomial 20, [75, 4, 43], ⟨14, true, (199991/500000)⟩⟩, ⟨.polynomial 21, [76, 72, 7], ⟨47, true, (166159/500000)⟩⟩]
def state28 : List Endpoint := [⟨47, true, (166159/500000)⟩, ⟨14, true, (199991/500000)⟩, ⟨127, true, (66607/500000)⟩, ⟨17, true, (141057/1000000)⟩, ⟨367, true, (111119/1000000)⟩, ⟨69, true, (134399/1000000)⟩, ⟨16, true, (142281/1000000)⟩, ⟨236, true, (130919/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨47, true, (166159/500000)⟩, ⟨14, true, (199991/500000)⟩, ⟨127, true, (66607/500000)⟩, ⟨17, true, (141057/1000000)⟩, ⟨367, true, (111119/1000000)⟩, ⟨69, true, (134399/1000000)⟩, ⟨16, true, (142281/1000000)⟩, ⟨236, true, (130919/1000000)⟩, ⟨234, true, (10423/100000)⟩, ⟨469, true, (44677/250000)⟩, ⟨369, true, (23747/250000)⟩, ⟨269, true, (98783/1000000)⟩, ⟨126, true, (103887/1000000)⟩, ⟨247, false, (352371/500000)⟩, ⟨47, false, (621147/1000000)⟩, ⟨347, true, (5747/31250)⟩, ⟨569, false, (548311/1000000)⟩, ⟨156, false, (279829/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨146, true, (164701/1000000)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 15, 17, 18, 38, 39, 40, 42, 43, 44, 45, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 64, 66, 67, 70, 71, 72, 73, 75, 76, 77, 78, 80, 81, 82, 83] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 22, [42, 5, 9], ⟨49, true, (406107/1000000)⟩⟩, ⟨.polynomial 23, [41, 4, 31], ⟨15, true, (327057/1000000)⟩⟩, ⟨.polynomial 24, [9, 14, 35], ⟨123, true, (163903/500000)⟩⟩, ⟨.polynomial 25, [10, 39, 7], ⟨237, true, (167519/500000)⟩⟩, ⟨.polynomial 26, [42, 6, 34], ⟨125, true, (159607/500000)⟩⟩, ⟨.polynomial 30, [13, 11, 40, 49, 2, 47, 25], ⟨36, true, (48367/500000)⟩⟩, ⟨.polynomial 6, [52, 39, 48, 3, 50, 41, 28], ⟨246, true, (128637/1000000)⟩⟩, ⟨.polynomial 31, [5, 30, 13, 33, 48, 31, 24], ⟨79, true, (18689/200000)⟩⟩]
def state29 : List Endpoint := [⟨79, true, (18689/200000)⟩, ⟨246, true, (128637/1000000)⟩, ⟨36, true, (48367/500000)⟩, ⟨125, true, (159607/500000)⟩, ⟨237, true, (167519/500000)⟩, ⟨123, true, (163903/500000)⟩, ⟨15, true, (327057/1000000)⟩, ⟨49, true, (406107/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 33, [48, 0, 34], ⟨59, true, (55889/200000)⟩⟩, ⟨.polynomial 29, [5, 22], ⟨234, true, (104231/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [32, 43, 16, 4, 10, 25, 41], ⟨467, true, (146319/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,3, false⟩, [25, 0, 50, 53, 58, 1, 7], ⟨236, true, (3273/25000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [25, 1, 48, 5, 57, 13, 15], ⟨16, true, (71141/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [29, 36, 39, 41, 8, 25, 50], ⟨127, true, (26643/200000)⟩⟩, ⟨.polynomial 18, [8, 1, 47], ⟨13, true, (20751/62500)⟩⟩, ⟨.polynomial 20, [57, 2, 34], ⟨14, true, (399983/1000000)⟩⟩]
def state30 : List Endpoint := [⟨14, true, (399983/1000000)⟩, ⟨13, true, (20751/62500)⟩, ⟨127, true, (26643/200000)⟩, ⟨16, true, (71141/500000)⟩, ⟨236, true, (3273/25000)⟩, ⟨467, true, (146319/1000000)⟩, ⟨234, true, (104231/1000000)⟩, ⟨59, true, (55889/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨14, true, (399983/1000000)⟩, ⟨13, true, (20751/62500)⟩, ⟨127, true, (26643/200000)⟩, ⟨16, true, (71141/500000)⟩, ⟨236, true, (3273/25000)⟩, ⟨59, true, (55889/200000)⟩, ⟨49, true, (406107/1000000)⟩, ⟨17, true, (141057/1000000)⟩, ⟨367, true, (111119/1000000)⟩, ⟨369, true, (23747/250000)⟩, ⟨269, true, (98783/1000000)⟩, ⟨47, false, (621147/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨24, true, (556731883/3465055000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 7, 15, 19, 20, 26, 27, 30, 34, 37, 39, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 56, 58, 59, 62] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 25, [4, 25, 8], ⟨237, true, (335039/1000000)⟩⟩, ⟨.polynomial 34, [5, 11, 10], ⟨239, true, (324691/1000000)⟩⟩, ⟨.polynomial 27, [17, 31, 27, 2, 4, 29, 13], ⟨126, true, (6493/62500)⟩⟩, ⟨.polynomial 35, [31, 22, 27, 29, 4, 24, 16], ⟨357, true, (124453/1000000)⟩⟩, ⟨.polynomial 36, [8, 1, 26], ⟨123, true, (5122/15625)⟩⟩]
def state31 : List Endpoint := [⟨123, true, (5122/15625)⟩, ⟨357, true, (124453/1000000)⟩, ⟨126, true, (6493/62500)⟩, ⟨239, true, (324691/1000000)⟩, ⟨237, true, (335039/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-20751/62500),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-406107/1000000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-399983/1000000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-55889/200000),[])]
def factor4 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-324691/1000000),[])]
def factor5 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-5122/15625),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-3273/25000),[])]
def factor9 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-279/1000),[])]
def factor10 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-71141/500000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-98783/1000000),[])]
def factor13 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-335039/1000000),[])]
def factor14 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-141057/1000000),[])]
def factor15 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-124453/1000000),[])]
def factor16 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation21
def factor21 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation22
def factor22 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
def factor23 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state31, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (20751/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((20751/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (406107/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((406107/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (399983/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((399983/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (55889/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((55889/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (324691/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((324691/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (5122/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((5122/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (3273/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((3273/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (71141/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((71141/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨269, true, (98783/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((98783/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (335039/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((335039/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (141057/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((141057/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (124453/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((124453/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation22.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation22.rel.index facts true).getD [] = (CoordinateRelation22.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.rel.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((31/251),(85761/200000)), ((31/251),(98849/200000)), ((8359/15625),(87639/100000)), ((23343/55000),(875867/1000000)), ((529671/1000000),(87639/100000)), ((557489/1000000),(35059/40000)), ((127171/500000),(478451/1000000)), ((3663/12500),(259853/500000)), ((208851/1000000),(161721/250000)), ((564407/1000000),(220/251)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(482461/1000000)), ((716587/1000000),1)]

def box0 : Box := [((31/251),(14891/31250)), ((31/251),(31657/55000)), ((440931/1000000),(220/251)), ((23343/55000),(220/251)), ((442327/1000000),(220/251)), ((16359/31250),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((31/251),(557673/1000000)), ((566777/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(248847/500000)⟩, ⟨0,2,true,(440931/1000000)⟩, ⟨0,5,true,(251153/500000)⟩, ⟨1,13,true,(566777/1000000)⟩, ⟨2,0,false,(14891/31250)⟩, ⟨2,5,true,(16359/31250)⟩, ⟨3,4,true,(442327/1000000)⟩, ⟨3,12,false,(557673/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(14891/31250)), ((31/251),(100499/200000)), ((99501/200000),(220/251)), ((23343/55000),(220/251)), ((442327/1000000),(220/251)), ((16359/31250),(220/251)), ((31/251),(220/251)), ((173867/1000000),(629477/1000000)), ((31/251),(220/251)), ((31/251),(220/251)), ((134883/200000),1), ((31/251),(31657/55000)), ((31/251),(557673/1000000)), ((696737/1000000),1)]
def cutGroup1 : List Cut := [⟨4,1,false,(137951/250000)⟩, ⟨4,2,true,(112049/250000)⟩, ⟨5,1,false,(100499/200000)⟩, ⟨5,2,true,(99501/200000)⟩, ⟨6,10,true,(134883/200000)⟩, ⟨7,13,true,(696737/1000000)⟩, ⟨8,7,true,(173867/1000000)⟩, ⟨9,7,false,(629477/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(14891/31250)), ((31/251),(98849/200000)), ((101151/200000),(220/251)), ((23343/55000),(220/251)), ((442327/1000000),(220/251)), ((16359/31250),(220/251)), ((13893/62500),(596523/1000000)), ((173867/1000000),(290717/500000)), ((31/251),(220/251)), ((88989/200000),(220/251)), ((134883/200000),1), ((31/251),(31657/55000)), ((31/251),(538777/1000000)), ((696737/1000000),1)]
def cutGroup2 : List Cut := [⟨9,12,false,(538777/1000000)⟩, ⟨10,6,true,(47239/250000)⟩, ⟨11,6,false,(596523/1000000)⟩, ⟨11,7,false,(290717/500000)⟩, ⟨12,6,true,(13893/62500)⟩, ⟨13,1,false,(98849/200000)⟩, ⟨13,2,true,(101151/200000)⟩, ⟨13,9,true,(88989/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(14891/31250)), ((31/251),(98849/200000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((442327/1000000),(220/251)), ((16359/31250),(220/251)), ((24227/100000),(596523/1000000)), ((289407/1000000),(290717/500000)), ((187329/1000000),(161721/250000)), ((544953/1000000),(220/251)), ((134883/200000),1), ((31/251),(31657/55000)), ((31/251),(538777/1000000)), ((696737/1000000),1)]
def cutGroup3 : List Cut := [⟨14,8,true,(187329/1000000)⟩, ⟨15,8,false,(376021/500000)⟩, ⟨16,6,true,(24227/100000)⟩, ⟨17,8,false,(361033/500000)⟩, ⟨18,9,true,(544953/1000000)⟩, ⟨19,8,false,(161721/250000)⟩, ⟨20,7,true,(289407/1000000)⟩, ⟨21,2,true,(529671/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(470329/1000000)), ((31/251),(98849/200000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((273297/500000),(220/251)), ((24227/100000),(480983/1000000)), ((289407/1000000),(290717/500000)), ((187329/1000000),(161721/250000)), ((544953/1000000),(220/251)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(96773/200000)), ((702049/1000000),1)]
def cutGroup4 : List Cut := [⟨21,5,true,(529671/1000000)⟩, ⟨22,0,false,(470329/1000000)⟩, ⟨22,4,true,(529671/1000000)⟩, ⟨6,10,true,(702049/1000000)⟩, ⟨7,13,true,(702049/1000000)⟩, ⟨9,12,false,(96773/200000)⟩, ⟨11,5,true,(273297/500000)⟩, ⟨11,6,false,(480983/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(222519/500000)), ((31/251),(98849/200000)), ((529671/1000000),(220/251)), ((23343/55000),(875867/1000000)), ((529671/1000000),(220/251)), ((273297/500000),(220/251)), ((62671/250000),(480983/1000000)), ((291939/1000000),(13203/25000)), ((98879/500000),(161721/250000)), ((7007/12500),(220/251)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(96773/200000)), ((716587/1000000),1)]
def cutGroup5 : List Cut := [⟨11,7,false,(13203/25000)⟩, ⟨16,6,true,(62671/250000)⟩, ⟨23,8,true,(98879/500000)⟩, ⟨18,9,true,(7007/12500)⟩, ⟨20,0,false,(222519/500000)⟩, ⟨20,7,true,(291939/1000000)⟩, ⟨24,3,false,(875867/1000000)⟩, ⟨7,13,true,(716587/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31/251),(222519/500000)), ((31/251),(98849/200000)), ((8359/15625),(220/251)), ((23343/55000),(875867/1000000)), ((529671/1000000),(220/251)), ((557489/1000000),(220/251)), ((127171/500000),(478451/1000000)), ((291939/1000000),(259853/500000)), ((208851/1000000),(161721/250000)), ((564407/1000000),(220/251)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(482461/1000000)), ((716587/1000000),1)]
def cutGroup6 : List Cut := [⟨9,12,false,(482461/1000000)⟩, ⟨11,2,true,(8359/15625)⟩, ⟨11,5,true,(557489/1000000)⟩, ⟨11,6,false,(478451/1000000)⟩, ⟨11,7,false,(259853/500000)⟩, ⟨16,6,true,(127171/500000)⟩, ⟨23,8,true,(208851/1000000)⟩, ⟨18,9,true,(564407/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨20,0,false,(85761/200000)⟩, ⟨20,7,true,(3663/12500)⟩, ⟨25,2,false,(87639/100000)⟩, ⟨26,4,false,(87639/100000)⟩, ⟨27,5,false,(35059/40000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state31, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hEHQ hAFP hAFQ hACP hAEP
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
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  exact coordinate_bounds p hs hstate31


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-162100168607/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((632294820857/15687500000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-1384202849/5500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((13563242946267/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-2277186386143/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-5762926313/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((2399561251071/69025000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-69817014655023/2761000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((284733526329/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,1,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-65558801539/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-12551119211/275000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((10221571/125500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb20 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: tb12
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht12 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨569, false, (166996226593/313750000000)⟩, ⟨145, false, (615046227781/1100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (87639/100000)⟩, ⟨247, false, (2536488847532107/3465055000000000)⟩, ⟨124, false, (219976377/251000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (662523560951/1004000000000)⟩, ⟨15, false, (662534100951/1004000000000)⟩, ⟨47, false, (9527413522857/13805000000000)⟩, ⟨14, false, (7559809/10040000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (662534100951/1004000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (108766503227/1000000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (4242610401/8000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (41111569133/250000000000)⟩, ⟨346, true, (44071739439/275000000000)⟩, ⟨134, true, (484953772219/1100000000000)⟩, ⟨345, true, (12361/100000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (87834565785869/251000000000000)⟩, ⟨247, true, (279/1000)⟩, ⟨124, true, (1081782709629/2200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (21308047579/40000000000)⟩, ⟨34, true, (61364688387/215703125000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,9) false (166996226593/313750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((166996226593/313750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (615046227781/1100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((615046227781/1100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (87639/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((87639/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (2536488847532107/3465055000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((2536488847532107/3465055000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (219976377/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((219976377/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (662523560951/1004000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((662523560951/1004000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (662534100951/1004000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((662534100951/1004000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,7) true (9527413522857/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 true
              [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8])] ((9527413522857/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (7559809/10040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((7559809/10040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,1) true (662534100951/1004000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((662534100951/1004000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (108766503227/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-108766503227/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (4242610401/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-4242610401/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (41111569133/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-41111569133/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,6) true (44071739439/275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-44071739439/275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (484953772219/1100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-484953772219/1100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (12361/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-12361/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (87834565785869/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-87834565785869/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (1081782709629/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-1081782709629/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (21308047579/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-21308047579/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (61364688387/215703125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-61364688387/215703125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(-1,[134, 156]), (1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 4 2 3 6 7
def clause : Clause := [[(1,[236, 47]), (-1,[367, 24]), (-1,[267, 34]), (-1,[237, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 4 3 5 1 6
def clause : Clause := [[(-1,[135, 46]), (-1,[156, 34]), (-1,[136, 45]), (1,[356, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (1,[246, 13]), (-1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(-1,[46]), (-1,[67]), (1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C16

namespace C17
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [[(1,[126, 47]), (-1,[167, 24]), (-1,[267, 14]), (-1,[127, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.fan (0,4,7) 6
def clause : Clause := [[(1,[47]), (-1,[46]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 7 0 3 4 6
def clause : Clause := [[(-1,[34, 267]), (-1,[346, 27]), (-1,[46, 237]), (1,[36, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    signed_clause hs C16.terms (by
      have h := p.upper_area.1
      norm_num [C16.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [49, 47, 23], ⟨45, true, (147383/500000)⟩⟩, ⟨.polynomial 1, [52, 48, 51, 50, 12], ⟨36, true, (55071/500000)⟩⟩, ⟨.polynomial 2, [43, 30, 41, 33, 4], ⟨234, true, (3881/40000)⟩⟩, ⟨.polynomial 3, [41, 22, 39, 24, 4], ⟨127, true, (17499/125000)⟩⟩, ⟨.polynomial 4, [35, 24, 30, 28, 7], ⟨146, true, (169957/1000000)⟩⟩, ⟨.polynomial 5, [36, 24, 32, 26, 6], ⟨137, true, (161537/1000000)⟩⟩, ⟨.polynomial 6, [31, 61, 39, 57, 46, 55, 15], ⟨236, true, (97583/1000000)⟩⟩, ⟨.polynomial 7, [34, 56, 27, 58, 33, 6, 17], ⟨356, true, (207319/1000000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (207319/1000000)⟩, ⟨236, true, (97583/1000000)⟩, ⟨137, true, (161537/1000000)⟩, ⟨146, true, (169957/1000000)⟩, ⟨127, true, (17499/125000)⟩, ⟨234, true, (3881/40000)⟩, ⟨36, true, (55071/500000)⟩, ⟨45, true, (147383/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [63, 34, 57, 49, 60, 39, 20], ⟨246, true, (24819/200000)⟩⟩, ⟨.polynomial 9, [8, 35, 56, 40, 58, 36, 21], ⟨456, true, (178413/1000000)⟩⟩, ⟨.polynomial 10, [1, 4, 43, 41, 47, 36, 17], ⟨467, true, (131831/1000000)⟩⟩, ⟨.polynomial 11, [60, 58, 1], ⟨45, true, (364413/1000000)⟩⟩, ⟨.polynomial 12, [61, 57, 7], ⟨14, true, (355957/1000000)⟩⟩, ⟨.polynomial 13, [62, 55, 2], ⟨47, true, (317831/1000000)⟩⟩, ⟨.polynomial 14, [7, 47, 39], ⟨237, true, (283583/1000000)⟩⟩, ⟨.polynomial 15, [6, 48, 4], ⟨247, true, (174463/500000)⟩⟩]
def state1 : List Endpoint := [⟨247, true, (174463/500000)⟩, ⟨237, true, (283583/1000000)⟩, ⟨47, true, (317831/1000000)⟩, ⟨14, true, (355957/1000000)⟩, ⟨45, true, (364413/1000000)⟩, ⟨467, true, (131831/1000000)⟩, ⟨456, true, (178413/1000000)⟩, ⟨246, true, (24819/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [40], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [29, 43, 62, 15, 5, 49, 41], ⟨456, true, (91741/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [30, 44, 63, 16, 4, 47, 39], ⟨467, true, (67377/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,3, false⟩, [28, 0, 61, 68, 75, 16, 4], ⟨236, true, (14903/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [28, 39, 64, 66, 71, 52, 51], ⟨347, true, (95497/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [28, 47, 56, 1, 5, 0, 42], ⟨467, true, (142879/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [26, 0, 55, 13, 75, 9, 66], ⟨16, true, (126407/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [24, 42, 44, 45, 78, 77, 76], ⟨27, true, (117673/1000000)⟩⟩]
def state2 : List Endpoint := [⟨27, true, (117673/1000000)⟩, ⟨16, true, (126407/1000000)⟩, ⟨467, true, (142879/1000000)⟩, ⟨347, true, (95497/500000)⟩, ⟨236, true, (14903/125000)⟩, ⟨467, true, (67377/500000)⟩, ⟨456, true, (91741/500000)⟩, ⟨134, false, (721/1000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,4, true⟩, [25, 43, 45, 46, 35, 34], ⟨47, false, (123451/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, true⟩, [26, 44, 46, 47, 31, 30], ⟨247, false, (349813/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [27, 45, 47, 48, 56, 18, 52], ⟨367, true, (123201/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [27, 40, 42, 44, 75, 4, 70], ⟨17, true, (16417/125000)⟩⟩, ⟨.polynomial 0, [77, 75, 10], ⟨45, true, (184741/500000)⟩⟩, ⟨.polynomial 17, [78, 6, 24], ⟨14, true, (97341/250000)⟩⟩, ⟨.polynomial 18, [76, 2, 49], ⟨15, true, (39667/125000)⟩⟩, ⟨.polynomial 19, [11, 66, 57], ⟨123, true, (38153/125000)⟩⟩]
def state3 : List Endpoint := [⟨123, true, (38153/125000)⟩, ⟨15, true, (39667/125000)⟩, ⟨14, true, (97341/250000)⟩, ⟨45, true, (184741/500000)⟩, ⟨17, true, (16417/125000)⟩, ⟨367, true, (123201/1000000)⟩, ⟨247, false, (349813/500000)⟩, ⟨47, false, (123451/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨123, true, (38153/125000)⟩, ⟨15, true, (39667/125000)⟩, ⟨14, true, (97341/250000)⟩, ⟨45, true, (184741/500000)⟩, ⟨17, true, (16417/125000)⟩, ⟨367, true, (123201/1000000)⟩, ⟨247, false, (349813/500000)⟩, ⟨47, false, (123451/200000)⟩, ⟨27, true, (117673/1000000)⟩, ⟨16, true, (126407/1000000)⟩, ⟨467, true, (142879/1000000)⟩, ⟨347, true, (95497/500000)⟩, ⟨236, true, (14903/125000)⟩, ⟨134, false, (721/1000)⟩, ⟨246, true, (24819/200000)⟩, ⟨137, true, (161537/1000000)⟩, ⟨146, true, (169957/1000000)⟩, ⟨127, true, (17499/125000)⟩, ⟨36, true, (55071/500000)⟩, ⟨569, false, (166996226593/313750000000)⟩, ⟨145, false, (615046227781/1100000000000)⟩, ⟨123, false, (662523560951/1004000000000)⟩, ⟨14, false, (7559809/10040000)⟩, ⟨13, false, (662534100951/1004000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (4242610401/8000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (44071739439/275000000000)⟩, ⟨134, true, (484953772219/1100000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨125, true, (87834565785869/251000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (61364688387/215703125000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 23, 26, 27, 28, 30, 32, 33, 39, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 58, 59, 60, 62, 63, 65, 66, 68, 71, 74, 75, 78, 79, 81, 83, 84, 85, 87, 88] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 20, [12, 39, 5], ⟨237, true, (13417/40000)⟩⟩, ⟨.polynomial 21, [15, 40, 11], ⟨247, true, (179987/500000)⟩⟩, ⟨.polynomial 6, [7, 53, 41, 50, 1, 49, 9], ⟨236, true, (125469/1000000)⟩⟩, ⟨.polynomial 22, [28, 54, 42, 5, 20, 50, 10], ⟨126, true, (25991/250000)⟩⟩, ⟨.polynomial 7, [39, 51, 35, 52, 38, 7, 26], ⟨356, true, (54137/250000)⟩⟩, ⟨.polynomial 8, [56, 39, 52, 5, 54, 43, 28], ⟨246, true, (127791/1000000)⟩⟩, ⟨.polynomial 9, [9, 40, 52, 44, 53, 41, 29], ⟨456, true, (188943/1000000)⟩⟩, ⟨.polynomial 10, [1, 22, 46, 45, 5, 41, 28], ⟨467, true, (36037/250000)⟩⟩]
def state4 : List Endpoint := [⟨467, true, (36037/250000)⟩, ⟨456, true, (188943/1000000)⟩, ⟨246, true, (127791/1000000)⟩, ⟨356, true, (54137/250000)⟩, ⟨126, true, (25991/250000)⟩, ⟨236, true, (125469/1000000)⟩, ⟨247, true, (179987/500000)⟩, ⟨237, true, (13417/40000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 11, [55, 54, 1], ⟨45, true, (374943/1000000)⟩⟩, ⟨.polynomial 13, [56, 52, 1], ⟨47, true, (82537/250000)⟩⟩, ⟨.polynomial 14, [7, 49, 15], ⟨237, true, (34167/100000)⟩⟩, ⟨.polynomial 15, [5, 50, 3], ⟨247, true, (364939/1000000)⟩⟩, ⟨.polynomial 23, [1, 18], ⟨234, true, (108003/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [36, 47, 22, 31, 3, 24, 45], ⟨467, true, (145193/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,3, false⟩, [21, 0, 57, 61, 66, 1, 3], ⟨236, true, (66363/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [36, 49, 11, 0, 3, 26, 47], ⟨467, true, (36691/250000)⟩⟩]
def state5 : List Endpoint := [⟨467, true, (36691/250000)⟩, ⟨236, true, (66363/500000)⟩, ⟨467, true, (145193/1000000)⟩, ⟨234, true, (108003/1000000)⟩, ⟨247, true, (364939/1000000)⟩, ⟨237, true, (34167/100000)⟩, ⟨47, true, (82537/250000)⟩, ⟨45, true, (374943/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [22, 0, 55, 10, 66, 18, 20], ⟨16, true, (139397/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [37, 47, 49, 50, 54, 12, 51], ⟨367, true, (124737/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [37, 42, 44, 46, 19, 1, 62], ⟨17, true, (8769/62500)⟩⟩, ⟨.polynomial 17, [66, 2, 35], ⟨14, true, (201177/500000)⟩⟩, ⟨.polynomial 24, [67, 63, 4], ⟨47, true, (83191/250000)⟩⟩, ⟨.polynomial 18, [66, 2, 51], ⟨15, true, (10197/31250)⟩⟩, ⟨.polynomial 19, [7, 18, 56], ⟨123, true, (32969/100000)⟩⟩, ⟨.polynomial 20, [8, 62, 5], ⟨237, true, (350463/1000000)⟩⟩]
def state6 : List Endpoint := [⟨237, true, (350463/1000000)⟩, ⟨123, true, (32969/100000)⟩, ⟨15, true, (10197/31250)⟩, ⟨47, true, (83191/250000)⟩, ⟨14, true, (201177/500000)⟩, ⟨17, true, (8769/62500)⟩, ⟨367, true, (124737/1000000)⟩, ⟨16, true, (139397/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 22, [49, 75, 63, 4, 41, 71, 31], ⟨126, true, (105921/1000000)⟩⟩, ⟨.polynomial 7, [60, 72, 56, 73, 59, 16, 47], ⟨356, true, (108611/500000)⟩⟩, ⟨.polynomial 25, [74, 65, 63, 34, 73, 2, 32], ⟨36, true, (111357/1000000)⟩⟩, ⟨.polynomial 8, [78, 61, 74, 4, 76, 65, 50], ⟨246, true, (131239/1000000)⟩⟩, ⟨.polynomial 9, [19, 62, 74, 66, 75, 63, 51], ⟨456, true, (189713/1000000)⟩⟩, ⟨.polynomial 11, [76, 75, 0], ⟨45, true, (375713/1000000)⟩⟩, ⟨.polynomial 15, [2, 69, 14], ⟨247, true, (371003/1000000)⟩⟩, ⟨.polynomial 23, [7, 37], ⟨234, true, (55391/500000)⟩⟩]
def state7 : List Endpoint := [⟨234, true, (55391/500000)⟩, ⟨247, true, (371003/1000000)⟩, ⟨45, true, (375713/1000000)⟩, ⟨456, true, (189713/1000000)⟩, ⟨246, true, (131239/1000000)⟩, ⟨36, true, (111357/1000000)⟩, ⟨356, true, (108611/500000)⟩, ⟨126, true, (105921/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨234, true, (55391/500000)⟩, ⟨247, true, (371003/1000000)⟩, ⟨45, true, (375713/1000000)⟩, ⟨246, true, (131239/1000000)⟩, ⟨36, true, (111357/1000000)⟩, ⟨356, true, (108611/500000)⟩, ⟨126, true, (105921/1000000)⟩, ⟨237, true, (350463/1000000)⟩, ⟨15, true, (10197/31250)⟩, ⟨47, true, (83191/250000)⟩, ⟨14, true, (201177/500000)⟩, ⟨17, true, (8769/62500)⟩, ⟨16, true, (139397/1000000)⟩, ⟨247, false, (349813/500000)⟩, ⟨47, false, (123451/200000)⟩, ⟨27, true, (117673/1000000)⟩, ⟨347, true, (95497/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨146, true, (169957/1000000)⟩, ⟨569, false, (166996226593/313750000000)⟩, ⟨145, false, (615046227781/1100000000000)⟩, ⟨123, false, (662523560951/1004000000000)⟩, ⟨14, false, (7559809/10040000)⟩, ⟨13, false, (662534100951/1004000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (4242610401/8000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (44071739439/275000000000)⟩, ⟨134, true, (484953772219/1100000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨125, true, (87834565785869/251000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (61364688387/215703125000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 38, 39, 40, 43, 45, 48, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [23, 34, 12, 4, 9, 16, 32], ⟨467, true, (14749/100000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,3, false⟩, [15, 0, 44, 48, 53, 1, 8], ⟨236, true, (13447/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [23, 36, 8, 0, 3, 18, 34], ⟨467, true, (147909/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [16, 0, 42, 6, 53, 13, 14], ⟨16, true, (28599/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [24, 34, 36, 37, 41, 9, 38], ⟨367, true, (124849/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [24, 29, 31, 33, 13, 1, 49], ⟨17, true, (142499/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [25, 30, 32, 34, 47, 12, 46], ⟨127, true, (140151/1000000)⟩⟩, ⟨.polynomial 17, [54, 3, 25], ⟨14, true, (6343/15625)⟩⟩]
def state8 : List Endpoint := [⟨14, true, (6343/15625)⟩, ⟨127, true, (140151/1000000)⟩, ⟨17, true, (142499/1000000)⟩, ⟨367, true, (124849/1000000)⟩, ⟨16, true, (28599/200000)⟩, ⟨467, true, (147909/1000000)⟩, ⟨236, true, (13447/100000)⟩, ⟨467, true, (14749/100000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 24, [55, 51, 5], ⟨47, true, (333909/1000000)⟩⟩, ⟨.polynomial 18, [54, 3, 39], ⟨15, true, (328499/1000000)⟩⟩, ⟨.polynomial 19, [8, 16, 44], ⟨123, true, (333391/1000000)⟩⟩, ⟨.polynomial 20, [9, 50, 6], ⟨237, true, (352319/1000000)⟩⟩, ⟨.polynomial 22, [37, 63, 51, 4, 5, 59, 26], ⟨126, true, (106487/1000000)⟩⟩, ⟨.polynomial 7, [48, 60, 44, 61, 47, 15, 35], ⟨356, true, (217317/1000000)⟩⟩, ⟨.polynomial 25, [62, 53, 51, 29, 61, 2, 27], ⟨36, true, (27901/250000)⟩⟩, ⟨.polynomial 8, [66, 49, 62, 4, 64, 53, 38], ⟨246, true, (1647/12500)⟩⟩]
def state9 : List Endpoint := [⟨246, true, (1647/12500)⟩, ⟨36, true, (27901/250000)⟩, ⟨356, true, (217317/1000000)⟩, ⟨126, true, (106487/1000000)⟩, ⟨237, true, (352319/1000000)⟩, ⟨123, true, (333391/1000000)⟩, ⟨15, true, (328499/1000000)⟩, ⟨47, true, (333909/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 9, [18, 50, 62, 54, 63, 51, 39], ⟨456, true, (189821/1000000)⟩⟩, ⟨.polynomial 11, [64, 63, 0], ⟨45, true, (375821/1000000)⟩⟩, ⟨.polynomial 15, [2, 57, 15], ⟨247, true, (372669/1000000)⟩⟩, ⟨.polynomial 23, [7, 32], ⟨234, true, (111369/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [43, 54, 16, 5, 11, 36, 52], ⟨467, true, (74093/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,3, false⟩, [35, 0, 64, 68, 73, 1, 9], ⟨236, true, (67419/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [43, 56, 9, 0, 3, 38, 54], ⟨467, true, (37057/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [36, 0, 62, 7, 73, 15, 17], ⟨16, true, (71961/500000)⟩⟩]
def state10 : List Endpoint := [⟨16, true, (71961/500000)⟩, ⟨467, true, (37057/250000)⟩, ⟨236, true, (67419/500000)⟩, ⟨467, true, (74093/500000)⟩, ⟨234, true, (111369/1000000)⟩, ⟨247, true, (372669/1000000)⟩, ⟨45, true, (375821/1000000)⟩, ⟨456, true, (189821/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨16, true, (71961/500000)⟩, ⟨467, true, (37057/250000)⟩, ⟨236, true, (67419/500000)⟩, ⟨45, true, (375821/1000000)⟩, ⟨356, true, (217317/1000000)⟩, ⟨126, true, (106487/1000000)⟩, ⟨15, true, (328499/1000000)⟩, ⟨247, false, (349813/500000)⟩, ⟨47, false, (123451/200000)⟩, ⟨27, true, (117673/1000000)⟩, ⟨347, true, (95497/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨146, true, (169957/1000000)⟩, ⟨569, false, (166996226593/313750000000)⟩, ⟨145, false, (615046227781/1100000000000)⟩, ⟨14, false, (7559809/10040000)⟩, ⟨13, false, (662534100951/1004000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (4242610401/8000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (44071739439/275000000000)⟩, ⟨134, true, (484953772219/1100000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨125, true, (87834565785869/251000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (61364688387/215703125000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 6, 10, 11, 14, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [14, 23, 25, 26, 30, 4, 27], ⟨367, true, (1951/15625)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [14, 18, 20, 22, 7, 1, 38], ⟨17, true, (28609/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [15, 19, 21, 23, 36, 7, 35], ⟨127, true, (561/4000)⟩⟩, ⟨.polynomial 17, [42, 3, 15], ⟨14, true, (406879/1000000)⟩⟩, ⟨.polynomial 24, [43, 40, 5], ⟨47, true, (83557/250000)⟩⟩, ⟨.polynomial 18, [43, 3, 28], ⟨15, true, (65809/200000)⟩⟩, ⟨.polynomial 19, [8, 11, 33], ⟨123, true, (13373/40000)⟩⟩, ⟨.polynomial 20, [9, 39, 6], ⟨237, true, (176351/500000)⟩⟩]
def state11 : List Endpoint := [⟨237, true, (176351/500000)⟩, ⟨123, true, (13373/40000)⟩, ⟨15, true, (65809/200000)⟩, ⟨47, true, (83557/250000)⟩, ⟨14, true, (406879/1000000)⟩, ⟨127, true, (561/4000)⟩, ⟨17, true, (28609/200000)⟩, ⟨367, true, (1951/15625)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 22, [26, 51, 40, 4, 5, 47, 16], ⟨126, true, (53321/500000)⟩⟩, ⟨.polynomial 7, [37, 48, 33, 49, 36, 12, 24], ⟨356, true, (217331/1000000)⟩⟩, ⟨.polynomial 25, [50, 42, 40, 19, 49, 2, 17], ⟨36, true, (22331/200000)⟩⟩, ⟨.polynomial 8, [54, 38, 50, 4, 52, 42, 27], ⟨246, true, (32973/250000)⟩⟩, ⟨.polynomial 23, [4, 19], ⟨234, true, (11149/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [29, 40, 13, 2, 8, 23, 38], ⟨467, true, (9273/62500)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,3, false⟩, [22, 0, 50, 53, 58, 1, 6], ⟨236, true, (67457/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [22, 1, 47, 3, 57, 11, 13], ⟨16, true, (144157/1000000)⟩⟩]
def state12 : List Endpoint := [⟨16, true, (144157/1000000)⟩, ⟨236, true, (67457/500000)⟩, ⟨467, true, (9273/62500)⟩, ⟨234, true, (11149/100000)⟩, ⟨246, true, (32973/250000)⟩, ⟨36, true, (22331/200000)⟩, ⟨356, true, (217331/1000000)⟩, ⟨126, true, (53321/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [30, 39, 41, 42, 46, 6, 43], ⟨367, true, (124867/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [30, 34, 36, 38, 11, 1, 54], ⟨17, true, (143181/1000000)⟩⟩, ⟨.polynomial 17, [57, 2, 30], ⟨14, true, (203557/500000)⟩⟩, ⟨.polynomial 24, [58, 55, 5], ⟨47, true, (10449/31250)⟩⟩, ⟨.polynomial 19, [5, 11, 47], ⟨123, true, (83639/250000)⟩⟩, ⟨.polynomial 20, [6, 53, 4], ⟨237, true, (352781/1000000)⟩⟩, ⟨.polynomial 25, [62, 54, 52, 31, 61, 0, 29], ⟨36, true, (22333/200000)⟩⟩, ⟨.polynomial 8, [66, 50, 62, 2, 64, 54, 39], ⟨246, true, (5277/40000)⟩⟩]
def state13 : List Endpoint := [⟨246, true, (5277/40000)⟩, ⟨36, true, (22333/200000)⟩, ⟨237, true, (352781/1000000)⟩, ⟨123, true, (83639/250000)⟩, ⟨47, true, (10449/31250)⟩, ⟨14, true, (203557/500000)⟩, ⟨17, true, (143181/1000000)⟩, ⟨367, true, (124867/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨246, true, (5277/40000)⟩, ⟨36, true, (22333/200000)⟩, ⟨237, true, (352781/1000000)⟩, ⟨47, true, (10449/31250)⟩, ⟨14, true, (203557/500000)⟩, ⟨17, true, (143181/1000000)⟩, ⟨367, true, (124867/1000000)⟩, ⟨16, true, (144157/1000000)⟩, ⟨247, false, (349813/500000)⟩, ⟨47, false, (123451/200000)⟩, ⟨27, true, (117673/1000000)⟩, ⟨347, true, (95497/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, false, (662534100951/1004000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (44071739439/275000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (61364688387/215703125000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 4, 5, 6, 7, 8, 31, 32, 33, 34, 35, 40, 41, 43, 44, 46, 49, 51, 53, 54, 56, 59, 60, 61, 62, 63, 64, 66, 68] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 23, [2, 8], ⟨234, true, (22303/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [14, 20, 8, 2, 4, 12, 19], ⟨467, true, (148423/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,3, false⟩, [11, 0, 26, 29, 32, 1, 4], ⟨236, true, (13493/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [11, 1, 25, 3, 32, 7, 8], ⟨16, true, (18027/125000)⟩⟩, ⟨.polynomial 24, [31, 28, 2], ⟨47, true, (334423/1000000)⟩⟩, ⟨.polynomial 20, [2, 27, 11], ⟨237, true, (352797/1000000)⟩⟩, ⟨.polynomial 25, [34, 28, 27, 16, 33, 0, 14], ⟨36, true, (111667/1000000)⟩⟩, ⟨.polynomial 23, [1, 15], ⟨234, true, (697/6250)⟩⟩]
def state14 : List Endpoint := [⟨234, true, (697/6250)⟩, ⟨36, true, (111667/1000000)⟩, ⟨237, true, (352797/1000000)⟩, ⟨47, true, (334423/1000000)⟩, ⟨16, true, (18027/125000)⟩, ⟨236, true, (13493/100000)⟩, ⟨467, true, (148423/1000000)⟩, ⟨234, true, (22303/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [21, 27, 4, 1, 3, 19, 26], ⟨467, true, (3711/25000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,3, false⟩, [18, 0, 33, 36, 39, 1, 3], ⟨236, true, (134933/1000000)⟩⟩, ⟨.polynomial 20, [0, 32, 16], ⟨237, true, (441/1250)⟩⟩]
def state15 : List Endpoint := [⟨237, true, (441/1250)⟩, ⟨236, true, (134933/1000000)⟩, ⟨467, true, (3711/25000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-279/1000),[])]
def factor6 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-441/1250),[])]
def factor8 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation20
def factor20 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2]),(-1,[4])]
def factor24 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state15, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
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
  · have he := hb (⟨569, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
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
  · have he := hb (⟨237, true, (441/1250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((441/1250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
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
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation20.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation20.rel.index facts true).getD [] = (CoordinateRelation20.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.rel.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((124149/1000000),(411379/1000000)), ((123761/1000000),(470119/1000000)), ((553217/1000000),(108909/125000)), ((424541/1000000),(84659/100000)), ((530223/1000000),(108909/125000)), ((572751/1000000),(218899/250000)), ((262269/1000000),(472451/1000000)), ((36989/125000),(25391/50000)), ((224133/1000000),(160739/250000)), ((570207/1000000),(437929/500000)), ((722743/1000000),1), ((62071/500000),(31657/55000)), ((123761/1000000),(7453/15625)), ((147231/200000),1)]

def box0 : Box := [((4941/40000),(85761/200000)), ((31/251),(98849/200000)), ((54149/100000),(87639/100000)), ((23343/55000),(863131/1000000)), ((529671/1000000),(87639/100000)), ((562363/1000000),(35059/40000)), ((127171/500000),(478451/1000000)), ((3663/12500),(259853/500000)), ((208851/1000000),(161721/250000)), ((564407/1000000),(220/251)), ((706739/1000000),1), ((4941/40000),(31657/55000)), ((31/251),(481743/1000000)), ((725967/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(4941/40000)⟩, ⟨1,11,true,(4941/40000)⟩, ⟨2,10,true,(706739/1000000)⟩, ⟨3,3,false,(863131/1000000)⟩, ⟨4,13,true,(725967/1000000)⟩, ⟨5,12,false,(481743/1000000)⟩, ⟨6,2,true,(54149/100000)⟩, ⟨6,5,true,(562363/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((4941/40000),(85761/200000)), ((31/251),(236939/500000)), ((54149/100000),(87639/100000)), ((23343/55000),(863131/1000000)), ((529671/1000000),(87639/100000)), ((562363/1000000),(35059/40000)), ((258147/1000000),(59659/125000)), ((3663/12500),(64499/125000)), ((43067/200000),(646771/1000000)), ((35383/62500),(35059/40000)), ((706739/1000000),1), ((4941/40000),(31657/55000)), ((31/251),(481743/1000000)), ((725967/1000000),1)]
def cutGroup1 : List Cut := [⟨6,6,false,(59659/125000)⟩, ⟨6,7,false,(64499/125000)⟩, ⟨7,1,false,(236939/500000)⟩, ⟨8,9,false,(35059/40000)⟩, ⟨9,6,true,(258147/1000000)⟩, ⟨10,8,true,(43067/200000)⟩, ⟨11,9,true,(35383/62500)⟩, ⟨12,8,false,(646771/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((4941/40000),(13203/31250)), ((123571/1000000),(236939/500000)), ((54149/100000),(437129/500000)), ((424449/1000000),(863131/1000000)), ((529671/1000000),(437129/500000)), ((562363/1000000),(7009/8000)), ((258147/1000000),(59659/125000)), ((294199/1000000),(64499/125000)), ((43067/200000),(646771/1000000)), ((35383/62500),(35059/40000)), ((706739/1000000),1), ((4941/40000),(31657/55000)), ((123571/1000000),(481743/1000000)), ((725967/1000000),1)]
def cutGroup2 : List Cut := [⟨13,0,false,(13203/31250)⟩, ⟨13,7,true,(294199/1000000)⟩, ⟨14,2,false,(437129/500000)⟩, ⟨15,4,false,(437129/500000)⟩, ⟨16,5,false,(7009/8000)⟩, ⟨17,12,true,(123571/1000000)⟩, ⟨18,1,true,(123571/1000000)⟩, ⟨19,3,true,(424449/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((61943/500000),(13203/31250)), ((12363/100000),(236939/500000)), ((54149/100000),(174839/200000)), ((424449/1000000),(855327/1000000)), ((529743/1000000),(437129/500000)), ((562363/1000000),(7009/8000)), ((258147/1000000),(59659/125000)), ((294199/1000000),(64499/125000)), ((43067/200000),(646771/1000000)), ((35383/62500),(35059/40000)), ((178763/250000),1), ((15487/125000),(31657/55000)), ((12363/100000),(481743/1000000)), ((725967/1000000),1)]
def cutGroup3 : List Cut := [⟨20,4,true,(529743/1000000)⟩, ⟨0,0,true,(61943/500000)⟩, ⟨21,1,true,(12363/100000)⟩, ⟨22,12,true,(12363/100000)⟩, ⟨1,11,true,(15487/125000)⟩, ⟨2,2,false,(174839/200000)⟩, ⟨2,10,true,(178763/250000)⟩, ⟨3,3,false,(855327/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((61943/500000),(13203/31250)), ((12363/100000),(235837/500000)), ((1714/3125),(174839/200000)), ((424449/1000000),(855327/1000000)), ((529743/1000000),(437129/500000)), ((568441/1000000),(109513/125000)), ((258147/1000000),(237243/500000)), ((294199/1000000),(51101/100000)), ((43067/200000),(646771/1000000)), ((35383/62500),(35059/40000)), ((178763/250000),1), ((15487/125000),(31657/55000)), ((12363/100000),(478963/1000000)), ((1169/1600),1)]
def cutGroup4 : List Cut := [⟨4,5,false,(109513/125000)⟩, ⟨4,13,true,(1169/1600)⟩, ⟨5,12,false,(478963/1000000)⟩, ⟨6,2,true,(1714/3125)⟩, ⟨6,5,true,(568441/1000000)⟩, ⟨6,6,false,(237243/500000)⟩, ⟨6,7,false,(51101/100000)⟩, ⟨7,1,false,(235837/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((61943/500000),(415741/1000000)), ((12363/100000),(235837/500000)), ((1714/3125),(174839/200000)), ((424449/1000000),(855327/1000000)), ((529743/1000000),(174839/200000)), ((568441/1000000),(109513/125000)), ((8143/31250),(237243/500000)), ((59041/200000),(51101/100000)), ((219769/1000000),(322237/500000)), ((568311/1000000),(109513/125000)), ((178763/250000),1), ((15487/125000),(31657/55000)), ((12363/100000),(478963/1000000)), ((1169/1600),1)]
def cutGroup5 : List Cut := [⟨8,9,false,(109513/125000)⟩, ⟨9,6,true,(8143/31250)⟩, ⟨10,8,true,(219769/1000000)⟩, ⟨11,9,true,(568311/1000000)⟩, ⟨12,8,false,(322237/500000)⟩, ⟨13,0,false,(415741/1000000)⟩, ⟨13,7,true,(59041/200000)⟩, ⟨23,4,false,(174839/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((61953/500000),(415741/1000000)), ((4947/40000),(235837/500000)), ((1714/3125),(872851/1000000)), ((849/2000),(855327/1000000)), ((529743/1000000),(872851/1000000)), ((568441/1000000),(27371/31250)), ((8143/31250),(237243/500000)), ((59041/200000),(51101/100000)), ((219769/1000000),(322237/500000)), ((568311/1000000),(109513/125000)), ((178763/250000),1), ((61953/500000),(31657/55000)), ((4947/40000),(478963/1000000)), ((1169/1600),1)]
def cutGroup6 : List Cut := [⟨24,0,true,(61953/500000)⟩, ⟨25,11,true,(61953/500000)⟩, ⟨14,2,false,(872851/1000000)⟩, ⟨15,4,false,(872851/1000000)⟩, ⟨16,5,false,(27371/31250)⟩, ⟨17,12,true,(4947/40000)⟩, ⟨18,1,true,(4947/40000)⟩, ⟨19,3,true,(849/2000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((15517/125000),(415741/1000000)), ((123713/1000000),(235837/500000)), ((1714/3125),(87281/100000)), ((849/2000),(84659/100000)), ((66253/125000),(872851/1000000)), ((568441/1000000),(27371/31250)), ((8143/31250),(237243/500000)), ((59041/200000),(51101/100000)), ((219769/1000000),(322237/500000)), ((568311/1000000),(109513/125000)), ((722743/1000000),1), ((62071/500000),(31657/55000)), ((123713/1000000),(478963/1000000)), ((1169/1600),1)]
def cutGroup7 : List Cut := [⟨20,4,true,(66253/125000)⟩, ⟨0,0,true,(15517/125000)⟩, ⟨21,1,true,(123713/1000000)⟩, ⟨22,12,true,(123713/1000000)⟩, ⟨1,11,true,(62071/500000)⟩, ⟨2,2,false,(87281/100000)⟩, ⟨2,10,true,(722743/1000000)⟩, ⟨3,3,false,(84659/100000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((15517/125000),(415741/1000000)), ((123713/1000000),(470119/1000000)), ((553217/1000000),(87281/100000)), ((849/2000),(84659/100000)), ((66253/125000),(872851/1000000)), ((572751/1000000),(437929/500000)), ((8143/31250),(472451/1000000)), ((59041/200000),(25391/50000)), ((219769/1000000),(322237/500000)), ((568311/1000000),(109513/125000)), ((722743/1000000),1), ((62071/500000),(31657/55000)), ((123713/1000000),(7453/15625)), ((147231/200000),1)]
def cutGroup8 : List Cut := [⟨4,5,false,(437929/500000)⟩, ⟨4,13,true,(147231/200000)⟩, ⟨5,12,false,(7453/15625)⟩, ⟨6,2,true,(553217/1000000)⟩, ⟨6,5,true,(572751/1000000)⟩, ⟨6,6,false,(472451/1000000)⟩, ⟨6,7,false,(25391/50000)⟩, ⟨7,1,false,(470119/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((15517/125000),(411379/1000000)), ((123713/1000000),(470119/1000000)), ((553217/1000000),(87281/100000)), ((849/2000),(84659/100000)), ((66253/125000),(87281/100000)), ((572751/1000000),(437929/500000)), ((262269/1000000),(472451/1000000)), ((36989/125000),(25391/50000)), ((224133/1000000),(160739/250000)), ((570207/1000000),(437929/500000)), ((722743/1000000),1), ((62071/500000),(31657/55000)), ((123713/1000000),(7453/15625)), ((147231/200000),1)]
def cutGroup9 : List Cut := [⟨8,9,false,(437929/500000)⟩, ⟨9,6,true,(262269/1000000)⟩, ⟨10,8,true,(224133/1000000)⟩, ⟨11,9,true,(570207/1000000)⟩, ⟨12,8,false,(160739/250000)⟩, ⟨13,0,false,(411379/1000000)⟩, ⟨13,7,true,(36989/125000)⟩, ⟨23,4,false,(87281/100000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨24,0,true,(124149/1000000)⟩, ⟨14,2,false,(108909/125000)⟩, ⟨15,4,false,(108909/125000)⟩, ⟨16,5,false,(218899/250000)⟩, ⟨17,12,true,(123761/1000000)⟩, ⟨18,1,true,(123761/1000000)⟩, ⟨19,3,true,(424541/1000000)⟩, ⟨20,4,true,(530223/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state15, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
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
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  exact coordinate_bounds p hbox hs hstate15


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHQ hAFP hAFQ hACP hAEP
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRmmppp
