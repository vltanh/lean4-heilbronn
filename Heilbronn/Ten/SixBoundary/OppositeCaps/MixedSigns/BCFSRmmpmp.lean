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

/-! The scalar contradiction of the BC/FS route rmmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmpmp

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

def facts : List SFact := [Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (6,8,0) true, Bracket.fact (4,6,1) false, Bracket.fact (4,6,9) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,4) true, Bracket.fact (7,2,1) false, Bracket.fact (6,9,3) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (6,0,9) false, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) false, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) false :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (7,2,4) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (6,0,9) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨2, .central false, .hull 4, .hull 6, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (6,8,0) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (4,6,0) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 4, .central false, .hull 2, false, false⟩, ⟨6, .hull 6, .central false, .hull 4, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨0, .hull 3, .central false, .hull 2, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩]) ht8 (by rfl)
  let tb20 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,2) false) :: tb16
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht16 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨145, false, (31657/55000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨237, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (279/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (279/1000)⟩]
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,0,2,1,6⟩
def clause : Clause := [[(1,[23, 136]), (-1,[13, 236]), (-1,[36, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,6,9⟩
def clause : Clause := [[(1,[23, 369]), (-1,[36, 239]), (-1,[39, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 3 2 4 1 7
def clause : Clause := [[(1,[124, 37]), (-1,[147, 23]), (-1,[127, 34]), (-1,[247, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 3 2 4 6 7
def clause : Clause := [[(-1,[246, 37]), (1,[467, 23]), (-1,[267, 34]), (-1,[247, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 3 2 6 8 9
def clause : Clause := [[(-1,[268, 39]), (1,[689, 23]), (-1,[289, 36]), (-1,[269, 38])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (-1,[124, 36]), (1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 9 3 4 5 1
def clause : Clause := [[(-1,[345, 19]), (-1,[145, 39]), (1,[135, 49]), (-1,[134, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 7 0 2 5 1
def clause : Clause := [[(-1,[25, 147]), (1,[125, 47]), (-1,[15, 247]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 5 1 0 2 8 9
def clause : Clause := [[(-1,[28, 159]), (-1,[289, 15]), (1,[89, 125]), (-1,[29, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 6 9 3 4 5 1
def clause : Clause := [[(-1,[345, 169]), (-1,[145, 369]), (1,[135, 469]), (-1,[134, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.supportPent (2,3,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.supportPent (7,4,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def terms : SignedPoly := [(1,[(2,3,4)]),(-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := earSupportTerms (2,0,1,5,4) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (1,[136, 24]), (-1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 2 4 0 3 6 7
def clause : Clause := [[(-1,[36, 247]), (1,[367, 24]), (-1,[67, 234]), (-1,[37, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 2 4 3 5 1 6
def clause : Clause := [[(-1,[135, 246]), (-1,[156, 234]), (-1,[136, 245]), (1,[356, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (-1,[134, 57]), (1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.quad (2,4,5,9) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.quad (4,5,9,1) [7] false
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.affine (0,2,4,1)
def clause : Clause := [[(-1,[24]), (-1,[14]), (1,[12]), (1,[124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 5 1 0 2 4 9
def clause : Clause := [[(-1,[24, 159]), (-1,[249, 15]), (1,[49, 125]), (-1,[29, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,4,5,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,4,8,3,2) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C27.terms (by simpa [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.1) (by decide +kernel),
    signed_clause hs C28.terms (by simpa [C28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C29.terms (by
      have h := p.upper_area.1
      norm_num [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C30.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C31.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C32.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 2 0 1 5 4 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,0,1) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,1) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,5) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,5) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (2,4,5,9) [6, 7] true (by decide +kernel),
    quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [3, 35, 19], ⟨257, false, (566989/1000000)⟩⟩, ⟨.polynomial 1, [66, 56, 64, 59, 14], ⟨25, true, (44437/250000)⟩⟩, ⟨.polynomial 1, [67, 57, 65, 60, 16], ⟨13, true, (170017/1000000)⟩⟩, ⟨.polynomial 2, [1, 60, 65, 61, 19], ⟨56, true, (32303/250000)⟩⟩, ⟨.polynomial 3, [69, 57, 64, 62, 18], ⟨39, true, (170017/1000000)⟩⟩, ⟨.polynomial 4, [2, 53, 62, 54, 21], ⟨136, true, (96349/1000000)⟩⟩, ⟨.polynomial 5, [63, 51, 1, 54, 22], ⟨369, true, (96349/1000000)⟩⟩, ⟨.polynomial 6, [56, 38, 53, 39, 8], ⟨234, true, (11851/125000)⟩⟩]
def state0 : List Endpoint := [⟨234, true, (11851/125000)⟩, ⟨369, true, (96349/1000000)⟩, ⟨136, true, (96349/1000000)⟩, ⟨39, true, (170017/1000000)⟩, ⟨56, true, (32303/250000)⟩, ⟨13, true, (170017/1000000)⟩, ⟨25, true, (44437/250000)⟩, ⟨257, false, (566989/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [66, 31, 62, 37, 19], ⟨357, true, (11961/100000)⟩⟩, ⟨.polynomial 8, [6, 36, 64, 41, 11], ⟨14, true, (5913/31250)⟩⟩, ⟨.polynomial 9, [54, 33, 51, 34, 10], ⟨127, true, (22731/200000)⟩⟩, ⟨.polynomial 10, [35, 76, 0, 70, 53, 8, 17], ⟨37, true, (116297/1000000)⟩⟩, ⟨.polynomial 11, [55, 0, 50, 71, 54, 69, 28], ⟨467, true, (17341/125000)⟩⟩, ⟨.polynomial 12, [50, 8, 47, 70, 49, 69, 29], ⟨689, true, (23261/200000)⟩⟩, ⟨.polynomial 13, [6, 66, 46, 76, 58, 71, 23], ⟨46, true, (13297/100000)⟩⟩, ⟨.polynomial 14, [48, 65, 42, 10, 47, 68, 17], ⟨49, true, (202321/1000000)⟩⟩]
def state1 : List Endpoint := [⟨49, true, (202321/1000000)⟩, ⟨46, true, (13297/100000)⟩, ⟨689, true, (23261/200000)⟩, ⟨467, true, (17341/125000)⟩, ⟨37, true, (116297/1000000)⟩, ⟨127, true, (22731/200000)⟩, ⟨14, true, (5913/31250)⟩, ⟨357, true, (11961/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [14, 40, 71, 58, 79, 42, 20], ⟨47, true, (122741/1000000)⟩⟩, ⟨.polynomial 16, [78, 38, 51, 72, 77, 39, 21], ⟨89, true, (154569/1000000)⟩⟩, ⟨.polynomial 17, [82, 41, 62, 72, 81, 44, 30], ⟨257, true, (98363/1000000)⟩⟩, ⟨.polynomial 18, [52, 37, 46, 12, 51, 39, 21], ⟨469, true, (178871/1000000)⟩⟩, ⟨.polynomial 19, [82, 5, 63], ⟨24, true, (31897/100000)⟩⟩, ⟨.polynomial 20, [69, 61, 15], ⟨123, true, (282349/1000000)⟩⟩, ⟨.polynomial 21, [65, 60, 9], ⟨247, true, (40591/125000)⟩⟩, ⟨.polynomial 22, [66, 59, 3], ⟨249, true, (364871/1000000)⟩⟩]
def state2 : List Endpoint := [⟨249, true, (364871/1000000)⟩, ⟨247, true, (40591/125000)⟩, ⟨123, true, (282349/1000000)⟩, ⟨24, true, (31897/100000)⟩, ⟨469, true, (178871/1000000)⟩, ⟨257, true, (98363/1000000)⟩, ⟨89, true, (154569/1000000)⟩, ⟨47, true, (122741/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [5, 13, 47], ⟨125, true, (152509/500000)⟩⟩, ⟨.polynomial 24, [62, 61, 11], ⟨289, true, (60461/200000)⟩⟩, ⟨.polynomial 25, [73, 25], ⟨235, true, (62183/500000)⟩⟩, ⟨.polynomial 26, [4, 35], ⟨347, true, (115229/1000000)⟩⟩, ⟨.polynomial 27, [93], ⟨234, true, (279/1000)⟩⟩, ⟨.polynomial 28, [84], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 29, [57], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 30, [], ⟨459, false, (249/1000)⟩⟩]
def state3 : List Endpoint := [⟨459, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨347, true, (115229/1000000)⟩, ⟨235, true, (62183/500000)⟩, ⟨289, true, (60461/200000)⟩, ⟨125, true, (152509/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [], ⟨159, false, (249/1000)⟩⟩, ⟨.polynomial 32, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,5, false⟩, [50, 82, 91, 96, 92, 7], ⟨356, true, (117757/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,1, false⟩, [51, 83, 92, 97, 5, 13], ⟨136, true, (120453/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [52, 84, 93, 98, 26, 80, 68], ⟨146, true, (58031/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [53, 85, 94, 99, 20, 14, 9], ⟨467, true, (32359/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [54, 86, 95, 100, 22, 14, 68], ⟨469, true, (110193/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [55, 87, 96, 101, 94, 14, 68], ⟨156, true, (157893/500000)⟩⟩]
def state4 : List Endpoint := [⟨156, true, (157893/500000)⟩, ⟨469, true, (110193/500000)⟩, ⟨467, true, (32359/200000)⟩, ⟨146, true, (58031/200000)⟩, ⟨136, true, (120453/1000000)⟩, ⟨356, true, (117757/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨156, true, (157893/500000)⟩, ⟨469, true, (110193/500000)⟩, ⟨467, true, (32359/200000)⟩, ⟨146, true, (58031/200000)⟩, ⟨136, true, (120453/1000000)⟩, ⟨356, true, (117757/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨289, true, (60461/200000)⟩, ⟨125, true, (152509/500000)⟩, ⟨24, true, (31897/100000)⟩, ⟨257, true, (98363/1000000)⟩, ⟨89, true, (154569/1000000)⟩, ⟨46, true, (13297/100000)⟩, ⟨127, true, (22731/200000)⟩, ⟨357, true, (11961/100000)⟩, ⟨56, true, (32303/250000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨237, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 19, 21, 22, 25, 29, 31, 36, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 55, 56, 57, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 75, 76, 77, 78, 79, 80, 83, 86, 88, 90, 91, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 105] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [34, 57, 63, 68, 61, 15, 19], ⟨567, true, (4993/50000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [35, 58, 64, 69, 17, 13, 45], ⟨689, true, (151123/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [33, 41, 61, 63, 67, 50, 49], ⟨347, true, (5747/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, true⟩, [34, 42, 62, 64, 66, 8, 7], ⟨367, true, (25089/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [32, 0, 56, 61, 73, 14, 63], ⟨16, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, true⟩, [30, 6, 55, 60, 28, 13], ⟨569, false, (309809/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,3, true⟩, [30, 45, 24, 21, 36, 35], ⟨237, false, (658657/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [28, 46, 47, 49, 72, 71, 17], ⟨37, true, (70923/250000)⟩⟩]
def state5 : List Endpoint := [⟨37, true, (70923/250000)⟩, ⟨237, false, (658657/1000000)⟩, ⟨569, false, (309809/500000)⟩, ⟨16, true, (119209/1000000)⟩, ⟨367, true, (25089/250000)⟩, ⟨347, true, (5747/31250)⟩, ⟨689, true, (151123/1000000)⟩, ⟨567, true, (4993/50000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [29, 47, 48, 50, 25, 28, 3], ⟨67, true, (15381/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, true⟩, [30, 48, 49, 51, 36, 35], ⟨247, false, (352371/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [31, 49, 50, 52, 18, 17], ⟨579, false, (3262/15625)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [5, 46, 47, 10, 73, 6, 69], ⟨17, true, (2497/20000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [6, 47, 48, 11, 25, 66, 65], ⟨127, true, (62411/500000)⟩⟩, ⟨.polynomial 33, [27, 40], ⟨25, true, (199977/1000000)⟩⟩, ⟨.polynomial 34, [75, 2, 53], ⟨15, true, (6217/20000)⟩⟩, ⟨.polynomial 35, [70, 69, 18], ⟨124, true, (95231/200000)⟩⟩]
def state6 : List Endpoint := [⟨124, true, (95231/200000)⟩, ⟨15, true, (6217/20000)⟩, ⟨25, true, (199977/1000000)⟩, ⟨127, true, (62411/500000)⟩, ⟨17, true, (2497/20000)⟩, ⟨579, false, (3262/15625)⟩, ⟨247, false, (352371/500000)⟩, ⟨67, true, (15381/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 36, [71, 68, 18], ⟨247, true, (69559/200000)⟩⟩, ⟨.polynomial 37, [32, 4, 56], ⟨125, true, (63237/200000)⟩⟩, ⟨.polynomial 38, [69, 68, 16], ⟨289, true, (337123/1000000)⟩⟩, ⟨.polynomial 39, [89, 66, 29, 30, 48], ⟨34, true, (148679/500000)⟩⟩, ⟨.polynomial 40, [31, 63, 4, 68, 29], ⟨245, true, (189527/1000000)⟩⟩, ⟨.polynomial 8, [31, 64, 6, 68, 43], ⟨14, true, (23933/100000)⟩⟩, ⟨.polynomial 9, [6, 61, 4, 62, 43], ⟨127, true, (64011/500000)⟩⟩, ⟨.polynomial 11, [78, 15, 75, 3, 6, 86, 57], ⟨467, true, (19931/100000)⟩⟩]
def state7 : List Endpoint := [⟨467, true, (19931/100000)⟩, ⟨127, true, (64011/500000)⟩, ⟨14, true, (23933/100000)⟩, ⟨245, true, (189527/1000000)⟩, ⟨34, true, (148679/500000)⟩, ⟨289, true, (337123/1000000)⟩, ⟨125, true, (63237/200000)⟩, ⟨247, true, (69559/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 13, [35, 19, 71, 92, 8, 87, 53], ⟨46, true, (88647/500000)⟩⟩, ⟨.polynomial 41, [35, 80, 20, 36, 88, 9, 58], ⟨136, true, (149983/1000000)⟩⟩, ⟨.polynomial 42, [89, 9, 17, 37, 18, 81, 59], ⟨367, true, (134867/1000000)⟩⟩, ⟨.polynomial 43, [72, 82, 27, 38, 1, 6, 53], ⟨356, true, (88991/500000)⟩⟩, ⟨.polynomial 15, [14, 68, 13, 11, 97, 70, 52], ⟨47, true, (16127/100000)⟩⟩, ⟨.polynomial 16, [96, 66, 10, 14, 95, 67, 53], ⟨89, true, (186683/1000000)⟩⟩, ⟨.polynomial 17, [44, 69, 14, 91, 99, 72, 62], ⟨257, true, (10969/100000)⟩⟩, ⟨.polynomial 44, [11, 70, 78, 92, 41, 73, 63], ⟨357, true, (123603/1000000)⟩⟩]
def state8 : List Endpoint := [⟨357, true, (123603/1000000)⟩, ⟨257, true, (10969/100000)⟩, ⟨89, true, (186683/1000000)⟩, ⟨47, true, (16127/100000)⟩, ⟨356, true, (88991/500000)⟩, ⟨367, true, (134867/1000000)⟩, ⟨136, true, (149983/1000000)⟩, ⟨46, true, (88647/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨357, true, (123603/1000000)⟩, ⟨257, true, (10969/100000)⟩, ⟨89, true, (186683/1000000)⟩, ⟨47, true, (16127/100000)⟩, ⟨356, true, (88991/500000)⟩, ⟨367, true, (134867/1000000)⟩, ⟨136, true, (149983/1000000)⟩, ⟨46, true, (88647/500000)⟩, ⟨467, true, (19931/100000)⟩, ⟨127, true, (64011/500000)⟩, ⟨14, true, (23933/100000)⟩, ⟨289, true, (337123/1000000)⟩, ⟨124, true, (95231/200000)⟩, ⟨15, true, (6217/20000)⟩, ⟨17, true, (2497/20000)⟩, ⟨579, false, (3262/15625)⟩, ⟨247, false, (352371/500000)⟩, ⟨237, false, (658657/1000000)⟩, ⟨347, true, (5747/31250)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 16, 17, 20, 21, 22, 25, 29, 38, 40, 41, 43, 53, 54, 55, 56, 58, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 92, 93, 95, 98, 99, 100, 101, 102] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 19, [61, 7, 52], ⟨24, true, (181647/500000)⟩⟩, ⟨.polynomial 21, [53, 51, 9], ⟨247, true, (38531/100000)⟩⟩, ⟨.polynomial 23, [3, 11, 39], ⟨125, true, (41339/125000)⟩⟩, ⟨.polynomial 45, [23], ⟨249, true, (99/200)⟩⟩, ⟨.polynomial 46, [24], ⟨149, true, (1/5)⟩⟩, ⟨.polynomial 28, [18], ⟨13, true, (6217/20000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [38, 60, 64, 67, 16, 18, 51], ⟨146, true, (329863/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [39, 61, 65, 68, 10, 5, 25], ⟨467, true, (214201/1000000)⟩⟩]
def state9 : List Endpoint := [⟨467, true, (214201/1000000)⟩, ⟨146, true, (329863/1000000)⟩, ⟨13, true, (6217/20000)⟩, ⟨149, true, (1/5)⟩, ⟨249, true, (99/200)⟩, ⟨125, true, (41339/125000)⟩, ⟨247, true, (38531/100000)⟩, ⟨24, true, (181647/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [40, 62, 66, 69, 21, 5, 51], ⟨156, true, (339481/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [41, 63, 67, 70, 66, 10, 9], ⟨567, true, (25787/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [42, 64, 68, 71, 12, 21, 52], ⟨689, true, (82743/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [28, 16, 61, 65, 73, 5, 25], ⟨16, true, (2004/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [39, 5, 63, 64, 34, 57], ⟨346, true, (9377/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, true⟩, [29, 5, 63, 65, 38, 33, 28], ⟨569, false, (76833/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,3, true⟩, [40, 51, 23, 15, 43, 42], ⟨237, false, (328701/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [38, 52, 53, 55, 27, 12], ⟨127, true, (13037/100000)⟩⟩]
def state10 : List Endpoint := [⟨127, true, (13037/100000)⟩, ⟨237, false, (328701/500000)⟩, ⟨569, false, (76833/125000)⟩, ⟨346, true, (9377/62500)⟩, ⟨16, true, (2004/15625)⟩, ⟨689, true, (82743/500000)⟩, ⟨567, true, (25787/250000)⟩, ⟨156, true, (339481/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [39, 53, 54, 56, 3, 20, 22], ⟨367, true, (77257/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [3, 50, 51, 7, 30, 5, 72], ⟨17, true, (26259/200000)⟩⟩, ⟨.polynomial 34, [75, 0, 55], ⟨15, true, (63459/200000)⟩⟩, ⟨.polynomial 35, [71, 70, 12], ⟨124, true, (515863/1000000)⟩⟩, ⟨.polynomial 37, [21, 4, 57], ⟨125, true, (16653/50000)⟩⟩, ⟨.polynomial 38, [70, 69, 10], ⟨289, true, (175743/500000)⟩⟩, ⟨.polynomial 39, [85, 67, 16, 44, 50], ⟨34, true, (155411/500000)⟩⟩, ⟨.polynomial 40, [45, 64, 3, 69, 44], ⟨245, true, (24541/125000)⟩⟩]
def state11 : List Endpoint := [⟨245, true, (24541/125000)⟩, ⟨34, true, (155411/500000)⟩, ⟨289, true, (175743/500000)⟩, ⟨125, true, (16653/50000)⟩, ⟨124, true, (515863/1000000)⟩, ⟨15, true, (63459/200000)⟩, ⟨17, true, (26259/200000)⟩, ⟨367, true, (77257/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 8, [18, 65, 5, 69, 48], ⟨14, true, (252589/1000000)⟩⟩, ⟨.polynomial 9, [5, 62, 4, 63, 48], ⟨127, true, (27433/200000)⟩⟩, ⟨.polynomial 13, [48, 14, 71, 87, 6, 84, 54], ⟨46, true, (93357/500000)⟩⟩, ⟨.polynomial 41, [21, 79, 15, 49, 85, 7, 58], ⟨136, true, (81643/500000)⟩⟩, ⟨.polynomial 43, [71, 80, 19, 50, 0, 4, 55], ⟨356, true, (47417/250000)⟩⟩, ⟨.polynomial 16, [89, 64, 7, 10, 88, 65, 55], ⟨89, true, (194701/1000000)⟩⟩, ⟨.polynomial 17, [29, 67, 10, 87, 92, 70, 60], ⟨257, true, (120069/1000000)⟩⟩, ⟨.polynomial 44, [8, 68, 76, 88, 25, 71, 61], ⟨357, true, (323/2500)⟩⟩]
def state12 : List Endpoint := [⟨357, true, (323/2500)⟩, ⟨257, true, (120069/1000000)⟩, ⟨89, true, (194701/1000000)⟩, ⟨356, true, (47417/250000)⟩, ⟨136, true, (81643/500000)⟩, ⟨46, true, (93357/500000)⟩, ⟨127, true, (27433/200000)⟩, ⟨14, true, (252589/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨357, true, (323/2500)⟩, ⟨257, true, (120069/1000000)⟩, ⟨89, true, (194701/1000000)⟩, ⟨356, true, (47417/250000)⟩, ⟨136, true, (81643/500000)⟩, ⟨46, true, (93357/500000)⟩, ⟨127, true, (27433/200000)⟩, ⟨14, true, (252589/1000000)⟩, ⟨289, true, (175743/500000)⟩, ⟨124, true, (515863/1000000)⟩, ⟨15, true, (63459/200000)⟩, ⟨17, true, (26259/200000)⟩, ⟨367, true, (77257/500000)⟩, ⟨237, false, (328701/500000)⟩, ⟨569, false, (76833/125000)⟩, ⟨149, true, (1/5)⟩, ⟨249, true, (99/200)⟩, ⟨12, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 15, 17, 18, 27, 28, 51, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 19, [57, 5, 48], ⟨24, true, (186357/500000)⟩⟩, ⟨.polynomial 23, [2, 7, 34], ⟨125, true, (175117/500000)⟩⟩, ⟨.polynomial 28, [12], ⟨13, true, (63459/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [31, 53, 57, 60, 10, 12, 44], ⟨146, true, (345953/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [32, 54, 58, 61, 14, 2, 43], ⟨156, true, (347349/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [33, 55, 59, 62, 58, 6, 5], ⟨567, true, (6661/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [34, 56, 60, 63, 8, 14, 44], ⟨689, true, (10643/62500)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [20, 19, 53, 57, 65, 4, 18], ⟨16, true, (130147/1000000)⟩⟩]
def state13 : List Endpoint := [⟨16, true, (130147/1000000)⟩, ⟨689, true, (10643/62500)⟩, ⟨567, true, (6661/62500)⟩, ⟨156, true, (347349/1000000)⟩, ⟨146, true, (345953/1000000)⟩, ⟨13, true, (63459/200000)⟩, ⟨125, true, (175117/500000)⟩, ⟨24, true, (186357/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [31, 4, 55, 56, 27, 49], ⟨346, true, (77577/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,3, true⟩, [31, 42, 15, 10, 34, 33], ⟨237, false, (164063/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [30, 43, 44, 46, 19, 8], ⟨127, true, (6997/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [31, 44, 45, 47, 2, 14, 15], ⟨367, true, (40511/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [26, 41, 42, 6, 22, 4, 63], ⟨17, true, (33139/250000)⟩⟩, ⟨.polynomial 34, [66, 0, 46], ⟨15, true, (79639/250000)⟩⟩, ⟨.polynomial 35, [62, 61, 10], ⟨124, true, (531953/1000000)⟩⟩, ⟨.polynomial 37, [16, 4, 48], ⟨125, true, (353009/1000000)⟩⟩]
def state14 : List Endpoint := [⟨125, true, (353009/1000000)⟩, ⟨124, true, (531953/1000000)⟩, ⟨15, true, (79639/250000)⟩, ⟨17, true, (33139/250000)⟩, ⟨367, true, (40511/250000)⟩, ⟨127, true, (6997/50000)⟩, ⟨237, false, (164063/250000)⟩, ⟨346, true, (77577/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 38, [61, 60, 9], ⟨289, true, (5567/15625)⟩⟩, ⟨.polynomial 39, [76, 58, 14, 36, 41], ⟨34, true, (313547/1000000)⟩⟩, ⟨.polynomial 40, [37, 55, 3, 60, 36], ⟨245, true, (39817/200000)⟩⟩, ⟨.polynomial 8, [16, 56, 5, 60, 40], ⟨14, true, (255251/1000000)⟩⟩, ⟨.polynomial 9, [5, 53, 4, 54, 40], ⟨127, true, (35747/250000)⟩⟩, ⟨.polynomial 13, [40, 13, 62, 78, 6, 75, 45], ⟨46, true, (189781/1000000)⟩⟩, ⟨.polynomial 41, [19, 70, 14, 41, 76, 7, 49], ⟨136, true, (10443/62500)⟩⟩, ⟨.polynomial 43, [62, 71, 18, 42, 0, 4, 46], ⟨356, true, (3871/20000)⟩⟩]
def state15 : List Endpoint := [⟨356, true, (3871/20000)⟩, ⟨136, true, (10443/62500)⟩, ⟨46, true, (189781/1000000)⟩, ⟨127, true, (35747/250000)⟩, ⟨14, true, (255251/1000000)⟩, ⟨245, true, (39817/200000)⟩, ⟨34, true, (313547/1000000)⟩, ⟨289, true, (5567/15625)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 16, [80, 55, 7, 10, 79, 56, 46], ⟨89, true, (49263/250000)⟩⟩, ⟨.polynomial 17, [24, 58, 10, 78, 83, 61, 51], ⟨257, true, (123219/1000000)⟩⟩, ⟨.polynomial 44, [8, 59, 67, 79, 23, 62, 52], ⟨357, true, (130333/1000000)⟩⟩, ⟨.polynomial 47, [26, 44, 50], ⟨14, false, (752781/1000000)⟩⟩, ⟨.polynomial 19, [85, 6, 76], ⟨24, true, (375781/1000000)⟩⟩, ⟨.polynomial 23, [3, 8, 62], ⟨125, true, (359207/1000000)⟩⟩, ⟨.polynomial 28, [16], ⟨13, true, (79639/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [59, 81, 85, 88, 11, 16, 72], ⟨146, true, (14037/40000)⟩⟩]
def state16 : List Endpoint := [⟨146, true, (14037/40000)⟩, ⟨13, true, (79639/250000)⟩, ⟨125, true, (359207/1000000)⟩, ⟨24, true, (375781/1000000)⟩, ⟨14, false, (752781/1000000)⟩, ⟨357, true, (130333/1000000)⟩, ⟨257, true, (123219/1000000)⟩, ⟨89, true, (49263/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [60, 82, 86, 89, 18, 2, 71], ⟨156, true, (174997/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [61, 83, 87, 90, 86, 7, 6], ⟨567, true, (21499/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [62, 84, 88, 91, 9, 17, 72], ⟨689, true, (171823/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [25, 23, 81, 85, 93, 4, 22], ⟨16, true, (13057/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [59, 4, 83, 84, 55, 77], ⟨346, true, (2449/15625)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,3, true⟩, [59, 70, 16, 11, 62, 61], ⟨237, false, (655903/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [58, 71, 72, 74, 23, 8], ⟨127, true, (143989/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [59, 72, 73, 75, 2, 15, 16], ⟨367, true, (41089/250000)⟩⟩]
def state17 : List Endpoint := [⟨367, true, (41089/250000)⟩, ⟨127, true, (143989/1000000)⟩, ⟨237, false, (655903/1000000)⟩, ⟨346, true, (2449/15625)⟩, ⟨16, true, (13057/100000)⟩, ⟨689, true, (171823/1000000)⟩, ⟨567, true, (21499/200000)⟩, ⟨156, true, (174997/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨367, true, (41089/250000)⟩, ⟨127, true, (143989/1000000)⟩, ⟨237, false, (655903/1000000)⟩, ⟨16, true, (13057/100000)⟩, ⟨689, true, (171823/1000000)⟩, ⟨567, true, (21499/200000)⟩, ⟨156, true, (174997/500000)⟩, ⟨146, true, (14037/40000)⟩, ⟨13, true, (79639/250000)⟩, ⟨24, true, (375781/1000000)⟩, ⟨14, false, (752781/1000000)⟩, ⟨257, true, (123219/1000000)⟩, ⟨15, true, (79639/250000)⟩, ⟨569, false, (76833/125000)⟩, ⟨149, true, (1/5)⟩, ⟨249, true, (99/200)⟩, ⟨12, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 14, 26, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [13, 27, 28, 5, 12, 3, 49], ⟨17, true, (132811/1000000)⟩⟩, ⟨.polynomial 34, [52, 0, 32], ⟨15, true, (318811/1000000)⟩⟩, ⟨.polynomial 35, [48, 47, 9], ⟨124, true, (21477/40000)⟩⟩, ⟨.polynomial 37, [14, 4, 34], ⟨125, true, (22513/62500)⟩⟩, ⟨.polynomial 38, [47, 46, 8], ⟨289, true, (357823/1000000)⟩⟩, ⟨.polynomial 39, [62, 44, 13, 23, 28], ⟨34, true, (1963/6250)⟩⟩, ⟨.polynomial 40, [24, 41, 3, 46, 23], ⟨245, true, (3124/15625)⟩⟩, ⟨.polynomial 8, [15, 42, 5, 46, 27], ⟨14, true, (7993/31250)⟩⟩]
def state18 : List Endpoint := [⟨14, true, (7993/31250)⟩, ⟨245, true, (3124/15625)⟩, ⟨34, true, (1963/6250)⟩, ⟨289, true, (357823/1000000)⟩, ⟨125, true, (22513/62500)⟩, ⟨124, true, (21477/40000)⟩, ⟨15, true, (318811/1000000)⟩, ⟨17, true, (132811/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 9, [5, 39, 4, 40, 27], ⟨127, true, (72477/500000)⟩⟩, ⟨.polynomial 13, [27, 12, 48, 64, 6, 61, 32], ⟨46, true, (9533/50000)⟩⟩, ⟨.polynomial 41, [18, 56, 13, 28, 62, 7, 35], ⟨136, true, (168099/1000000)⟩⟩, ⟨.polynomial 43, [48, 57, 17, 29, 0, 4, 33], ⟨356, true, (38957/200000)⟩⟩, ⟨.polynomial 16, [66, 41, 7, 10, 65, 42, 33], ⟨89, true, (197743/1000000)⟩⟩, ⟨.polynomial 17, [22, 44, 10, 64, 69, 47, 23], ⟨257, true, (62123/500000)⟩⟩, ⟨.polynomial 44, [8, 45, 53, 65, 22, 48, 24], ⟨357, true, (13059/100000)⟩⟩, ⟨.polynomial 47, [24, 31, 37], ⟨14, false, (374857/500000)⟩⟩]
def state19 : List Endpoint := [⟨14, false, (374857/500000)⟩, ⟨357, true, (13059/100000)⟩, ⟨257, true, (62123/500000)⟩, ⟨89, true, (197743/1000000)⟩, ⟨356, true, (38957/200000)⟩, ⟨136, true, (168099/1000000)⟩, ⟨46, true, (9533/50000)⟩, ⟨127, true, (72477/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 19, [71, 6, 62], ⟨24, true, (18833/50000)⟩⟩, ⟨.polynomial 23, [3, 8, 48], ⟨125, true, (1811/5000)⟩⟩, ⟨.polynomial 28, [16], ⟨13, true, (318811/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [45, 67, 71, 74, 11, 16, 58], ⟨146, true, (352291/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [46, 68, 72, 75, 18, 2, 57], ⟨156, true, (175391/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [47, 69, 73, 76, 72, 7, 6], ⟨567, true, (10777/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [48, 70, 74, 77, 9, 17, 58], ⟨689, true, (172301/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [25, 23, 67, 71, 79, 4, 22], ⟨16, true, (65331/500000)⟩⟩]
def state20 : List Endpoint := [⟨16, true, (65331/500000)⟩, ⟨689, true, (172301/1000000)⟩, ⟨567, true, (10777/100000)⟩, ⟨156, true, (175391/500000)⟩, ⟨146, true, (352291/1000000)⟩, ⟨13, true, (318811/1000000)⟩, ⟨125, true, (1811/5000)⟩, ⟨24, true, (18833/50000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [46, 4, 69, 70, 42, 63], ⟨346, true, (157171/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,3, true⟩, [46, 56, 16, 11, 49, 48], ⟨237, false, (655789/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [45, 57, 58, 60, 23, 8], ⟨127, true, (36319/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [46, 58, 59, 61, 2, 15, 16], ⟨367, true, (82507/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [41, 55, 56, 6, 26, 4, 77], ⟨17, true, (2076/15625)⟩⟩, ⟨.polynomial 34, [80, 0, 60], ⟨15, true, (19929/62500)⟩⟩, ⟨.polynomial 35, [76, 75, 10], ⟨124, true, (538291/1000000)⟩⟩, ⟨.polynomial 37, [17, 4, 62], ⟨125, true, (181261/500000)⟩⟩]
def state21 : List Endpoint := [⟨125, true, (181261/500000)⟩, ⟨124, true, (538291/1000000)⟩, ⟨15, true, (19929/62500)⟩, ⟨17, true, (2076/15625)⟩, ⟨367, true, (82507/500000)⟩, ⟨127, true, (36319/250000)⟩, ⟨237, false, (655789/1000000)⟩, ⟨346, true, (157171/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨125, true, (181261/500000)⟩, ⟨124, true, (538291/1000000)⟩, ⟨15, true, (19929/62500)⟩, ⟨17, true, (2076/15625)⟩, ⟨367, true, (82507/500000)⟩, ⟨237, false, (655789/1000000)⟩, ⟨16, true, (65331/500000)⟩, ⟨689, true, (172301/1000000)⟩, ⟨156, true, (175391/500000)⟩, ⟨13, true, (318811/1000000)⟩, ⟨24, true, (18833/50000)⟩, ⟨14, false, (374857/500000)⟩, ⟨569, false, (76833/125000)⟩, ⟨149, true, (1/5)⟩, ⟨249, true, (99/200)⟩, ⟨12, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 6, 8, 9, 11, 13, 15, 16, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 38, [42, 41, 7], ⟨289, true, (358301/1000000)⟩⟩, ⟨.polynomial 39, [57, 39, 10, 18, 23], ⟨34, true, (78547/250000)⟩⟩, ⟨.polynomial 40, [19, 36, 3, 41, 18], ⟨245, true, (20017/100000)⟩⟩, ⟨.polynomial 8, [12, 37, 5, 41, 22], ⟨14, true, (255883/1000000)⟩⟩, ⟨.polynomial 9, [5, 34, 4, 35, 22], ⟨127, true, (145549/1000000)⟩⟩, ⟨.polynomial 13, [22, 11, 43, 59, 6, 56, 27], ⟨46, true, (190891/1000000)⟩⟩, ⟨.polynomial 41, [15, 51, 12, 23, 57, 7, 30], ⟨136, true, (33671/200000)⟩⟩, ⟨.polynomial 43, [43, 52, 15, 24, 0, 4, 28], ⟨356, true, (195139/1000000)⟩⟩]
def state22 : List Endpoint := [⟨356, true, (195139/1000000)⟩, ⟨136, true, (33671/200000)⟩, ⟨46, true, (190891/1000000)⟩, ⟨127, true, (145549/1000000)⟩, ⟨14, true, (255883/1000000)⟩, ⟨245, true, (20017/100000)⟩, ⟨34, true, (78547/250000)⟩, ⟨289, true, (358301/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 16, [61, 36, 7, 10, 60, 37, 28], ⟨89, true, (197947/1000000)⟩⟩, ⟨.polynomial 17, [19, 39, 10, 59, 64, 42, 20], ⟨257, true, (125033/1000000)⟩⟩, ⟨.polynomial 44, [8, 40, 48, 60, 19, 43, 21], ⟨357, true, (131169/1000000)⟩⟩, ⟨.polynomial 47, [21, 26, 32], ⟨14, false, (149767/200000)⟩⟩, ⟨.polynomial 19, [66, 6, 57], ⟨24, true, (376891/1000000)⟩⟩, ⟨.polynomial 23, [3, 8, 43], ⟨125, true, (181791/500000)⟩⟩, ⟨.polynomial 28, [16], ⟨13, true, (19929/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [40, 62, 66, 69, 11, 16, 53], ⟨146, true, (176323/500000)⟩⟩]
def state23 : List Endpoint := [⟨146, true, (176323/500000)⟩, ⟨13, true, (19929/62500)⟩, ⟨125, true, (181791/500000)⟩, ⟨24, true, (376891/1000000)⟩, ⟨14, false, (149767/200000)⟩, ⟨357, true, (131169/1000000)⟩, ⟨257, true, (125033/1000000)⟩, ⟨89, true, (197947/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [41, 63, 67, 70, 18, 2, 52], ⟨156, true, (351109/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [42, 64, 68, 71, 67, 7, 6], ⟨567, true, (108063/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [43, 65, 69, 72, 9, 17, 53], ⟨689, true, (172447/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [24, 23, 62, 66, 74, 4, 22], ⟨16, true, (130683/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [41, 4, 64, 65, 37, 58], ⟨346, true, (39321/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,3, true⟩, [41, 51, 16, 11, 44, 43], ⟨237, false, (327851/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [40, 52, 53, 55, 23, 8], ⟨127, true, (3643/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [41, 53, 54, 56, 2, 15, 16], ⟨367, true, (165189/1000000)⟩⟩]
def state24 : List Endpoint := [⟨367, true, (165189/1000000)⟩, ⟨127, true, (3643/25000)⟩, ⟨237, false, (327851/500000)⟩, ⟨346, true, (39321/250000)⟩, ⟨16, true, (130683/1000000)⟩, ⟨689, true, (172447/1000000)⟩, ⟨567, true, (108063/1000000)⟩, ⟨156, true, (351109/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [36, 50, 51, 6, 26, 4, 72], ⟨17, true, (1063/8000)⟩⟩, ⟨.polynomial 34, [75, 0, 55], ⟨15, true, (2551/8000)⟩⟩, ⟨.polynomial 35, [71, 70, 10], ⟨124, true, (269323/500000)⟩⟩, ⟨.polynomial 37, [17, 4, 57], ⟨125, true, (363753/1000000)⟩⟩, ⟨.polynomial 38, [70, 69, 9], ⟨289, true, (358447/1000000)⟩⟩, ⟨.polynomial 39, [85, 67, 14, 46, 51], ⟨34, true, (31421/100000)⟩⟩, ⟨.polynomial 40, [47, 64, 3, 69, 46], ⟨245, true, (200231/1000000)⟩⟩, ⟨.polynomial 8, [16, 65, 5, 69, 50], ⟨14, true, (51181/200000)⟩⟩]
def state25 : List Endpoint := [⟨14, true, (51181/200000)⟩, ⟨245, true, (200231/1000000)⟩, ⟨34, true, (31421/100000)⟩, ⟨289, true, (358447/1000000)⟩, ⟨125, true, (363753/1000000)⟩, ⟨124, true, (269323/500000)⟩, ⟨15, true, (2551/8000)⟩, ⟨17, true, (1063/8000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 9, [5, 62, 4, 63, 50], ⟨127, true, (29161/200000)⟩⟩, ⟨.polynomial 13, [50, 13, 71, 87, 6, 84, 55], ⟨46, true, (3819/20000)⟩⟩, ⟨.polynomial 41, [19, 79, 14, 51, 85, 7, 58], ⟨136, true, (84209/500000)⟩⟩, ⟨.polynomial 43, [71, 80, 18, 52, 0, 4, 56], ⟨356, true, (195269/1000000)⟩⟩, ⟨.polynomial 16, [89, 64, 7, 10, 88, 65, 56], ⟨89, true, (198007/1000000)⟩⟩, ⟨.polynomial 17, [24, 67, 10, 87, 92, 70, 25], ⟨257, true, (125253/1000000)⟩⟩, ⟨.polynomial 44, [8, 68, 76, 88, 23, 71, 26], ⟨357, true, (131333/1000000)⟩⟩, ⟨.polynomial 47, [26, 54, 60], ⟨14, false, (187151/250000)⟩⟩]
def state26 : List Endpoint := [⟨14, false, (187151/250000)⟩, ⟨357, true, (131333/1000000)⟩, ⟨257, true, (125253/1000000)⟩, ⟨89, true, (198007/1000000)⟩, ⟨356, true, (195269/1000000)⟩, ⟨136, true, (84209/500000)⟩, ⟨46, true, (3819/20000)⟩, ⟨127, true, (29161/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨14, false, (187151/250000)⟩, ⟨357, true, (131333/1000000)⟩, ⟨257, true, (125253/1000000)⟩, ⟨89, true, (198007/1000000)⟩, ⟨356, true, (195269/1000000)⟩, ⟨136, true, (84209/500000)⟩, ⟨46, true, (3819/20000)⟩, ⟨127, true, (29161/200000)⟩, ⟨14, true, (51181/200000)⟩, ⟨289, true, (358447/1000000)⟩, ⟨124, true, (269323/500000)⟩, ⟨15, true, (2551/8000)⟩, ⟨17, true, (1063/8000)⟩, ⟨367, true, (165189/1000000)⟩, ⟨237, false, (327851/500000)⟩, ⟨569, false, (76833/125000)⟩, ⟨149, true, (1/5)⟩, ⟨249, true, (99/200)⟩, ⟨12, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15, 16, 18, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 19, [57, 6, 48], ⟨24, true, (7539/20000)⟩⟩, ⟨.polynomial 23, [3, 8, 34], ⟨125, true, (182029/500000)⟩⟩, ⟨.polynomial 28, [13], ⟨13, true, (2551/8000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [31, 53, 57, 60, 11, 13, 44], ⟨146, true, (176367/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [32, 54, 58, 61, 57, 6, 5], ⟨567, true, (54073/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [33, 55, 59, 62, 8, 14, 43], ⟨689, true, (172491/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [20, 19, 52, 56, 64, 3, 18], ⟨16, true, (32673/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [31, 3, 54, 55, 27, 48], ⟨346, true, (2458/15625)⟩⟩]
def state27 : List Endpoint := [⟨346, true, (2458/15625)⟩, ⟨16, true, (32673/250000)⟩, ⟨689, true, (172491/1000000)⟩, ⟨567, true, (54073/500000)⟩, ⟨146, true, (176367/500000)⟩, ⟨13, true, (2551/8000)⟩, ⟨125, true, (182029/500000)⟩, ⟨24, true, (7539/20000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 2,3, true⟩, [31, 41, 15, 10, 34, 33], ⟨237, false, (655677/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [30, 42, 43, 45, 19, 7], ⟨127, true, (72927/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [31, 43, 44, 46, 2, 14, 15], ⟨367, true, (165239/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [26, 40, 41, 6, 22, 4, 62], ⟨17, true, (66439/500000)⟩⟩, ⟨.polynomial 34, [65, 0, 45], ⟨15, true, (159439/500000)⟩⟩, ⟨.polynomial 35, [61, 60, 9], ⟨124, true, (269367/500000)⟩⟩, ⟨.polynomial 37, [16, 4, 47], ⟨125, true, (364107/1000000)⟩⟩, ⟨.polynomial 38, [60, 59, 9], ⟨289, true, (358491/1000000)⟩⟩]
def state28 : List Endpoint := [⟨289, true, (358491/1000000)⟩, ⟨125, true, (364107/1000000)⟩, ⟨124, true, (269367/500000)⟩, ⟨15, true, (159439/500000)⟩, ⟨17, true, (66439/500000)⟩, ⟨367, true, (165239/1000000)⟩, ⟨127, true, (72927/500000)⟩, ⟨237, false, (655677/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 39, [75, 57, 13, 36, 41], ⟨34, true, (62843/200000)⟩⟩, ⟨.polynomial 8, [14, 54, 4, 58, 39], ⟨14, true, (25591/100000)⟩⟩, ⟨.polynomial 9, [4, 51, 3, 52, 39], ⟨127, true, (145877/1000000)⟩⟩, ⟨.polynomial 13, [39, 12, 60, 76, 5, 73, 44], ⟨46, true, (190967/1000000)⟩⟩, ⟨.polynomial 16, [76, 51, 4, 7, 75, 52, 43], ⟨89, true, (7921/40000)⟩⟩, ⟨.polynomial 17, [20, 54, 7, 74, 79, 57, 21], ⟨257, true, (12531/100000)⟩⟩, ⟨.polynomial 44, [5, 55, 63, 75, 19, 58, 22], ⟨357, true, (1051/8000)⟩⟩, ⟨.polynomial 47, [22, 41, 47], ⟨14, false, (149709/200000)⟩⟩]
def state29 : List Endpoint := [⟨14, false, (149709/200000)⟩, ⟨357, true, (1051/8000)⟩, ⟨257, true, (12531/100000)⟩, ⟨89, true, (7921/40000)⟩, ⟨46, true, (190967/1000000)⟩, ⟨127, true, (145877/1000000)⟩, ⟨14, true, (25591/100000)⟩, ⟨34, true, (62843/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 19, [81, 4, 72], ⟨24, true, (376967/1000000)⟩⟩, ⟨.polynomial 23, [3, 6, 58], ⟨125, true, (364187/1000000)⟩⟩, ⟨.polynomial 28, [13], ⟨13, true, (159439/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [55, 77, 81, 84, 9, 13, 68], ⟨146, true, (88189/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [56, 78, 82, 85, 15, 2, 67], ⟨156, true, (351247/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [57, 79, 83, 86, 82, 7, 6], ⟨567, true, (108167/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [58, 80, 84, 87, 9, 14, 68], ⟨689, true, (34501/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [22, 20, 77, 81, 89, 4, 19], ⟨16, true, (65347/500000)⟩⟩]
def state30 : List Endpoint := [⟨16, true, (65347/500000)⟩, ⟨689, true, (34501/200000)⟩, ⟨567, true, (108167/1000000)⟩, ⟨156, true, (351247/1000000)⟩, ⟨146, true, (88189/250000)⟩, ⟨13, true, (159439/500000)⟩, ⟨125, true, (364187/1000000)⟩, ⟨24, true, (376967/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨16, true, (65347/500000)⟩, ⟨689, true, (34501/200000)⟩, ⟨567, true, (108167/1000000)⟩, ⟨156, true, (351247/1000000)⟩, ⟨146, true, (88189/250000)⟩, ⟨13, true, (159439/500000)⟩, ⟨125, true, (364187/1000000)⟩, ⟨24, true, (376967/1000000)⟩, ⟨14, false, (149709/200000)⟩, ⟨257, true, (12531/100000)⟩, ⟨124, true, (269367/500000)⟩, ⟨15, true, (159439/500000)⟩, ⟨569, false, (76833/125000)⟩, ⟨149, true, (1/5)⟩, ⟨249, true, (99/200)⟩, ⟨12, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 18, 19, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [18, 30, 31, 33, 10, 6], ⟨127, true, (14589/100000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [13, 27, 28, 3, 12, 1, 49], ⟨17, true, (132879/1000000)⟩⟩, ⟨.polynomial 34, [52, 0, 32], ⟨15, true, (318879/1000000)⟩⟩, ⟨.polynomial 35, [48, 47, 7], ⟨124, true, (134689/250000)⟩⟩, ⟨.polynomial 37, [13, 3, 34], ⟨125, true, (1821/5000)⟩⟩, ⟨.polynomial 38, [47, 46, 6], ⟨289, true, (71701/200000)⟩⟩, ⟨.polynomial 39, [62, 44, 11, 23, 28], ⟨34, true, (39277/125000)⟩⟩, ⟨.polynomial 40, [24, 41, 3, 46, 23], ⟨245, true, (801/4000)⟩⟩]
def state31 : List Endpoint := [⟨245, true, (801/4000)⟩, ⟨34, true, (39277/125000)⟩, ⟨289, true, (71701/200000)⟩, ⟨125, true, (1821/5000)⟩, ⟨124, true, (134689/250000)⟩, ⟨15, true, (318879/1000000)⟩, ⟨17, true, (132879/1000000)⟩, ⟨127, true, (14589/100000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 8, [13, 42, 5, 46, 27], ⟨14, true, (255911/1000000)⟩⟩, ⟨.polynomial 9, [5, 39, 4, 40, 27], ⟨127, true, (29179/200000)⟩⟩, ⟨.polynomial 13, [27, 10, 48, 64, 6, 61, 32], ⟨46, true, (19097/100000)⟩⟩, ⟨.polynomial 41, [16, 56, 11, 28, 62, 7, 35], ⟨136, true, (168439/1000000)⟩⟩, ⟨.polynomial 43, [48, 57, 15, 29, 0, 4, 33], ⟨356, true, (97661/500000)⟩⟩, ⟨.polynomial 16, [66, 41, 7, 10, 65, 42, 33], ⟨89, true, (198031/1000000)⟩⟩, ⟨.polynomial 17, [21, 44, 10, 64, 69, 47, 22], ⟨257, true, (31331/250000)⟩⟩, ⟨.polynomial 44, [8, 45, 53, 65, 20, 48, 23], ⟨357, true, (65693/500000)⟩⟩]
def state32 : List Endpoint := [⟨357, true, (65693/500000)⟩, ⟨257, true, (31331/250000)⟩, ⟨89, true, (198031/1000000)⟩, ⟨356, true, (97661/500000)⟩, ⟨136, true, (168439/1000000)⟩, ⟨46, true, (19097/100000)⟩, ⟨127, true, (29179/200000)⟩, ⟨14, true, (255911/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 47, [23, 31, 37], ⟨14, false, (46783/62500)⟩⟩, ⟨.polynomial 19, [71, 6, 62], ⟨24, true, (37697/100000)⟩⟩, ⟨.polynomial 28, [15], ⟨13, true, (318879/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [44, 66, 70, 73, 10, 15, 57], ⟨146, true, (352761/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [45, 67, 71, 74, 70, 5, 4], ⟨567, true, (27043/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [46, 68, 72, 75, 7, 15, 56], ⟨689, true, (172509/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [43, 2, 66, 67, 39, 60], ⟨346, true, (157321/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,3, true⟩, [43, 53, 13, 8, 46, 45], ⟨237, false, (655669/1000000)⟩⟩]
def state33 : List Endpoint := [⟨237, false, (655669/1000000)⟩, ⟨346, true, (157321/1000000)⟩, ⟨689, true, (172509/1000000)⟩, ⟨567, true, (27043/250000)⟩, ⟨146, true, (352761/1000000)⟩, ⟨13, true, (318879/1000000)⟩, ⟨24, true, (37697/100000)⟩, ⟨14, false, (46783/62500)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨237, false, (655669/1000000)⟩, ⟨346, true, (157321/1000000)⟩, ⟨689, true, (172509/1000000)⟩, ⟨567, true, (27043/250000)⟩, ⟨146, true, (352761/1000000)⟩, ⟨13, true, (318879/1000000)⟩, ⟨24, true, (37697/100000)⟩, ⟨14, false, (46783/62500)⟩, ⟨356, true, (97661/500000)⟩, ⟨136, true, (168439/1000000)⟩, ⟨34, true, (39277/125000)⟩, ⟨15, true, (318879/1000000)⟩, ⟨17, true, (132879/1000000)⟩, ⟨16, true, (65347/500000)⟩, ⟨149, true, (1/5)⟩, ⟨249, true, (99/200)⟩, ⟨134, false, (721/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 17, 21, 22, 24, 37, 38, 40, 41, 42, 43, 44, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [18, 26, 27, 29, 1, 8, 9], ⟨367, true, (165257/1000000)⟩⟩, ⟨.polynomial 48, [41, 37, 0], ⟨237, true, (351257/1000000)⟩⟩, ⟨.polynomial 35, [40, 39, 6], ⟨124, true, (538761/1000000)⟩⟩, ⟨.polynomial 38, [38, 37, 5], ⟨289, true, (358509/1000000)⟩⟩, ⟨.polynomial 49, [7, 28, 27], ⟨569, true, (73543/250000)⟩⟩, ⟨.polynomial 41, [10, 43, 18, 22, 49, 2, 26], ⟨136, true, (4211/25000)⟩⟩, ⟨.polynomial 50, [12, 31, 21, 17, 51, 36, 26], ⟨49, true, (32593/125000)⟩⟩, ⟨.polynomial 17, [13, 33, 4, 50, 54, 36, 14], ⟨257, true, (7833/62500)⟩⟩]
def state34 : List Endpoint := [⟨257, true, (7833/62500)⟩, ⟨49, true, (32593/125000)⟩, ⟨136, true, (4211/25000)⟩, ⟨569, true, (73543/250000)⟩, ⟨289, true, (358509/1000000)⟩, ⟨124, true, (538761/1000000)⟩, ⟨237, true, (351257/1000000)⟩, ⟨367, true, (165257/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 44, [18, 34, 40, 51, 13, 37, 15], ⟨357, true, (131389/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [31, 49, 53, 55, 52, 1, 0], ⟨567, true, (54087/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [10, 9, 46, 50, 57, 15, 22], ⟨16, true, (26139/200000)⟩⟩]
def state35 : List Endpoint := [⟨16, true, (26139/200000)⟩, ⟨567, true, (54087/500000)⟩, ⟨357, true, (131389/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-318879/1000000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-32593/125000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-279/1000),[])]
def factor5 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-318879/1000000),[])]
def factor6 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-358509/1000000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor11 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-1/5),[])]
def factor12 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-73543/250000),[])]
def factor15 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-26139/200000),[])]
def factor16 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-4211/25000),[])]
def factor17 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-351257/1000000),[])]
def factor19 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-132879/1000000),[])]
def factor21 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-131389/1000000),[])]
def factor22 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-54087/500000),[])]
def factor25 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2]),(-1,[4])]
def factor30 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[3]), (-1,[0]), ((-21/250),[])]
def factor37 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation38
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation38
def factor38 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation39
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation39
def factor39 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation40
def terms : SignedPoly := earSupportTerms (3,8,4,5,1) true (323761/250000)
end CoordinateRelation40
def factor40 : Polynomial := [((220/251),[2, 11]), ((-26264011/62750000),[5, 10]), ((26264011/62750000),[2, 5]), ((-323761/250000),[4, 11]), ((323761/250000),[10]), ((-323761/250000),[2])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state35, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨13, true, (318879/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((318879/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (32593/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((32593/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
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
  · have he := hb (⟨15, true, (318879/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((318879/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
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
  · have he := hb (⟨289, true, (358509/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((358509/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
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
  · have he := hb (⟨134, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (1/5)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((1/5):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (73543/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((73543/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (26139/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((26139/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (4211/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((4211/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (351257/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((351257/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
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
  · have he := hb (⟨17, true, (132879/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((132879/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (131389/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((131389/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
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
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (54087/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((54087/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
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
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have he := p.projected_budgets.2.t5
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_bounds.overlap_rational.1
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation39.terms (by simpa [CoordinateRelation39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation39.terms) hs (by decide +kernel) hr
    unfold factor39
    norm_num [CoordinateRelation39.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 3 8 4 5 1 true (3049/10000) (3049/10000) (2641/5000) (323761/250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨458, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,1) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨145, true, (279/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation40.terms) hs (by decide +kernel) hr
    have hU := hb (⟨135, false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (3,1,8)) :=
      Bracket.read_sound (b := (3,1,8)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (3,1,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor40
    norm_num [CoordinateRelation40.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]

def terminalBox : Box := [((429039/1000000),(10849/25000)), ((47649/250000),(19797/100000)), ((104189/125000),(420443/500000)), ((459597/1000000),(71909/100000)), ((47259/62500),(420443/500000)), ((367167/500000),(429233/500000)), ((152843/500000),(14489/31250)), ((134607/1000000),(28399/125000)), ((155089/500000),(33863/62500)), ((699389/1000000),(865741/1000000)), ((31971/40000),1), ((134607/1000000),(445157/1000000)), ((47649/250000),(433269/1000000)), ((936563/1000000),1)]

def box0 : Box := [((370523/1000000),(512683/1000000)), ((45951/250000),(48971/125000)), ((630231/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((367167/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(370523/1000000)⟩, ⟨0,1,false,(48971/125000)⟩, ⟨0,2,true,(76029/125000)⟩, ⟨1,1,true,(45951/250000)⟩, ⟨1,5,true,(151977/250000)⟩, ⟨2,0,false,(512683/1000000)⟩, ⟨2,2,true,(630231/1000000)⟩, ⟨2,5,true,(367167/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((370523/1000000),(512683/1000000)), ((45951/250000),(48971/125000)), ((630231/1000000),(220/251)), ((23343/55000),(220/251)), ((630231/1000000),(220/251)), ((367167/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((542313/1000000),1), ((134259/1000000),(31657/55000)), ((45951/250000),(433269/1000000)), ((155507/200000),1)]
def cutGroup1 : List Cut := [⟨3,13,true,(637923/1000000)⟩, ⟨4,4,true,(566731/1000000)⟩, ⟨4,12,false,(433269/1000000)⟩, ⟨4,13,true,(155507/200000)⟩, ⟨5,4,true,(630231/1000000)⟩, ⟨6,12,true,(45951/250000)⟩, ⟨7,11,true,(134259/1000000)⟩, ⟨8,10,true,(542313/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((370523/1000000),(512683/1000000)), ((45951/250000),(48971/125000)), ((630231/1000000),(874703/1000000)), ((23343/55000),(71909/100000)), ((630231/1000000),(220/251)), ((367167/500000),(865741/1000000)), ((31/251),(220/251)), ((134607/1000000),(14383/25000)), ((31/251),(220/251)), ((31/251),(220/251)), ((31719/40000),1), ((134259/1000000),(31657/55000)), ((45951/250000),(433269/1000000)), ((896149/1000000),1)]
def cutGroup2 : List Cut := [⟨9,2,false,(874703/1000000)⟩, ⟨9,10,true,(31719/40000)⟩, ⟨10,3,false,(71909/100000)⟩, ⟨11,13,true,(800057/1000000)⟩, ⟨12,5,false,(865741/1000000)⟩, ⟨12,13,true,(896149/1000000)⟩, ⟨13,7,true,(134607/1000000)⟩, ⟨14,7,false,(14383/25000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((370523/1000000),(512683/1000000)), ((45951/250000),(48971/125000)), ((630231/1000000),(874703/1000000)), ((23343/55000),(71909/100000)), ((630231/1000000),(220/251)), ((367167/500000),(865741/1000000)), ((69201/250000),(544141/1000000)), ((134607/1000000),(411963/1000000)), ((67081/250000),(148973/200000)), ((101681/200000),(865741/1000000)), ((31719/40000),1), ((134259/1000000),(31657/55000)), ((45951/250000),(433269/1000000)), ((896149/1000000),1)]
def cutGroup3 : List Cut := [⟨15,6,true,(131957/500000)⟩, ⟨16,6,false,(544141/1000000)⟩, ⟨16,7,false,(411963/1000000)⟩, ⟨17,6,true,(69201/250000)⟩, ⟨18,9,true,(101681/200000)⟩, ⟨19,9,false,(865741/1000000)⟩, ⟨20,8,true,(67081/250000)⟩, ⟨21,8,false,(148973/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((370523/1000000),(512683/1000000)), ((45951/250000),(48971/125000)), ((330251/500000),(874703/1000000)), ((23343/55000),(71909/100000)), ((630231/1000000),(220/251)), ((367167/500000),(865741/1000000)), ((152843/500000),(544141/1000000)), ((134607/1000000),(411963/1000000)), ((155089/500000),(33863/62500)), ((699389/1000000),(865741/1000000)), ((31719/40000),1), ((134259/1000000),(31657/55000)), ((45951/250000),(433269/1000000)), ((896149/1000000),1)]
def cutGroup4 : List Cut := [⟨22,8,true,(69201/250000)⟩, ⟨23,6,true,(152843/500000)⟩, ⟨24,8,false,(699933/1000000)⟩, ⟨25,8,true,(155089/500000)⟩, ⟨26,9,true,(610413/1000000)⟩, ⟨27,8,false,(33863/62500)⟩, ⟨27,9,true,(699389/1000000)⟩, ⟨28,2,true,(330251/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((370523/1000000),(512683/1000000)), ((45951/250000),(48971/125000)), ((330251/500000),(420443/500000)), ((23343/55000),(71909/100000)), ((630231/1000000),(420443/500000)), ((367167/500000),(429233/500000)), ((152843/500000),(14489/31250)), ((134607/1000000),(28399/125000)), ((155089/500000),(33863/62500)), ((699389/1000000),(865741/1000000)), ((31719/40000),1), ((134607/1000000),(445157/1000000)), ((45951/250000),(433269/1000000)), ((896149/1000000),1)]
def cutGroup5 : List Cut := [⟨28,6,false,(14489/31250)⟩, ⟨28,7,false,(28399/125000)⟩, ⟨29,4,false,(874703/1000000)⟩, ⟨30,11,true,(134607/1000000)⟩, ⟨31,2,false,(420443/500000)⟩, ⟨31,11,false,(445157/1000000)⟩, ⟨32,4,false,(420443/500000)⟩, ⟨33,5,false,(429233/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((370523/1000000),(10849/25000)), ((47649/250000),(48971/125000)), ((47259/62500),(420443/500000)), ((459597/1000000),(71909/100000)), ((47259/62500),(420443/500000)), ((367167/500000),(429233/500000)), ((152843/500000),(14489/31250)), ((134607/1000000),(28399/125000)), ((155089/500000),(33863/62500)), ((699389/1000000),(865741/1000000)), ((31719/40000),1), ((134607/1000000),(445157/1000000)), ((47649/250000),(433269/1000000)), ((936563/1000000),1)]
def cutGroup6 : List Cut := [⟨34,12,true,(47649/250000)⟩, ⟨35,1,true,(47649/250000)⟩, ⟨36,3,true,(454523/1000000)⟩, ⟨37,3,true,(459597/1000000)⟩, ⟨38,0,false,(10849/25000)⟩, ⟨38,4,true,(47259/62500)⟩, ⟨38,13,true,(936563/1000000)⟩, ⟨39,2,true,(47259/62500)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨40,10,true,(31971/40000)⟩, ⟨0,0,true,(429039/1000000)⟩, ⟨0,1,false,(19797/100000)⟩, ⟨0,2,true,(104189/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state35, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state35, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor1.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor1 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : False := by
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
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  exact coordinate_false p hs hstate35

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmpmp
