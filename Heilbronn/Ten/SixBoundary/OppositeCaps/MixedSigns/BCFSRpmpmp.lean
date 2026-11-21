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

/-! The scalar contradiction of the BC/FS route rpmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmpmp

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (7,4,2) false, Bracket.fact (7,4,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (6,8,0) true, Bracket.fact (4,6,1) false, Bracket.fact (4,6,9) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,1) false, Bracket.fact (6,9,3) false, Bracket.fact (7,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (6,0,9) false, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) false, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) false :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (4,6,9) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (6,0,9) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨2, .central false, .hull 4, .hull 6, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨0, .hull 4, .central false, .hull 2, false, false⟩, ⟨6, .hull 6, .central false, .hull 4, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,4,2) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (6,8,0) true) :: (Bracket.fact (4,6,1) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨0, .hull 3, .central false, .hull 2, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central true, .hull 3, .hull 4, false, false⟩]) ht8 (by rfl)
  let tb20 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,2) false) :: tb16
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2908323117/3465055000))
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
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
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
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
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
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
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
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (105001787101/607420000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-105001787101/607420000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,3) 6
def clause : Clause := [[(1,[23]), (-1,[26]), (-1,[236]), (-1,[36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,4,8,9⟩
def clause : Clause := [[(1,[24, 289]), (-1,[28, 249]), (-1,[29, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,2,1,7⟩
def clause : Clause := [[(-1,[23, 137]), (-1,[13, 237]), (1,[37, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (-1,[269, 479]), (1,[279, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 3 2 4 6 7
def clause : Clause := [[(-1,[246, 37]), (1,[467, 23]), (-1,[267, 34]), (-1,[247, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (-1,[124, 36]), (1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 9 0 4 5 7
def clause : Clause := [[(-1,[45, 279]), (-1,[457, 29]), (-1,[57, 249]), (1,[47, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 6 0 2 4 1
def clause : Clause := [[(1,[24, 136]), (-1,[124, 36]), (-1,[14, 236]), (-1,[12, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 7 0 2 4 1
def clause : Clause := [[(-1,[24, 137]), (1,[124, 37]), (-1,[14, 237]), (-1,[12, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 5 1 0 2 4 9
def clause : Clause := [[(-1,[24, 159]), (-1,[249, 15]), (1,[49, 125]), (-1,[29, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 5 1 0 2 8 9
def clause : Clause := [[(-1,[28, 159]), (-1,[289, 15]), (1,[89, 125]), (-1,[29, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 8 0 2 4 9
def clause : Clause := [[(1,[24, 689]), (-1,[249, 68]), (-1,[49, 268]), (-1,[29, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def terms : SignedPoly := [(1,[(2,3,4)]),(-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [((249/1000),[]), (-1,[(2,3,8)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 0 3 2 4 1 9
def clause : Clause := [[(1,[124, 39]), (-1,[149, 23]), (-1,[129, 34]), (-1,[249, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 0 3 2 6 8 9
def clause : Clause := [[(-1,[268, 39]), (1,[689, 23]), (-1,[289, 36]), (-1,[269, 38])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (1,[136, 24]), (-1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 2 4 0 3 1 7
def clause : Clause := [[(-1,[13, 247]), (-1,[137, 24]), (-1,[17, 234]), (1,[37, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 8 9 0 2 4 1
def clause : Clause := [[(-1,[24, 189]), (1,[124, 89]), (-1,[14, 289]), (-1,[12, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,3,4,8)
def clause : Clause := [[(-1,[234]), (1,[248]), (1,[238]), (-1,[348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨3,0,1,6,8⟩
def clause : Clause := [[(-1,[13, 368]), (-1,[36, 138]), (1,[38, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨1,2,3,7,9⟩
def clause : Clause := [[(-1,[123, 179]), (1,[127, 139]), (-1,[129, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 2 4 0 3 1 9
def clause : Clause := [[(-1,[13, 249]), (-1,[139, 24]), (-1,[19, 234]), (1,[39, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (-1,[167, 234]), (1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,2,4,1)
def clause : Clause := [[(-1,[24]), (-1,[14]), (1,[12]), (1,[124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨2,3,4,6,7⟩
def clause : Clause := [[(-1,[234, 267]), (1,[236, 247]), (-1,[237, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,2,3,6)
def clause : Clause := [[(1,[23]), (-1,[36]), (-1,[26]), (-1,[236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 7 9 0 4 1 6
def clause : Clause := [[(-1,[14, 679]), (1,[146, 79]), (-1,[16, 479]), (-1,[46, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    signed_clause hs C36.terms (by simpa [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.1) (by decide +kernel),
    signed_clause hs C37.terms (by simpa [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C38.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 1) (by decide) hO
      change sarea (W 2) (W 3) (W 8) < 249/1000 at hcap
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [15, 67, 63], ⟨236, false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [7, 48, 44], ⟨146, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [8, 44, 28], ⟨247, false, (138099/200000)⟩⟩, ⟨.polynomial 3, [8, 50, 41], ⟨469, false, (138099/200000)⟩⟩, ⟨.polynomial 4, [73, 63, 72, 68, 17], ⟨13, true, (170017/1000000)⟩⟩, ⟨.polynomial 5, [74, 53, 73, 58, 13], ⟨24, true, (153241/500000)⟩⟩, ⟨.polynomial 5, [75, 54, 74, 59, 20], ⟨123, true, (9161/31250)⟩⟩, ⟨.polynomial 6, [1, 48, 75, 51, 13], ⟨29, true, (21231/200000)⟩⟩]
def state0 : List Endpoint := [⟨29, true, (21231/200000)⟩, ⟨123, true, (9161/31250)⟩, ⟨24, true, (153241/500000)⟩, ⟨13, true, (170017/1000000)⟩, ⟨469, false, (138099/200000)⟩, ⟨247, false, (138099/200000)⟩, ⟨146, false, (138099/200000)⟩, ⟨236, false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [74, 52, 0, 53, 22], ⟨289, true, (11797/40000)⟩⟩, ⟨.polynomial 8, [2, 54, 59, 57, 11], ⟨234, true, (109379/1000000)⟩⟩, ⟨.polynomial 9, [58, 50, 57, 52, 7], ⟨126, true, (105997/1000000)⟩⟩, ⟨.polynomial 10, [58, 48, 55, 51, 8], ⟨269, true, (105997/1000000)⟩⟩, ⟨.polynomial 11, [81, 44, 7, 63, 20], ⟨37, true, (55593/500000)⟩⟩, ⟨.polynomial 12, [3, 39, 59, 48, 19], ⟨347, true, (146703/1000000)⟩⟩, ⟨.polynomial 13, [59, 41, 58, 42, 21], ⟨489, true, (106073/1000000)⟩⟩, ⟨.polynomial 14, [61, 40, 59, 41, 21], ⟨479, true, (103239/1000000)⟩⟩]
def state1 : List Endpoint := [⟨479, true, (103239/1000000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨347, true, (146703/1000000)⟩, ⟨37, true, (55593/500000)⟩, ⟨269, true, (105997/1000000)⟩, ⟨126, true, (105997/1000000)⟩, ⟨234, true, (109379/1000000)⟩, ⟨289, true, (11797/40000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [84, 41, 71, 64, 28], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 16, [61, 38, 0, 44, 20], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 17, [62, 34, 6, 2, 14], ⟨279, true, (2733/25000)⟩⟩, ⟨.polynomial 18, [66, 6, 59, 84, 65, 82, 34], ⟨467, true, (4301/31250)⟩⟩, ⟨.polynomial 19, [10, 77, 55, 87, 68, 83, 28], ⟨46, true, (17301/100000)⟩⟩, ⟨.polynomial 20, [82, 2, 50, 13, 79, 65, 24], ⟨47, true, (122151/1000000)⟩⟩, ⟨.polynomial 21, [70, 85, 82, 74, 90, 56, 36], ⟨136, true, (71839/500000)⟩⟩, ⟨.polynomial 22, [17, 55, 83, 74, 91, 9, 29], ⟨37, true, (68447/500000)⟩⟩]
def state2 : List Endpoint := [⟨37, true, (68447/500000)⟩, ⟨136, true, (71839/500000)⟩, ⟨47, true, (122151/1000000)⟩, ⟨46, true, (17301/100000)⟩, ⟨467, true, (4301/31250)⟩, ⟨279, true, (2733/25000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [88, 50, 82, 59, 0, 54, 36], ⟨357, true, (127291/1000000)⟩⟩, ⟨.polynomial 24, [65, 7, 41, 73, 13, 51, 23], ⟨279, true, (120909/1000000)⟩⟩, ⟨.polynomial 25, [20, 47, 70, 85, 18, 56, 30], ⟨49, true, (28027/100000)⟩⟩, ⟨.polynomial 26, [93, 48, 18, 86, 19, 49, 31], ⟨89, true, (37703/250000)⟩⟩, ⟨.polynomial 27, [22, 51, 76, 86, 96, 57, 40], ⟨257, true, (135053/1000000)⟩⟩, ⟨.polynomial 28, [73, 83, 2, 68, 21, 53, 43], ⟨689, true, (72811/500000)⟩⟩, ⟨.polynomial 29, [78, 46, 56, 18, 76, 49, 26], ⟨127, true, (5813/40000)⟩⟩, ⟨.polynomial 30, [98, 10, 78], ⟨24, true, (35901/100000)⟩⟩]
def state3 : List Endpoint := [⟨24, true, (35901/100000)⟩, ⟨127, true, (5813/40000)⟩, ⟨689, true, (72811/500000)⟩, ⟨257, true, (135053/1000000)⟩, ⟨89, true, (37703/250000)⟩, ⟨49, true, (28027/100000)⟩, ⟨279, true, (120909/1000000)⟩, ⟨357, true, (127291/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨24, true, (35901/100000)⟩, ⟨127, true, (5813/40000)⟩, ⟨689, true, (72811/500000)⟩, ⟨257, true, (135053/1000000)⟩, ⟨89, true, (37703/250000)⟩, ⟨279, true, (120909/1000000)⟩, ⟨357, true, (127291/1000000)⟩, ⟨136, true, (71839/500000)⟩, ⟨47, true, (122151/1000000)⟩, ⟨46, true, (17301/100000)⟩, ⟨467, true, (4301/31250)⟩, ⟨149, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨489, true, (106073/1000000)⟩, ⟨269, true, (105997/1000000)⟩, ⟨126, true, (105997/1000000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 14, 15, 17, 20, 21, 31, 32, 33, 35, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 52, 53, 55, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 71, 72, 76, 79, 80, 81, 82, 84, 87, 88, 90, 91, 93, 94, 95, 96, 99, 100, 101] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [8, 55, 36], ⟨14, true, (308151/1000000)⟩⟩, ⟨.polynomial 32, [22, 2, 37], ⟨247, false, (63817/100000)⟩⟩, ⟨.polynomial 33, [51, 49, 12], ⟨247, true, (20227/62500)⟩⟩, ⟨.polynomial 34, [6, 8, 36], ⟨259, true, (174481/500000)⟩⟩, ⟨.polynomial 35, [50, 18, 6], ⟨289, true, (344619/1000000)⟩⟩, ⟨.polynomial 36, [69], ⟨234, true, (279/1000)⟩⟩, ⟨.polynomial 37, [63], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 38, [], ⟨238, false, (249/1000)⟩⟩]
def state4 : List Endpoint := [⟨238, false, (249/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨289, true, (344619/1000000)⟩, ⟨259, true, (174481/500000)⟩, ⟨247, true, (20227/62500)⟩, ⟨247, false, (63817/100000)⟩, ⟨14, true, (308151/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [38, 62, 69, 71, 67, 60, 54], ⟨456, true, (27891/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [39, 63, 70, 72, 9, 60, 54], ⟨146, true, (207947/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [40, 64, 71, 73, 67, 14, 17], ⟨567, true, (109381/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [41, 65, 72, 74, 16, 7, 53], ⟨689, true, (159397/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [38, 48, 68, 69, 22, 3, 2], ⟨467, true, (5723/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [35, 3, 29, 63, 62, 25], ⟨469, true, (339669/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [36, 51, 16, 12, 63, 26], ⟨479, true, (109717/1000000)⟩⟩]
def state5 : List Endpoint := [⟨479, true, (109717/1000000)⟩, ⟨469, true, (339669/1000000)⟩, ⟨467, true, (5723/31250)⟩, ⟨689, true, (159397/1000000)⟩, ⟨567, true, (109381/1000000)⟩, ⟨146, true, (207947/500000)⟩, ⟨456, true, (27891/200000)⟩, ⟨12, false, (249/1000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [37, 52, 17, 13, 12, 53, 50], ⟨579, true, (60079/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [15, 3, 64, 66, 80, 16, 72], ⟨16, true, (124353/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [16, 4, 65, 67, 68, 19], ⟨126, true, (61157/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [17, 5, 66, 68, 67, 24], ⟨269, true, (29689/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [40, 5, 0, 69, 41, 31], ⟨146, false, (65437/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [41, 6, 1, 70, 41], ⟨469, false, (664739/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [0, 52, 6, 8, 21, 4, 76], ⟨17, true, (5131/40000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [1, 53, 7, 9, 73, 4, 35], ⟨127, true, (4621/25000)⟩⟩]
def state6 : List Endpoint := [⟨127, true, (4621/25000)⟩, ⟨17, true, (5131/40000)⟩, ⟨469, false, (664739/1000000)⟩, ⟨146, false, (65437/100000)⟩, ⟨269, true, (29689/250000)⟩, ⟨126, true, (61157/500000)⟩, ⟨16, true, (124353/1000000)⟩, ⟨579, true, (60079/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 40, [32, 1, 60], ⟨14, true, (171713/500000)⟩⟩, ⟨.polynomial 41, [81, 2, 60], ⟨15, true, (12571/40000)⟩⟩, ⟨.polynomial 42, [79, 7, 33], ⟨123, true, (22437/62500)⟩⟩, ⟨.polynomial 2, [48, 3, 63], ⟨247, false, (119731/200000)⟩⟩, ⟨.polynomial 43, [77, 75, 14], ⟨247, true, (23071/62500)⟩⟩, ⟨.polynomial 44, [75, 9, 16], ⟨289, true, (371153/1000000)⟩⟩, ⟨.polynomial 45, [18, 13, 60], ⟨569, true, (322539/1000000)⟩⟩, ⟨.polynomial 6, [31, 43, 94, 79, 52], ⟨29, true, (113449/1000000)⟩⟩]
def state7 : List Endpoint := [⟨29, true, (113449/1000000)⟩, ⟨569, true, (322539/1000000)⟩, ⟨289, true, (371153/1000000)⟩, ⟨247, true, (23071/62500)⟩, ⟨247, false, (119731/200000)⟩, ⟨123, true, (22437/62500)⟩, ⟨15, true, (12571/40000)⟩, ⟨14, true, (171713/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨29, true, (113449/1000000)⟩, ⟨569, true, (322539/1000000)⟩, ⟨289, true, (371153/1000000)⟩, ⟨247, true, (23071/62500)⟩, ⟨247, false, (119731/200000)⟩, ⟨123, true, (22437/62500)⟩, ⟨15, true, (12571/40000)⟩, ⟨14, true, (171713/500000)⟩, ⟨127, true, (4621/25000)⟩, ⟨17, true, (5131/40000)⟩, ⟨146, false, (65437/100000)⟩, ⟨16, true, (124353/1000000)⟩, ⟨467, true, (5723/31250)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨24, true, (35901/100000)⟩, ⟨279, true, (120909/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 18, 23, 24, 25, 26, 32, 37, 43, 45, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 84, 85, 86, 88, 90, 91, 92, 93, 94, 95, 96] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 9, [52, 49, 51, 8, 4], ⟨126, true, (68263/500000)⟩⟩, ⟨.polynomial 10, [52, 19, 51, 50, 5], ⟨269, true, (63297/500000)⟩⟩, ⟨.polynomial 46, [65, 49, 17, 18, 30], ⟨34, true, (148679/500000)⟩⟩, ⟨.polynomial 47, [8, 49, 56, 50, 32], ⟨138, true, (110391/1000000)⟩⟩, ⟨.polynomial 12, [20, 43, 7, 51, 30], ⟨347, true, (208347/1000000)⟩⟩, ⟨.polynomial 48, [21, 25, 55, 51, 27], ⟨248, true, (28039/250000)⟩⟩, ⟨.polynomial 13, [0, 46, 56, 47, 33], ⟨489, true, (21731/200000)⟩⟩, ⟨.polynomial 14, [10, 26, 57, 46, 33], ⟨479, true, (11479/100000)⟩⟩]
def state8 : List Endpoint := [⟨479, true, (11479/100000)⟩, ⟨489, true, (21731/200000)⟩, ⟨248, true, (28039/250000)⟩, ⟨347, true, (208347/1000000)⟩, ⟨138, true, (110391/1000000)⟩, ⟨34, true, (148679/500000)⟩, ⟨269, true, (63297/500000)⟩, ⟨126, true, (68263/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 15, [70, 27, 63, 60, 39], ⟨129, true, (97783/1000000)⟩⟩, ⟨.polynomial 16, [59, 46, 0, 49, 33], ⟨149, true, (97791/1000000)⟩⟩, ⟨.polynomial 49, [0, 73, 1, 7, 60, 25, 36], ⟨39, true, (285211/1000000)⟩⟩, ⟨.polynomial 50, [59, 0, 13, 70, 9, 69, 44], ⟨689, true, (84003/500000)⟩⟩, ⟨.polynomial 19, [28, 23, 59, 73, 64, 71, 40], ⟨46, true, (105083/500000)⟩⟩, ⟨.polynomial 51, [28, 64, 24, 29, 72, 65, 45], ⟨136, true, (7257/40000)⟩⟩, ⟨.polynomial 52, [29, 17, 59, 31, 23, 30, 40], ⟨37, true, (7857/40000)⟩⟩, ⟨.polynomial 20, [72, 33, 57, 15, 71, 65, 39], ⟨47, true, (5021/40000)⟩⟩]
def state9 : List Endpoint := [⟨47, true, (5021/40000)⟩, ⟨37, true, (7857/40000)⟩, ⟨136, true, (7257/40000)⟩, ⟨46, true, (105083/500000)⟩, ⟨689, true, (84003/500000)⟩, ⟨39, true, (285211/1000000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨129, true, (97783/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 23, [76, 55, 72, 63, 1, 59, 47], ⟨357, true, (27411/200000)⟩⟩, ⟨.polynomial 24, [66, 7, 51, 69, 15, 56, 27], ⟨279, true, (65261/500000)⟩⟩, ⟨.polynomial 27, [35, 56, 70, 74, 80, 60, 49], ⟨257, true, (141541/1000000)⟩⟩, ⟨.polynomial 53, [36, 54, 26, 21, 81, 12, 45], ⟨89, true, (39009/200000)⟩⟩, ⟨.polynomial 30, [81, 7, 71], ⟨24, true, (198083/500000)⟩⟩, ⟨.polynomial 31, [5, 30, 60], ⟨14, true, (867/2500)⟩⟩, ⟨.polynomial 54, [38, 36, 68], ⟨248, true, (123/1000)⟩⟩, ⟨.polynomial 55, [77, 22, 9], ⟨123, true, (410951/1000000)⟩⟩]
def state10 : List Endpoint := [⟨123, true, (410951/1000000)⟩, ⟨248, true, (123/1000)⟩, ⟨14, true, (867/2500)⟩, ⟨24, true, (198083/500000)⟩, ⟨89, true, (39009/200000)⟩, ⟨257, true, (141541/1000000)⟩, ⟨279, true, (65261/500000)⟩, ⟨357, true, (27411/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 32, [50, 27, 63], ⟨127, false, (414359/1000000)⟩⟩, ⟨.polynomial 35, [73, 23, 13], ⟨289, true, (969/2500)⟩⟩, ⟨.polynomial 56, [38, 18, 60], ⟨469, true, (195463/500000)⟩⟩, ⟨.polynomial 37, [33], ⟨13, true, (12571/40000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [61, 82, 87, 89, 6, 80, 75], ⟨146, true, (437957/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [62, 83, 88, 90, 13, 32, 24], ⟨467, true, (19557/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [63, 84, 89, 91, 86, 11, 13], ⟨567, true, (112869/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [64, 85, 90, 92, 40, 39, 76], ⟨167, true, (30069/250000)⟩⟩]
def state11 : List Endpoint := [⟨167, true, (30069/250000)⟩, ⟨567, true, (112869/1000000)⟩, ⟨467, true, (19557/100000)⟩, ⟨146, true, (437957/1000000)⟩, ⟨13, true, (12571/40000)⟩, ⟨469, true, (195463/500000)⟩, ⟨289, true, (969/2500)⟩, ⟨127, false, (414359/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [65, 86, 91, 93, 12, 6, 76], ⟨689, true, (178111/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [59, 4, 32, 84, 86, 79, 29], ⟨368, true, (18969/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [60, 73, 42, 37, 84, 24], ⟨479, true, (114821/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [39, 5, 84, 86, 97, 13, 44], ⟨16, true, (137907/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [40, 6, 85, 87, 86, 18], ⟨269, true, (16011/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,1, true⟩, [41, 7, 86, 88, 65, 84, 82], ⟨136, false, (187277/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [63, 11, 1, 89, 64, 28], ⟨146, false, (64503/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [64, 12, 2, 90, 64], ⟨469, false, (655407/1000000)⟩⟩]
def state12 : List Endpoint := [⟨469, false, (655407/1000000)⟩, ⟨146, false, (64503/100000)⟩, ⟨136, false, (187277/500000)⟩, ⟨269, true, (16011/125000)⟩, ⟨16, true, (137907/1000000)⟩, ⟨479, true, (114821/1000000)⟩, ⟨368, true, (18969/200000)⟩, ⟨689, true, (178111/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨469, false, (655407/1000000)⟩, ⟨146, false, (64503/100000)⟩, ⟨136, false, (187277/500000)⟩, ⟨269, true, (16011/125000)⟩, ⟨16, true, (137907/1000000)⟩, ⟨479, true, (114821/1000000)⟩, ⟨368, true, (18969/200000)⟩, ⟨689, true, (178111/1000000)⟩, ⟨167, true, (30069/250000)⟩, ⟨567, true, (112869/1000000)⟩, ⟨467, true, (19557/100000)⟩, ⟨13, true, (12571/40000)⟩, ⟨127, false, (414359/1000000)⟩, ⟨123, true, (410951/1000000)⟩, ⟨248, true, (123/1000)⟩, ⟨14, true, (867/2500)⟩, ⟨24, true, (198083/500000)⟩, ⟨279, true, (65261/500000)⟩, ⟨47, true, (5021/40000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨129, true, (97783/1000000)⟩, ⟨138, true, (110391/1000000)⟩, ⟨126, true, (68263/500000)⟩, ⟨569, true, (322539/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 17, 18, 19, 22, 24, 30, 31, 36, 39, 41, 53, 54, 56, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 101, 102, 103] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 8, 10, 44, 45, 42, 23], ⟨579, true, (63047/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 40, 6, 11, 16, 5, 61], ⟨17, true, (1711/12500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [2, 41, 7, 12, 59, 24, 22], ⟨127, true, (189171/1000000)⟩⟩, ⟨.polynomial 40, [21, 1, 47], ⟨14, true, (71081/200000)⟩⟩, ⟨.polynomial 41, [65, 2, 47], ⟨15, true, (1009/3125)⟩⟩, ⟨.polynomial 2, [36, 2, 49], ⟨247, false, (148581/250000)⟩⟩, ⟨.polynomial 43, [62, 60, 16], ⟨247, true, (38157/100000)⟩⟩, ⟨.polynomial 44, [60, 10, 14], ⟨289, true, (399199/1000000)⟩⟩]
def state13 : List Endpoint := [⟨289, true, (399199/1000000)⟩, ⟨247, true, (38157/100000)⟩, ⟨247, false, (148581/250000)⟩, ⟨15, true, (1009/3125)⟩, ⟨14, true, (71081/200000)⟩, ⟨127, true, (189171/1000000)⟩, ⟨17, true, (1711/12500)⟩, ⟨579, true, (63047/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 45, [17, 7, 47], ⟨569, true, (331963/1000000)⟩⟩, ⟨.polynomial 6, [25, 29, 74, 64, 40], ⟨29, true, (117833/1000000)⟩⟩, ⟨.polynomial 9, [67, 64, 66, 7, 4], ⟨126, true, (69099/500000)⟩⟩, ⟨.polynomial 10, [67, 28, 66, 65, 5], ⟨269, true, (129021/1000000)⟩⟩, ⟨.polynomial 46, [78, 64, 23, 38, 45], ⟨34, true, (31227/100000)⟩⟩, ⟨.polynomial 57, [24, 19, 76, 34, 15], ⟨38, true, (10699/100000)⟩⟩, ⟨.polynomial 47, [27, 65, 72, 66, 48], ⟨138, true, (7357/62500)⟩⟩, ⟨.polynomial 12, [41, 59, 8, 67, 46], ⟨347, true, (214367/1000000)⟩⟩]
def state14 : List Endpoint := [⟨347, true, (214367/1000000)⟩, ⟨138, true, (7357/62500)⟩, ⟨38, true, (10699/100000)⟩, ⟨34, true, (31227/100000)⟩, ⟨269, true, (129021/1000000)⟩, ⟨126, true, (69099/500000)⟩, ⟨29, true, (117833/1000000)⟩, ⟨569, true, (331963/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 13, [30, 61, 71, 62, 48], ⟨489, true, (110117/1000000)⟩⟩, ⟨.polynomial 14, [10, 36, 72, 61, 48], ⟨479, true, (7263/62500)⟩⟩, ⟨.polynomial 15, [83, 37, 78, 75, 54], ⟨129, true, (1528/15625)⟩⟩, ⟨.polynomial 58, [32, 60, 0, 69, 31], ⟨139, true, (114183/1000000)⟩⟩, ⟨.polynomial 16, [75, 62, 1, 65, 49], ⟨149, true, (1528/15625)⟩⟩, ⟨.polynomial 49, [0, 87, 2, 8, 76, 32, 52], ⟨39, true, (314809/1000000)⟩⟩, ⟨.polynomial 50, [75, 0, 14, 85, 10, 8, 60], ⟨689, true, (185061/1000000)⟩⟩, ⟨.polynomial 19, [49, 27, 75, 87, 80, 86, 56], ⟨46, true, (43179/200000)⟩⟩]
def state15 : List Endpoint := [⟨46, true, (43179/200000)⟩, ⟨689, true, (185061/1000000)⟩, ⟨39, true, (314809/1000000)⟩, ⟨149, true, (1528/15625)⟩, ⟨139, true, (114183/1000000)⟩, ⟨129, true, (1528/15625)⟩, ⟨479, true, (7263/62500)⟩, ⟨489, true, (110117/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 51, [35, 80, 28, 50, 87, 81, 61], ⟨136, true, (9583/50000)⟩⟩, ⟨.polynomial 59, [36, 80, 5, 41, 85, 51, 56], ⟨39, true, (82513/250000)⟩⟩, ⟨.polynomial 60, [1, 19, 34, 52, 76, 82, 57], ⟨367, true, (131589/1000000)⟩⟩, ⟨.polynomial 20, [89, 44, 74, 17, 88, 82, 56], ⟨47, true, (64059/500000)⟩⟩, ⟨.polynomial 24, [82, 7, 67, 85, 16, 72, 29], ⟨279, true, (66381/500000)⟩⟩, ⟨.polynomial 61, [45, 28, 84, 90, 19, 76, 64], ⟨257, true, (14947/100000)⟩⟩, ⟨.polynomial 62, [56, 73, 82, 0, 43, 77, 61], ⟨357, true, (145583/1000000)⟩⟩, ⟨.polynomial 53, [47, 71, 27, 23, 96, 14, 62], ⟨89, true, (53897/250000)⟩⟩]
def state16 : List Endpoint := [⟨89, true, (53897/250000)⟩, ⟨357, true, (145583/1000000)⟩, ⟨257, true, (14947/100000)⟩, ⟨279, true, (66381/500000)⟩, ⟨47, true, (64059/500000)⟩, ⟨367, true, (131589/1000000)⟩, ⟨39, true, (82513/250000)⟩, ⟨136, true, (9583/50000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨89, true, (53897/250000)⟩, ⟨357, true, (145583/1000000)⟩, ⟨257, true, (14947/100000)⟩, ⟨279, true, (66381/500000)⟩, ⟨47, true, (64059/500000)⟩, ⟨367, true, (131589/1000000)⟩, ⟨39, true, (82513/250000)⟩, ⟨136, true, (9583/50000)⟩, ⟨46, true, (43179/200000)⟩, ⟨689, true, (185061/1000000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨479, true, (7263/62500)⟩, ⟨347, true, (214367/1000000)⟩, ⟨138, true, (7357/62500)⟩, ⟨269, true, (129021/1000000)⟩, ⟨126, true, (69099/500000)⟩, ⟨569, true, (331963/1000000)⟩, ⟨247, true, (38157/100000)⟩, ⟨247, false, (148581/250000)⟩, ⟨15, true, (1009/3125)⟩, ⟨127, true, (189171/1000000)⟩, ⟨17, true, (1711/12500)⟩, ⟨467, true, (19557/100000)⟩, ⟨24, true, (198083/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 16, 17, 20, 21, 23, 25, 26, 27, 29, 30, 42, 48, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 63, [24, 25, 32], ⟨14, false, (729329/1000000)⟩⟩, ⟨.polynomial 30, [63, 9, 55], ⟨24, true, (80379/200000)⟩⟩, ⟨.polynomial 31, [6, 24, 44], ⟨14, true, (178999/500000)⟩⟩, ⟨.polynomial 64, [60, 55, 8], ⟨237, true, (317589/1000000)⟩⟩, ⟨.polynomial 32, [36, 22, 46], ⟨127, false, (16077/40000)⟩⟩, ⟨.polynomial 35, [56, 20, 14], ⟨289, true, (203541/500000)⟩⟩, ⟨.polynomial 56, [29, 18, 44], ⟨469, true, (202389/500000)⟩⟩, ⟨.polynomial 37, [27], ⟨13, true, (1009/3125)⟩⟩]
def state17 : List Endpoint := [⟨13, true, (1009/3125)⟩, ⟨469, true, (202389/500000)⟩, ⟨289, true, (203541/500000)⟩, ⟨127, false, (16077/40000)⟩, ⟨237, true, (317589/1000000)⟩, ⟨14, true, (178999/500000)⟩, ⟨24, true, (80379/200000)⟩, ⟨14, false, (729329/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [45, 65, 69, 70, 5, 63, 58], ⟨146, true, (444349/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [46, 66, 70, 71, 13, 27, 22], ⟨467, true, (20101/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [47, 67, 71, 72, 69, 12, 11], ⟨567, true, (291/2500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [48, 68, 72, 73, 33, 32, 59], ⟨167, true, (30763/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [49, 69, 73, 74, 12, 6, 59], ⟨689, true, (1867/10000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [45, 4, 29, 67, 69, 62, 27], ⟨368, true, (47811/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [33, 4, 66, 68, 77, 11, 36], ⟨16, true, (141333/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,3, false⟩, [34, 5, 67, 69, 42, 11], ⟨236, true, (46677/500000)⟩⟩]
def state18 : List Endpoint := [⟨236, true, (46677/500000)⟩, ⟨16, true, (141333/1000000)⟩, ⟨368, true, (47811/500000)⟩, ⟨689, true, (1867/10000)⟩, ⟨167, true, (30763/250000)⟩, ⟨567, true, (291/2500)⟩, ⟨467, true, (20101/100000)⟩, ⟨146, true, (444349/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [35, 6, 68, 70, 69, 19], ⟨269, true, (129371/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,1, true⟩, [36, 7, 69, 71, 51, 67, 65], ⟨136, false, (186237/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [49, 11, 1, 72, 50, 28], ⟨146, false, (643747/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [50, 12, 2, 73, 50], ⟨469, false, (163531/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 8, 10, 62, 63, 60, 37], ⟨579, true, (63761/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 59, 33, 11, 18, 6, 79], ⟨17, true, (69631/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [2, 60, 34, 12, 77, 38, 33], ⟨127, true, (23717/125000)⟩⟩, ⟨.polynomial 41, [82, 1, 64], ⟨15, true, (162631/500000)⟩⟩]
def state19 : List Endpoint := [⟨15, true, (162631/500000)⟩, ⟨127, true, (23717/125000)⟩, ⟨17, true, (69631/500000)⟩, ⟨579, true, (63761/500000)⟩, ⟨469, false, (163531/250000)⟩, ⟨146, false, (643747/1000000)⟩, ⟨136, false, (186237/500000)⟩, ⟨269, true, (129371/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 42, [8, 40, 31], ⟨123, true, (105803/250000)⟩⟩, ⟨.polynomial 65, [9, 77, 30], ⟨237, true, (317943/1000000)⟩⟩, ⟨.polynomial 2, [58, 3, 68], ⟨247, false, (593759/1000000)⟩⟩, ⟨.polynomial 43, [81, 79, 17], ⟨247, true, (38701/100000)⟩⟩, ⟨.polynomial 44, [79, 11, 15], ⟨289, true, (409071/1000000)⟩⟩, ⟨.polynomial 45, [18, 8, 67], ⟨569, true, (168461/500000)⟩⟩, ⟨.polynomial 6, [28, 41, 93, 83, 62], ⟨29, true, (29619/250000)⟩⟩, ⟨.polynomial 66, [58, 83, 5, 85, 4], ⟨236, true, (46749/500000)⟩⟩]
def state20 : List Endpoint := [⟨236, true, (46749/500000)⟩, ⟨29, true, (29619/250000)⟩, ⟨569, true, (168461/500000)⟩, ⟨289, true, (409071/1000000)⟩, ⟨247, true, (38701/100000)⟩, ⟨247, false, (593759/1000000)⟩, ⟨237, true, (317943/1000000)⟩, ⟨123, true, (105803/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨236, true, (46749/500000)⟩, ⟨29, true, (29619/250000)⟩, ⟨569, true, (168461/500000)⟩, ⟨289, true, (409071/1000000)⟩, ⟨247, true, (38701/100000)⟩, ⟨247, false, (593759/1000000)⟩, ⟨123, true, (105803/250000)⟩, ⟨15, true, (162631/500000)⟩, ⟨127, true, (23717/125000)⟩, ⟨17, true, (69631/500000)⟩, ⟨146, false, (643747/1000000)⟩, ⟨136, false, (186237/500000)⟩, ⟨16, true, (141333/1000000)⟩, ⟨368, true, (47811/500000)⟩, ⟨167, true, (30763/250000)⟩, ⟨467, true, (20101/100000)⟩, ⟨13, true, (1009/3125)⟩, ⟨127, false, (16077/40000)⟩, ⟨24, true, (80379/200000)⟩, ⟨14, false, (729329/1000000)⟩, ⟨279, true, (66381/500000)⟩, ⟨39, true, (82513/250000)⟩, ⟨149, true, (1528/15625)⟩, ⟨138, true, (7357/62500)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 13, 14, 17, 18, 20, 22, 24, 27, 30, 31, 35, 38, 42, 46, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 9, [53, 50, 52, 8, 5], ⟨126, true, (69209/500000)⟩⟩, ⟨.polynomial 10, [53, 21, 52, 51, 6], ⟨269, true, (25899/200000)⟩⟩, ⟨.polynomial 57, [18, 15, 60, 25, 13], ⟨38, true, (2807/25000)⟩⟩, ⟨.polynomial 47, [9, 50, 57, 51, 37], ⟨138, true, (1493/12500)⟩⟩, ⟨.polynomial 12, [30, 45, 8, 52, 35], ⟨347, true, (108501/500000)⟩⟩, ⟨.polynomial 15, [65, 27, 60, 58, 24], ⟨129, true, (25241/250000)⟩⟩, ⟨.polynomial 58, [12, 44, 0, 52, 23], ⟨139, true, (121287/1000000)⟩⟩, ⟨.polynomial 67, [11, 45, 27, 48, 24], ⟨479, true, (30067/250000)⟩⟩]
def state21 : List Endpoint := [⟨479, true, (30067/250000)⟩, ⟨139, true, (121287/1000000)⟩, ⟨129, true, (25241/250000)⟩, ⟨347, true, (108501/500000)⟩, ⟨138, true, (1493/12500)⟩, ⟨38, true, (2807/25000)⟩, ⟨269, true, (25899/200000)⟩, ⟨126, true, (69209/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 16, [59, 47, 2, 50, 37], ⟨149, true, (12273/125000)⟩⟩, ⟨.polynomial 50, [58, 30, 12, 67, 7, 6, 45], ⟨689, true, (192147/1000000)⟩⟩, ⟨.polynomial 19, [36, 22, 58, 69, 63, 68, 43], ⟨46, true, (3396/15625)⟩⟩, ⟨.polynomial 51, [27, 63, 23, 37, 69, 64, 46], ⟨136, true, (38841/200000)⟩⟩, ⟨.polynomial 59, [28, 63, 5, 30, 67, 38, 43], ⟨39, true, (340869/1000000)⟩⟩, ⟨.polynomial 60, [1, 17, 27, 39, 59, 65, 44], ⟨367, true, (67393/500000)⟩⟩, ⟨.polynomial 20, [71, 34, 58, 15, 70, 65, 43], ⟨47, true, (5147/40000)⟩⟩, ⟨.polynomial 24, [65, 6, 52, 68, 13, 56, 25], ⟨279, true, (133151/1000000)⟩⟩]
def state22 : List Endpoint := [⟨279, true, (133151/1000000)⟩, ⟨47, true, (5147/40000)⟩, ⟨367, true, (67393/500000)⟩, ⟨39, true, (340869/1000000)⟩, ⟨136, true, (38841/200000)⟩, ⟨46, true, (3396/15625)⟩, ⟨689, true, (192147/1000000)⟩, ⟨149, true, (12273/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 27, [34, 56, 69, 72, 76, 60, 35], ⟨257, true, (151601/1000000)⟩⟩, ⟨.polynomial 62, [43, 57, 65, 0, 23, 61, 48], ⟨357, true, (36979/250000)⟩⟩, ⟨.polynomial 68, [77, 76, 18], ⟨23, true, (139749/500000)⟩⟩, ⟨.polynomial 63, [37, 43, 50], ⟨14, false, (1809/2500)⟩⟩, ⟨.polynomial 30, [79, 9, 72], ⟨24, true, (25209/62500)⟩⟩, ⟨.polynomial 31, [6, 30, 62], ⟨14, true, (360937/1000000)⟩⟩, ⟨.polynomial 64, [22, 72, 8], ⟨237, true, (80321/250000)⟩⟩, ⟨.polynomial 32, [54, 27, 64], ⟨127, false, (79297/200000)⟩⟩]
def state23 : List Endpoint := [⟨127, false, (79297/200000)⟩, ⟨237, true, (80321/250000)⟩, ⟨14, true, (360937/1000000)⟩, ⟨24, true, (25209/62500)⟩, ⟨14, false, (1809/2500)⟩, ⟨23, true, (139749/500000)⟩, ⟨357, true, (36979/250000)⟩, ⟨257, true, (151601/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 56, [39, 16, 61], ⟨469, true, (207139/500000)⟩⟩, ⟨.polynomial 36, [6], ⟨234, true, (139749/500000)⟩⟩, ⟨.polynomial 37, [33], ⟨13, true, (162631/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [63, 27, 85, 86, 5, 80, 75], ⟨146, true, (446027/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [64, 28, 86, 87, 13, 32, 23], ⟨467, true, (203061/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [65, 29, 87, 88, 85, 12, 11], ⟨567, true, (58679/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [66, 30, 88, 89, 39, 38, 76], ⟨167, true, (123737/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [62, 3, 30, 83, 85, 78, 27], ⟨368, true, (19161/200000)⟩⟩]
def state24 : List Endpoint := [⟨368, true, (19161/200000)⟩, ⟨167, true, (123737/1000000)⟩, ⟨567, true, (58679/500000)⟩, ⟨467, true, (203061/1000000)⟩, ⟨146, true, (446027/1000000)⟩, ⟨13, true, (162631/500000)⟩, ⟨234, true, (139749/500000)⟩, ⟨469, true, (207139/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨368, true, (19161/200000)⟩, ⟨167, true, (123737/1000000)⟩, ⟨567, true, (58679/500000)⟩, ⟨467, true, (203061/1000000)⟩, ⟨13, true, (162631/500000)⟩, ⟨234, true, (139749/500000)⟩, ⟨469, true, (207139/500000)⟩, ⟨127, false, (79297/200000)⟩, ⟨237, true, (80321/250000)⟩, ⟨14, true, (360937/1000000)⟩, ⟨24, true, (25209/62500)⟩, ⟨14, false, (1809/2500)⟩, ⟨279, true, (133151/1000000)⟩, ⟨367, true, (67393/500000)⟩, ⟨39, true, (340869/1000000)⟩, ⟨136, true, (38841/200000)⟩, ⟨689, true, (192147/1000000)⟩, ⟨149, true, (12273/125000)⟩, ⟨479, true, (30067/250000)⟩, ⟨129, true, (25241/250000)⟩, ⟨138, true, (1493/12500)⟩, ⟨126, true, (69209/500000)⟩, ⟨569, true, (168461/500000)⟩, ⟨247, false, (593759/1000000)⟩, ⟨17, true, (69631/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 16, 18, 19, 20, 22, 23, 24, 26, 28, 31, 34, 37, 41, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [23, 3, 50, 52, 60, 9, 24], ⟨16, true, (35553/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,3, false⟩, [24, 4, 51, 53, 6, 9], ⟨236, true, (941/10000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [25, 5, 52, 54, 53, 14], ⟨269, true, (32389/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,1, true⟩, [26, 6, 53, 55, 36, 51, 49], ⟨136, false, (1861/5000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [34, 10, 1, 56, 35, 21], ⟨146, false, (643521/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [35, 11, 2, 57, 35], ⟨469, false, (653939/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 7, 9, 47, 48, 45, 28], ⟨579, true, (513/4000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 44, 25, 10, 16, 6, 62], ⟨17, true, (28031/200000)⟩⟩]
def state25 : List Endpoint := [⟨17, true, (28031/200000)⟩, ⟨579, true, (513/4000)⟩, ⟨469, false, (653939/1000000)⟩, ⟨146, false, (643521/1000000)⟩, ⟨136, false, (1861/5000)⟩, ⟨269, true, (32389/250000)⟩, ⟨236, true, (941/10000)⟩, ⟨16, true, (35553/250000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [2, 45, 26, 11, 61, 29, 27], ⟨127, true, (19219/100000)⟩⟩, ⟨.polynomial 41, [65, 1, 49], ⟨15, true, (65231/200000)⟩⟩, ⟨.polynomial 42, [8, 31, 25], ⟨123, true, (426723/1000000)⟩⟩, ⟨.polynomial 65, [9, 61, 24], ⟨237, true, (160943/500000)⟩⟩, ⟨.polynomial 2, [43, 3, 53], ⟨247, false, (118261/200000)⟩⟩, ⟨.polynomial 43, [65, 63, 16], ⟨247, true, (389061/1000000)⟩⟩, ⟨.polynomial 44, [63, 11, 30], ⟨289, true, (414703/1000000)⟩⟩, ⟨.polynomial 45, [17, 8, 52], ⟨569, true, (21163/62500)⟩⟩]
def state26 : List Endpoint := [⟨569, true, (21163/62500)⟩, ⟨289, true, (414703/1000000)⟩, ⟨247, true, (389061/1000000)⟩, ⟨247, false, (118261/200000)⟩, ⟨237, true, (160943/500000)⟩, ⟨123, true, (426723/1000000)⟩, ⟨15, true, (65231/200000)⟩, ⟨127, true, (19219/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 6, [26, 35, 76, 67, 47], ⟨29, true, (60049/500000)⟩⟩, ⟨.polynomial 66, [22, 67, 5, 69, 4], ⟨236, true, (18917/200000)⟩⟩, ⟨.polynomial 9, [71, 68, 70, 9, 5], ⟨126, true, (139379/1000000)⟩⟩, ⟨.polynomial 10, [71, 31, 70, 69, 6], ⟨269, true, (130093/1000000)⟩⟩, ⟨.polynomial 57, [24, 20, 78, 40, 16], ⟨38, true, (113567/1000000)⟩⟩, ⟨.polynomial 47, [10, 68, 75, 69, 55], ⟨138, true, (23987/200000)⟩⟩, ⟨.polynomial 12, [27, 63, 8, 70, 53], ⟨347, true, (3407/15625)⟩⟩, ⟨.polynomial 15, [83, 40, 78, 76, 34], ⟨129, true, (50907/500000)⟩⟩]
def state27 : List Endpoint := [⟨129, true, (50907/500000)⟩, ⟨347, true, (3407/15625)⟩, ⟨138, true, (23987/200000)⟩, ⟨38, true, (113567/1000000)⟩, ⟨269, true, (130093/1000000)⟩, ⟨126, true, (139379/1000000)⟩, ⟨236, true, (18917/200000)⟩, ⟨29, true, (60049/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 58, [13, 62, 0, 70, 31], ⟨139, true, (61987/500000)⟩⟩, ⟨.polynomial 67, [11, 63, 37, 66, 32], ⟨479, true, (12249/100000)⟩⟩, ⟨.polynomial 16, [77, 65, 2, 68, 55], ⟨149, true, (98289/1000000)⟩⟩, ⟨.polynomial 50, [76, 41, 12, 85, 7, 6, 63], ⟨689, true, (98109/500000)⟩⟩, ⟨.polynomial 19, [33, 27, 76, 87, 81, 86, 61], ⟨46, true, (108911/500000)⟩⟩, ⟨.polynomial 51, [33, 81, 28, 34, 87, 82, 64], ⟨136, true, (24373/125000)⟩⟩, ⟨.polynomial 59, [34, 81, 5, 40, 85, 35, 61], ⟨39, true, (68849/200000)⟩⟩, ⟨.polynomial 60, [1, 17, 32, 36, 77, 83, 62], ⟨367, true, (1087/8000)⟩⟩]
def state28 : List Endpoint := [⟨367, true, (1087/8000)⟩, ⟨39, true, (68849/200000)⟩, ⟨136, true, (24373/125000)⟩, ⟨46, true, (108911/500000)⟩, ⟨689, true, (98109/500000)⟩, ⟨149, true, (98289/1000000)⟩, ⟨479, true, (12249/100000)⟩, ⟨139, true, (61987/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 20, [89, 44, 76, 15, 88, 83, 61], ⟨47, true, (64479/500000)⟩⟩, ⟨.polynomial 24, [83, 6, 70, 86, 13, 74, 28], ⟨279, true, (1333/10000)⟩⟩, ⟨.polynomial 27, [44, 74, 87, 90, 94, 78, 45], ⟨257, true, (152987/1000000)⟩⟩, ⟨.polynomial 62, [40, 75, 83, 0, 24, 79, 66], ⟨357, true, (149013/1000000)⟩⟩, ⟨.polynomial 68, [95, 94, 18], ⟨23, true, (56117/200000)⟩⟩, ⟨.polynomial 63, [47, 62, 68], ⟨14, false, (722151/1000000)⟩⟩, ⟨.polynomial 30, [97, 9, 90], ⟨24, true, (201911/500000)⟩⟩, ⟨.polynomial 31, [6, 31, 80], ⟨14, true, (362113/1000000)⟩⟩]
def state29 : List Endpoint := [⟨14, true, (362113/1000000)⟩, ⟨24, true, (201911/500000)⟩, ⟨14, false, (722151/1000000)⟩, ⟨23, true, (56117/200000)⟩, ⟨357, true, (149013/1000000)⟩, ⟨257, true, (152987/1000000)⟩, ⟨279, true, (1333/10000)⟩, ⟨47, true, (64479/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨14, true, (362113/1000000)⟩, ⟨24, true, (201911/500000)⟩, ⟨14, false, (722151/1000000)⟩, ⟨23, true, (56117/200000)⟩, ⟨357, true, (149013/1000000)⟩, ⟨257, true, (152987/1000000)⟩, ⟨279, true, (1333/10000)⟩, ⟨47, true, (64479/500000)⟩, ⟨367, true, (1087/8000)⟩, ⟨39, true, (68849/200000)⟩, ⟨136, true, (24373/125000)⟩, ⟨689, true, (98109/500000)⟩, ⟨149, true, (98289/1000000)⟩, ⟨479, true, (12249/100000)⟩, ⟨129, true, (50907/500000)⟩, ⟨347, true, (3407/15625)⟩, ⟨138, true, (23987/200000)⟩, ⟨126, true, (139379/1000000)⟩, ⟨236, true, (18917/200000)⟩, ⟨569, true, (21163/62500)⟩, ⟨247, true, (389061/1000000)⟩, ⟨247, false, (118261/200000)⟩, ⟨15, true, (65231/200000)⟩, ⟨127, true, (19219/100000)⟩, ⟨17, true, (28031/200000)⟩, ⟨467, true, (203061/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 21, 22, 24, 26, 27, 30, 31, 32, 43, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 64, [18, 51, 8], ⟨237, true, (16173/50000)⟩⟩, ⟨.polynomial 32, [33, 21, 43], ⟨127, false, (197217/500000)⟩⟩, ⟨.polynomial 56, [27, 15, 40], ⟨469, true, (418551/1000000)⟩⟩, ⟨.polynomial 36, [6], ⟨234, true, (56117/200000)⟩⟩, ⟨.polynomial 37, [26], ⟨13, true, (65231/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [42, 23, 64, 65, 5, 59, 54], ⟨146, true, (223349/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [43, 24, 65, 66, 13, 26, 21], ⟨467, true, (203887/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [44, 25, 66, 67, 64, 12, 11], ⟨567, true, (117891/1000000)⟩⟩]
def state30 : List Endpoint := [⟨567, true, (117891/1000000)⟩, ⟨467, true, (203887/1000000)⟩, ⟨146, true, (223349/500000)⟩, ⟨13, true, (65231/200000)⟩, ⟨234, true, (56117/200000)⟩, ⟨469, true, (418551/1000000)⟩, ⟨127, false, (197217/500000)⟩, ⟨237, true, (16173/50000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [45, 26, 67, 68, 32, 31, 55], ⟨167, true, (4983/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [41, 3, 26, 62, 64, 57, 25], ⟨368, true, (95857/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [31, 3, 61, 63, 71, 10, 34], ⟨16, true, (71371/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,3, false⟩, [32, 4, 62, 64, 7, 10], ⟨236, true, (95003/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [33, 5, 63, 65, 64, 18], ⟨269, true, (130117/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,1, true⟩, [34, 6, 64, 66, 47, 62, 60], ⟨136, false, (185503/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [45, 11, 1, 67, 46, 26], ⟨146, false, (642949/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [46, 12, 2, 68, 46], ⟨469, false, (326689/500000)⟩⟩]
def state31 : List Endpoint := [⟨469, false, (326689/500000)⟩, ⟨146, false, (642949/1000000)⟩, ⟨136, false, (185503/500000)⟩, ⟨269, true, (130117/1000000)⟩, ⟨236, true, (95003/1000000)⟩, ⟨16, true, (71371/500000)⟩, ⟨368, true, (95857/1000000)⟩, ⟨167, true, (4983/40000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 7, 9, 58, 59, 56, 35], ⟨579, true, (64263/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 55, 30, 10, 17, 6, 73], ⟨17, true, (14063/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [2, 56, 31, 11, 72, 35, 32], ⟨127, true, (96573/500000)⟩⟩, ⟨.polynomial 41, [76, 1, 60], ⟨15, true, (32663/100000)⟩⟩, ⟨.polynomial 42, [8, 37, 30], ⟨123, true, (214683/500000)⟩⟩, ⟨.polynomial 65, [9, 72, 29], ⟨237, true, (161939/500000)⟩⟩, ⟨.polynomial 2, [54, 3, 64], ⟨247, false, (590349/1000000)⟩⟩, ⟨.polynomial 43, [76, 74, 16], ⟨247, true, (389887/1000000)⟩⟩]
def state32 : List Endpoint := [⟨247, true, (389887/1000000)⟩, ⟨247, false, (590349/1000000)⟩, ⟨237, true, (161939/500000)⟩, ⟨123, true, (214683/500000)⟩, ⟨15, true, (32663/100000)⟩, ⟨127, true, (96573/500000)⟩, ⟨17, true, (14063/100000)⟩, ⟨579, true, (64263/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 44, [74, 11, 35], ⟨289, true, (83867/200000)⟩⟩, ⟨.polynomial 45, [17, 8, 63], ⟨569, true, (339417/1000000)⟩⟩, ⟨.polynomial 6, [27, 40, 87, 78, 58], ⟨29, true, (3767/31250)⟩⟩, ⟨.polynomial 66, [23, 78, 5, 80, 4], ⟨236, true, (95223/1000000)⟩⟩, ⟨.polynomial 9, [82, 79, 81, 9, 5], ⟨126, true, (27951/200000)⟩⟩, ⟨.polynomial 10, [82, 35, 81, 80, 6], ⟨269, true, (130327/1000000)⟩⟩, ⟨.polynomial 57, [25, 20, 89, 46, 16], ⟨38, true, (28583/250000)⟩⟩, ⟨.polynomial 47, [10, 79, 86, 80, 66], ⟨138, true, (120307/1000000)⟩⟩]
def state33 : List Endpoint := [⟨138, true, (120307/1000000)⟩, ⟨38, true, (28583/250000)⟩, ⟨269, true, (130327/1000000)⟩, ⟨126, true, (27951/200000)⟩, ⟨236, true, (95223/1000000)⟩, ⟨29, true, (3767/31250)⟩, ⟨569, true, (339417/1000000)⟩, ⟨289, true, (83867/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨138, true, (120307/1000000)⟩, ⟨38, true, (28583/250000)⟩, ⟨269, true, (130327/1000000)⟩, ⟨126, true, (27951/200000)⟩, ⟨236, true, (95223/1000000)⟩, ⟨29, true, (3767/31250)⟩, ⟨569, true, (339417/1000000)⟩, ⟨289, true, (83867/200000)⟩, ⟨247, true, (389887/1000000)⟩, ⟨247, false, (590349/1000000)⟩, ⟨123, true, (214683/500000)⟩, ⟨15, true, (32663/100000)⟩, ⟨127, true, (96573/500000)⟩, ⟨17, true, (14063/100000)⟩, ⟨146, false, (642949/1000000)⟩, ⟨16, true, (71371/500000)⟩, ⟨167, true, (4983/40000)⟩, ⟨467, true, (203887/1000000)⟩, ⟨13, true, (65231/200000)⟩, ⟨234, true, (56117/200000)⟩, ⟨127, false, (197217/500000)⟩, ⟨24, true, (201911/500000)⟩, ⟨14, false, (722151/1000000)⟩, ⟨279, true, (1333/10000)⟩, ⟨39, true, (68849/200000)⟩, ⟨149, true, (98289/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 17, 21, 23, 25, 27, 28, 30, 33, 34, 38, 41, 44, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 12, [19, 42, 8, 49, 32], ⟨347, true, (218563/1000000)⟩⟩, ⟨.polynomial 15, [62, 26, 57, 55, 23], ⟨129, true, (6377/62500)⟩⟩, ⟨.polynomial 58, [12, 41, 0, 49, 22], ⟨139, true, (125293/1000000)⟩⟩, ⟨.polynomial 67, [11, 42, 26, 45, 23], ⟨479, true, (123357/1000000)⟩⟩, ⟨.polynomial 16, [56, 44, 2, 47, 34], ⟨149, true, (24579/250000)⟩⟩, ⟨.polynomial 50, [55, 29, 12, 64, 7, 6, 42], ⟨689, true, (49557/250000)⟩⟩, ⟨.polynomial 19, [25, 21, 55, 66, 60, 65, 40], ⟨46, true, (109141/500000)⟩⟩, ⟨.polynomial 51, [25, 60, 22, 26, 66, 61, 43], ⟨136, true, (24443/125000)⟩⟩]
def state34 : List Endpoint := [⟨136, true, (24443/125000)⟩, ⟨46, true, (109141/500000)⟩, ⟨689, true, (49557/250000)⟩, ⟨149, true, (24579/250000)⟩, ⟨479, true, (123357/1000000)⟩, ⟨139, true, (125293/1000000)⟩, ⟨129, true, (6377/62500)⟩, ⟨347, true, (218563/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 59, [26, 60, 5, 29, 64, 27, 40], ⟨39, true, (345743/1000000)⟩⟩, ⟨.polynomial 60, [1, 17, 25, 28, 56, 62, 41], ⟨367, true, (136729/1000000)⟩⟩, ⟨.polynomial 20, [68, 33, 55, 15, 67, 62, 40], ⟨47, true, (25809/200000)⟩⟩, ⟨.polynomial 24, [62, 6, 49, 65, 13, 53, 25], ⟨279, true, (8341/62500)⟩⟩, ⟨.polynomial 27, [33, 53, 66, 69, 73, 57, 34], ⟨257, true, (38339/250000)⟩⟩, ⟨.polynomial 62, [32, 54, 62, 0, 23, 58, 45], ⟨357, true, (149587/1000000)⟩⟩, ⟨.polynomial 68, [74, 73, 18], ⟨23, true, (281223/1000000)⟩⟩, ⟨.polynomial 63, [36, 41, 47], ⟨14, false, (721673/1000000)⟩⟩]
def state35 : List Endpoint := [⟨14, false, (721673/1000000)⟩, ⟨23, true, (281223/1000000)⟩, ⟨357, true, (149587/1000000)⟩, ⟨257, true, (38339/250000)⟩, ⟨279, true, (8341/62500)⟩, ⟨47, true, (25809/200000)⟩, ⟨367, true, (136729/1000000)⟩, ⟨39, true, (345743/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 30, [76, 9, 69], ⟨24, true, (202141/500000)⟩⟩, ⟨.polynomial 31, [6, 30, 59], ⟨14, true, (14507/40000)⟩⟩, ⟨.polynomial 64, [22, 69, 8], ⟨237, true, (40619/125000)⟩⟩, ⟨.polynomial 32, [51, 27, 61], ⟨127, false, (49201/125000)⟩⟩, ⟨.polynomial 56, [37, 16, 58], ⟨469, true, (105061/250000)⟩⟩, ⟨.polynomial 36, [6], ⟨234, true, (281223/1000000)⟩⟩, ⟨.polynomial 37, [33], ⟨13, true, (32663/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [60, 27, 82, 83, 5, 77, 72], ⟨146, true, (447019/1000000)⟩⟩]
def state36 : List Endpoint := [⟨146, true, (447019/1000000)⟩, ⟨13, true, (32663/100000)⟩, ⟨234, true, (281223/1000000)⟩, ⟨469, true, (105061/250000)⟩, ⟨127, false, (49201/125000)⟩, ⟨237, true, (40619/125000)⟩, ⟨14, true, (14507/40000)⟩, ⟨24, true, (202141/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [61, 28, 83, 84, 13, 32, 23], ⟨467, true, (3191/15625)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [62, 29, 84, 85, 82, 12, 11], ⟨567, true, (118093/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [63, 30, 85, 86, 39, 38, 73], ⟨167, true, (124953/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [59, 3, 30, 80, 82, 75, 27], ⟨368, true, (95897/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [37, 3, 79, 81, 89, 10, 41], ⟨16, true, (71493/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,3, false⟩, [38, 4, 80, 82, 7, 10], ⟨236, true, (95493/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [39, 5, 81, 83, 82, 18], ⟨269, true, (8147/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,1, true⟩, [40, 6, 82, 84, 65, 80, 78], ⟨136, false, (185269/500000)⟩⟩]
def state37 : List Endpoint := [⟨136, false, (185269/500000)⟩, ⟨269, true, (8147/62500)⟩, ⟨236, true, (95493/1000000)⟩, ⟨16, true, (71493/500000)⟩, ⟨368, true, (95897/1000000)⟩, ⟨167, true, (124953/1000000)⟩, ⟨567, true, (118093/1000000)⟩, ⟨467, true, (3191/15625)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨136, false, (185269/500000)⟩, ⟨269, true, (8147/62500)⟩, ⟨236, true, (95493/1000000)⟩, ⟨16, true, (71493/500000)⟩, ⟨368, true, (95897/1000000)⟩, ⟨167, true, (124953/1000000)⟩, ⟨567, true, (118093/1000000)⟩, ⟨467, true, (3191/15625)⟩, ⟨13, true, (32663/100000)⟩, ⟨234, true, (281223/1000000)⟩, ⟨469, true, (105061/250000)⟩, ⟨127, false, (49201/125000)⟩, ⟨14, true, (14507/40000)⟩, ⟨24, true, (202141/500000)⟩, ⟨14, false, (721673/1000000)⟩, ⟨279, true, (8341/62500)⟩, ⟨367, true, (136729/1000000)⟩, ⟨39, true, (345743/1000000)⟩, ⟨136, true, (24443/125000)⟩, ⟨689, true, (49557/250000)⟩, ⟨149, true, (24579/250000)⟩, ⟨479, true, (123357/1000000)⟩, ⟨129, true, (6377/62500)⟩, ⟨138, true, (120307/1000000)⟩, ⟨126, true, (27951/200000)⟩, ⟨569, true, (339417/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 20, 22, 23, 24, 26, 27, 28, 30, 32, 35, 38, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [31, 10, 1, 53, 32, 20], ⟨146, false, (642711/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [32, 11, 2, 54, 32], ⟨469, false, (653143/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 7, 9, 44, 45, 42, 27], ⟨579, true, (8041/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 41, 24, 10, 15, 6, 59], ⟨17, true, (140839/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [2, 42, 25, 11, 58, 28, 26], ⟨127, true, (96723/500000)⟩⟩, ⟨.polynomial 41, [62, 1, 46], ⟨15, true, (326839/1000000)⟩⟩, ⟨.polynomial 42, [8, 30, 24], ⟨123, true, (53849/125000)⟩⟩, ⟨.polynomial 65, [9, 58, 23], ⟨237, true, (162611/500000)⟩⟩]
def state38 : List Endpoint := [⟨237, true, (162611/500000)⟩, ⟨123, true, (53849/125000)⟩, ⟨15, true, (326839/1000000)⟩, ⟨127, true, (96723/500000)⟩, ⟨17, true, (140839/1000000)⟩, ⟨579, true, (8041/62500)⟩, ⟨469, false, (653143/1000000)⟩, ⟨146, false, (642711/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 2, [40, 3, 50], ⟨247, false, (590049/1000000)⟩⟩, ⟨.polynomial 43, [62, 60, 16], ⟨247, true, (24389/62500)⟩⟩, ⟨.polynomial 44, [60, 11, 29], ⟨289, true, (21079/50000)⟩⟩, ⟨.polynomial 45, [17, 8, 49], ⟨569, true, (339749/1000000)⟩⟩, ⟨.polynomial 6, [25, 34, 73, 64, 44], ⟨29, true, (60349/500000)⟩⟩, ⟨.polynomial 66, [22, 64, 5, 66, 4], ⟨236, true, (2987/31250)⟩⟩, ⟨.polynomial 9, [68, 65, 67, 9, 5], ⟨126, true, (139873/1000000)⟩⟩, ⟨.polynomial 10, [68, 30, 67, 66, 6], ⟨269, true, (65209/500000)⟩⟩]
def state39 : List Endpoint := [⟨269, true, (65209/500000)⟩, ⟨126, true, (139873/1000000)⟩, ⟨236, true, (2987/31250)⟩, ⟨29, true, (60349/500000)⟩, ⟨569, true, (339749/1000000)⟩, ⟨289, true, (21079/50000)⟩, ⟨247, true, (24389/62500)⟩, ⟨247, false, (590049/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 57, [24, 20, 75, 39, 16], ⟨38, true, (14341/125000)⟩⟩, ⟨.polynomial 47, [10, 65, 72, 66, 52], ⟨138, true, (30127/250000)⟩⟩, ⟨.polynomial 12, [27, 60, 8, 67, 50], ⟨347, true, (109397/500000)⟩⟩, ⟨.polynomial 15, [80, 39, 75, 73, 33], ⟨129, true, (102103/1000000)⟩⟩, ⟨.polynomial 58, [13, 59, 0, 67, 31], ⟨139, true, (12591/100000)⟩⟩, ⟨.polynomial 67, [11, 60, 36, 63, 32], ⟨479, true, (30933/250000)⟩⟩, ⟨.polynomial 16, [74, 62, 2, 65, 52], ⟨149, true, (3933/40000)⟩⟩, ⟨.polynomial 50, [73, 40, 12, 82, 7, 6, 60], ⟨689, true, (99587/500000)⟩⟩]
def state40 : List Endpoint := [⟨689, true, (99587/500000)⟩, ⟨149, true, (3933/40000)⟩, ⟨479, true, (30933/250000)⟩, ⟨139, true, (12591/100000)⟩, ⟨129, true, (102103/1000000)⟩, ⟨347, true, (109397/500000)⟩, ⟨138, true, (30127/250000)⟩, ⟨38, true, (14341/125000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 19, [33, 27, 73, 84, 78, 83, 58], ⟨46, true, (54631/250000)⟩⟩, ⟨.polynomial 51, [33, 78, 28, 34, 84, 79, 61], ⟨136, true, (195839/1000000)⟩⟩, ⟨.polynomial 59, [34, 78, 5, 39, 82, 35, 58], ⟨39, true, (346537/1000000)⟩⟩, ⟨.polynomial 60, [1, 17, 32, 36, 74, 80, 59], ⟨367, true, (34287/250000)⟩⟩, ⟨.polynomial 20, [86, 43, 73, 15, 85, 80, 58], ⟨47, true, (64549/500000)⟩⟩, ⟨.polynomial 24, [80, 6, 67, 83, 13, 71, 28], ⟨279, true, (1669/12500)⟩⟩, ⟨.polynomial 27, [43, 71, 84, 87, 91, 75, 44], ⟨257, true, (153517/1000000)⟩⟩, ⟨.polynomial 62, [40, 72, 80, 0, 24, 76, 63], ⟨357, true, (37471/250000)⟩⟩]
def state41 : List Endpoint := [⟨357, true, (37471/250000)⟩, ⟨257, true, (153517/1000000)⟩, ⟨279, true, (1669/12500)⟩, ⟨47, true, (64549/500000)⟩, ⟨367, true, (34287/250000)⟩, ⟨39, true, (346537/1000000)⟩, ⟨136, true, (195839/1000000)⟩, ⟨46, true, (54631/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨357, true, (37471/250000)⟩, ⟨257, true, (153517/1000000)⟩, ⟨279, true, (1669/12500)⟩, ⟨47, true, (64549/500000)⟩, ⟨367, true, (34287/250000)⟩, ⟨39, true, (346537/1000000)⟩, ⟨136, true, (195839/1000000)⟩, ⟨46, true, (54631/250000)⟩, ⟨689, true, (99587/500000)⟩, ⟨149, true, (3933/40000)⟩, ⟨479, true, (30933/250000)⟩, ⟨129, true, (102103/1000000)⟩, ⟨347, true, (109397/500000)⟩, ⟨138, true, (30127/250000)⟩, ⟨38, true, (14341/125000)⟩, ⟨126, true, (139873/1000000)⟩, ⟨236, true, (2987/31250)⟩, ⟨569, true, (339749/1000000)⟩, ⟨247, true, (24389/62500)⟩, ⟨247, false, (590049/1000000)⟩, ⟨15, true, (326839/1000000)⟩, ⟨127, true, (96723/500000)⟩, ⟨17, true, (140839/1000000)⟩, ⟨467, true, (3191/15625)⟩, ⟨24, true, (202141/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 20, 22, 23, 26, 27, 28, 39, 45, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 68, [59, 58, 16], ⟨23, true, (17599/62500)⟩⟩, ⟨.polynomial 63, [25, 26, 32], ⟨14, false, (721213/1000000)⟩⟩, ⟨.polynomial 30, [61, 9, 54], ⟨24, true, (101131/250000)⟩⟩, ⟨.polynomial 31, [6, 25, 44], ⟨14, true, (362937/1000000)⟩⟩, ⟨.polynomial 64, [20, 54, 8], ⟨237, true, (81433/250000)⟩⟩, ⟨.polynomial 32, [36, 23, 46], ⟨127, false, (393271/1000000)⟩⟩, ⟨.polynomial 56, [29, 16, 43], ⟨469, true, (105239/250000)⟩⟩, ⟨.polynomial 36, [6], ⟨234, true, (17599/62500)⟩⟩]
def state42 : List Endpoint := [⟨234, true, (17599/62500)⟩, ⟨469, true, (105239/250000)⟩, ⟨127, false, (393271/1000000)⟩, ⟨237, true, (81433/250000)⟩, ⟨14, true, (362937/1000000)⟩, ⟨24, true, (101131/250000)⟩, ⟨14, false, (721213/1000000)⟩, ⟨23, true, (17599/62500)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 37, [28], ⟨13, true, (326839/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [45, 25, 67, 68, 12, 27, 21], ⟨467, true, (204377/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [46, 26, 68, 69, 66, 11, 10], ⟨567, true, (118191/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [47, 27, 69, 70, 33, 32, 57], ⟨167, true, (7819/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [47, 64, 19, 71, 26, 66, 59], ⟨368, true, (11991/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [32, 3, 63, 65, 73, 9, 35], ⟨16, true, (28617/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,3, false⟩, [33, 4, 64, 66, 6, 9], ⟨236, true, (95721/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [34, 5, 65, 67, 66, 17], ⟨269, true, (32607/250000)⟩⟩]
def state43 : List Endpoint := [⟨269, true, (32607/250000)⟩, ⟨236, true, (95721/1000000)⟩, ⟨16, true, (28617/200000)⟩, ⟨368, true, (11991/125000)⟩, ⟨167, true, (7819/62500)⟩, ⟨567, true, (118191/1000000)⟩, ⟨467, true, (204377/1000000)⟩, ⟨13, true, (326839/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,1, true⟩, [35, 6, 66, 68, 49, 64, 62], ⟨136, false, (37039/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [47, 10, 1, 69, 48, 26], ⟨146, false, (321317/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [48, 11, 2, 70, 48], ⟨469, false, (653067/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 7, 9, 60, 61, 58, 36], ⟨579, true, (32177/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 57, 30, 10, 16, 6, 75], ⟨17, true, (140929/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [2, 58, 31, 11, 74, 36, 32], ⟨127, true, (48387/250000)⟩⟩, ⟨.polynomial 41, [78, 1, 62], ⟨15, true, (326929/1000000)⟩⟩, ⟨.polynomial 42, [8, 38, 29], ⟨123, true, (431433/1000000)⟩⟩]
def state44 : List Endpoint := [⟨123, true, (431433/1000000)⟩, ⟨15, true, (326929/1000000)⟩, ⟨127, true, (48387/250000)⟩, ⟨17, true, (140929/1000000)⟩, ⟨579, true, (32177/250000)⟩, ⟨469, false, (653067/1000000)⟩, ⟨146, false, (321317/500000)⟩, ⟨136, false, (37039/100000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 65, [9, 74, 28], ⟨237, true, (325869/1000000)⟩⟩, ⟨.polynomial 2, [56, 3, 66], ⟨247, false, (589947/1000000)⟩⟩, ⟨.polynomial 43, [78, 76, 16], ⟨247, true, (390377/1000000)⟩⟩, ⟨.polynomial 44, [76, 11, 35], ⟨289, true, (211301/500000)⟩⟩, ⟨.polynomial 45, [17, 8, 65], ⟨569, true, (339899/1000000)⟩⟩, ⟨.polynomial 6, [26, 40, 89, 80, 60], ⟨29, true, (120759/1000000)⟩⟩, ⟨.polynomial 66, [22, 80, 5, 82, 4], ⟨236, true, (95759/1000000)⟩⟩, ⟨.polynomial 9, [84, 81, 83, 9, 5], ⟨126, true, (69957/500000)⟩⟩]
def state45 : List Endpoint := [⟨126, true, (69957/500000)⟩, ⟨236, true, (95759/1000000)⟩, ⟨29, true, (120759/1000000)⟩, ⟨569, true, (339899/1000000)⟩, ⟨289, true, (211301/500000)⟩, ⟨247, true, (390377/1000000)⟩, ⟨247, false, (589947/1000000)⟩, ⟨237, true, (325869/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 10, [84, 34, 83, 82, 6], ⟨269, true, (130451/1000000)⟩⟩, ⟨.polynomial 57, [24, 20, 91, 46, 16], ⟨38, true, (57453/500000)⟩⟩, ⟨.polynomial 47, [10, 81, 88, 82, 68], ⟨138, true, (120599/1000000)⟩⟩, ⟨.polynomial 12, [27, 76, 8, 83, 66], ⟨347, true, (109453/500000)⟩⟩, ⟨.polynomial 15, [96, 45, 91, 89, 34], ⟨129, true, (102169/1000000)⟩⟩, ⟨.polynomial 58, [13, 75, 0, 83, 31], ⟨139, true, (25237/200000)⟩⟩, ⟨.polynomial 67, [11, 76, 40, 79, 32], ⟨479, true, (12389/100000)⟩⟩, ⟨.polynomial 16, [90, 78, 2, 81, 68], ⟨149, true, (98333/1000000)⟩⟩]
def state46 : List Endpoint := [⟨149, true, (98333/1000000)⟩, ⟨479, true, (12389/100000)⟩, ⟨139, true, (25237/200000)⟩, ⟨129, true, (102169/1000000)⟩, ⟨347, true, (109453/500000)⟩, ⟨138, true, (120599/1000000)⟩, ⟨38, true, (57453/500000)⟩, ⟨269, true, (130451/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨149, true, (98333/1000000)⟩, ⟨479, true, (12389/100000)⟩, ⟨139, true, (25237/200000)⟩, ⟨129, true, (102169/1000000)⟩, ⟨347, true, (109453/500000)⟩, ⟨138, true, (120599/1000000)⟩, ⟨38, true, (57453/500000)⟩, ⟨269, true, (130451/1000000)⟩, ⟨126, true, (69957/500000)⟩, ⟨236, true, (95759/1000000)⟩, ⟨29, true, (120759/1000000)⟩, ⟨569, true, (339899/1000000)⟩, ⟨289, true, (211301/500000)⟩, ⟨247, true, (390377/1000000)⟩, ⟨247, false, (589947/1000000)⟩, ⟨123, true, (431433/1000000)⟩, ⟨15, true, (326929/1000000)⟩, ⟨127, true, (48387/250000)⟩, ⟨17, true, (140929/1000000)⟩, ⟨146, false, (321317/500000)⟩, ⟨16, true, (28617/200000)⟩, ⟨167, true, (7819/62500)⟩, ⟨467, true, (204377/1000000)⟩, ⟨13, true, (326839/1000000)⟩, ⟨234, true, (17599/62500)⟩, ⟨24, true, (101131/250000)⟩, ⟨14, false, (721213/1000000)⟩, ⟨279, true, (1669/12500)⟩, ⟨39, true, (346537/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 22, 26, 28, 30, 31, 32, 37, 38, 42, 45, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 50, [53, 28, 12, 62, 7, 6, 40], ⟨689, true, (99813/500000)⟩⟩, ⟨.polynomial 19, [25, 21, 53, 64, 58, 63, 38], ⟨46, true, (54661/250000)⟩⟩, ⟨.polynomial 51, [25, 58, 22, 26, 64, 59, 41], ⟨136, true, (195983/1000000)⟩⟩, ⟨.polynomial 59, [26, 58, 5, 28, 62, 27, 38], ⟨39, true, (346903/1000000)⟩⟩, ⟨.polynomial 60, [1, 17, 25, 28, 54, 60, 39], ⟨367, true, (68673/500000)⟩⟩, ⟨.polynomial 20, [66, 32, 53, 15, 65, 60, 38], ⟨47, true, (129119/1000000)⟩⟩, ⟨.polynomial 24, [60, 6, 47, 63, 13, 51, 25], ⟨279, true, (66771/500000)⟩⟩, ⟨.polynomial 27, [32, 51, 64, 67, 71, 55, 33], ⟨257, true, (76823/500000)⟩⟩]
def state47 : List Endpoint := [⟨257, true, (76823/500000)⟩, ⟨279, true, (66771/500000)⟩, ⟨47, true, (129119/1000000)⟩, ⟨367, true, (68673/500000)⟩, ⟨39, true, (346903/1000000)⟩, ⟨136, true, (195983/1000000)⟩, ⟨46, true, (54661/250000)⟩, ⟨689, true, (99813/500000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 62, [32, 52, 60, 0, 23, 56, 43], ⟨357, true, (150053/1000000)⟩⟩, ⟨.polynomial 68, [72, 71, 18], ⟨23, true, (281759/1000000)⟩⟩, ⟨.polynomial 63, [35, 39, 45], ⟨14, false, (720971/1000000)⟩⟩, ⟨.polynomial 30, [74, 9, 67], ⟨24, true, (101161/250000)⟩⟩, ⟨.polynomial 31, [6, 30, 57], ⟨14, true, (45381/125000)⟩⟩, ⟨.polynomial 64, [22, 67, 8], ⟨237, true, (65221/200000)⟩⟩, ⟨.polynomial 32, [49, 27, 59], ⟨127, false, (196559/500000)⟩⟩, ⟨.polynomial 56, [37, 16, 56], ⟨469, true, (421267/1000000)⟩⟩]
def state48 : List Endpoint := [⟨469, true, (421267/1000000)⟩, ⟨127, false, (196559/500000)⟩, ⟨237, true, (65221/200000)⟩, ⟨14, true, (45381/125000)⟩, ⟨24, true, (101161/250000)⟩, ⟨14, false, (720971/1000000)⟩, ⟨23, true, (281759/1000000)⟩, ⟨357, true, (150053/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 36, [6], ⟨234, true, (281759/1000000)⟩⟩, ⟨.polynomial 37, [33], ⟨13, true, (326929/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [58, 27, 80, 81, 12, 31, 22], ⟨467, true, (40889/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [59, 28, 81, 82, 79, 11, 10], ⟨567, true, (23651/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [60, 29, 82, 83, 38, 37, 70], ⟨167, true, (25033/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [60, 77, 19, 84, 27, 79, 72], ⟨368, true, (5997/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [36, 3, 76, 78, 86, 9, 40], ⟨16, true, (71563/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,3, false⟩, [37, 4, 77, 79, 6, 9], ⟨236, true, (5989/62500)⟩⟩]
def state49 : List Endpoint := [⟨236, true, (5989/62500)⟩, ⟨16, true, (71563/500000)⟩, ⟨368, true, (5997/62500)⟩, ⟨167, true, (25033/200000)⟩, ⟨567, true, (23651/200000)⟩, ⟨467, true, (40889/200000)⟩, ⟨13, true, (326929/1000000)⟩, ⟨234, true, (281759/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [38, 5, 78, 80, 79, 17], ⟨269, true, (65227/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,1, true⟩, [39, 6, 79, 81, 62, 77, 75], ⟨136, false, (18517/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [60, 10, 1, 82, 61, 26], ⟨146, false, (642607/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [61, 11, 2, 83, 61], ⟨469, false, (653041/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 7, 9, 73, 74, 71, 39], ⟨579, true, (128731/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 70, 30, 10, 16, 6, 88], ⟨17, true, (140967/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [2, 71, 31, 11, 87, 38, 33], ⟨127, true, (48403/250000)⟩⟩, ⟨.polynomial 41, [91, 1, 75], ⟨15, true, (326967/1000000)⟩⟩]
def state50 : List Endpoint := [⟨15, true, (326967/1000000)⟩, ⟨127, true, (48403/250000)⟩, ⟨17, true, (140967/1000000)⟩, ⟨579, true, (128731/1000000)⟩, ⟨469, false, (653041/1000000)⟩, ⟨146, false, (642607/1000000)⟩, ⟨136, false, (18517/50000)⟩, ⟨269, true, (65227/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨15, true, (326967/1000000)⟩, ⟨127, true, (48403/250000)⟩, ⟨17, true, (140967/1000000)⟩, ⟨579, true, (128731/1000000)⟩, ⟨146, false, (642607/1000000)⟩, ⟨136, false, (18517/50000)⟩, ⟨269, true, (65227/500000)⟩, ⟨236, true, (5989/62500)⟩, ⟨16, true, (71563/500000)⟩, ⟨368, true, (5997/62500)⟩, ⟨167, true, (25033/200000)⟩, ⟨567, true, (23651/200000)⟩, ⟨467, true, (40889/200000)⟩, ⟨13, true, (326929/1000000)⟩, ⟨234, true, (281759/1000000)⟩, ⟨127, false, (196559/500000)⟩, ⟨24, true, (101161/250000)⟩, ⟨14, false, (720971/1000000)⟩, ⟨279, true, (66771/500000)⟩, ⟨367, true, (68673/500000)⟩, ⟨39, true, (346903/1000000)⟩, ⟨136, true, (195983/1000000)⟩, ⟨689, true, (99813/500000)⟩, ⟨149, true, (98333/1000000)⟩, ⟨129, true, (102169/1000000)⟩, ⟨138, true, (120599/1000000)⟩, ⟨126, true, (69957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 21, 25, 27, 28, 29, 31, 32, 35, 37, 40, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 42, [7, 26, 21], ⟨123, true, (431721/1000000)⟩⟩, ⟨.polynomial 65, [8, 53, 20], ⟨237, true, (32617/100000)⟩⟩, ⟨.polynomial 2, [35, 3, 45], ⟨247, false, (589883/1000000)⟩⟩, ⟨.polynomial 43, [57, 55, 15], ⟨247, true, (78089/200000)⟩⟩, ⟨.polynomial 44, [55, 10, 26], ⟨289, true, (10577/25000)⟩⟩, ⟨.polynomial 45, [16, 8, 44], ⟨569, true, (169993/500000)⟩⟩, ⟨.polynomial 6, [22, 30, 68, 59, 39], ⟨29, true, (30201/250000)⟩⟩, ⟨.polynomial 66, [21, 59, 5, 61, 4], ⟨236, true, (19169/200000)⟩⟩]
def state51 : List Endpoint := [⟨236, true, (19169/200000)⟩, ⟨29, true, (30201/250000)⟩, ⟨569, true, (169993/500000)⟩, ⟨289, true, (10577/25000)⟩, ⟨247, true, (78089/200000)⟩, ⟨247, false, (589883/1000000)⟩, ⟨237, true, (32617/100000)⟩, ⟨123, true, (431721/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 9, [63, 60, 62, 9, 5], ⟨126, true, (139939/1000000)⟩⟩, ⟨.polynomial 10, [63, 27, 62, 61, 6], ⟨269, true, (32617/250000)⟩⟩, ⟨.polynomial 57, [23, 19, 70, 35, 15], ⟨38, true, (114989/1000000)⟩⟩, ⟨.polynomial 47, [10, 60, 67, 61, 47], ⟨138, true, (120639/1000000)⟩⟩, ⟨.polynomial 12, [26, 55, 8, 62, 45], ⟨347, true, (109479/500000)⟩⟩, ⟨.polynomial 15, [75, 36, 70, 68, 30], ⟨129, true, (20441/200000)⟩⟩, ⟨.polynomial 58, [13, 54, 0, 62, 29], ⟨139, true, (12631/100000)⟩⟩, ⟨.polynomial 67, [11, 55, 33, 58, 30], ⟨479, true, (123959/1000000)⟩⟩]
def state52 : List Endpoint := [⟨479, true, (123959/1000000)⟩, ⟨139, true, (12631/100000)⟩, ⟨129, true, (20441/200000)⟩, ⟨347, true, (109479/500000)⟩, ⟨138, true, (120639/1000000)⟩, ⟨38, true, (114989/1000000)⟩, ⟨269, true, (32617/250000)⟩, ⟨126, true, (139939/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 16, [69, 57, 2, 60, 47], ⟨149, true, (98337/1000000)⟩⟩, ⟨.polynomial 50, [68, 37, 12, 77, 7, 6, 55], ⟨689, true, (199837/1000000)⟩⟩, ⟨.polynomial 19, [32, 26, 68, 79, 73, 78, 53], ⟨46, true, (2187/10000)⟩⟩, ⟨.polynomial 51, [32, 73, 27, 33, 79, 74, 56], ⟨136, true, (12253/62500)⟩⟩, ⟨.polynomial 59, [33, 73, 5, 36, 77, 34, 53], ⟨39, true, (347067/1000000)⟩⟩, ⟨.polynomial 60, [1, 17, 31, 35, 69, 75, 54], ⟨367, true, (27487/200000)⟩⟩, ⟨.polynomial 20, [81, 40, 68, 15, 80, 75, 53], ⟨47, true, (129129/1000000)⟩⟩, ⟨.polynomial 24, [75, 6, 62, 78, 13, 66, 27], ⟨279, true, (133551/1000000)⟩⟩]
def state53 : List Endpoint := [⟨279, true, (133551/1000000)⟩, ⟨47, true, (129129/1000000)⟩, ⟨367, true, (27487/200000)⟩, ⟨39, true, (347067/1000000)⟩, ⟨136, true, (12253/62500)⟩, ⟨46, true, (2187/10000)⟩, ⟨689, true, (199837/1000000)⟩, ⟨149, true, (98337/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 27, [40, 66, 79, 82, 86, 70, 41], ⟨257, true, (153713/1000000)⟩⟩, ⟨.polynomial 62, [39, 67, 75, 0, 24, 71, 58], ⟨357, true, (75067/500000)⟩⟩, ⟨.polynomial 68, [87, 86, 18], ⟨23, true, (56369/200000)⟩⟩, ⟨.polynomial 63, [43, 54, 60], ⟨14, false, (720851/1000000)⟩⟩, ⟨.polynomial 30, [89, 9, 82], ⟨24, true, (4047/10000)⟩⟩, ⟨.polynomial 31, [6, 31, 72], ⟨14, true, (45387/125000)⟩⟩, ⟨.polynomial 54, [44, 58, 79], ⟨248, true, (125759/1000000)⟩⟩, ⟨.polynomial 64, [23, 83, 9], ⟨237, true, (8157/25000)⟩⟩]
def state54 : List Endpoint := [⟨237, true, (8157/25000)⟩, ⟨248, true, (125759/1000000)⟩, ⟨14, true, (45387/125000)⟩, ⟨24, true, (4047/10000)⟩, ⟨14, false, (720851/1000000)⟩, ⟨23, true, (56369/200000)⟩, ⟨357, true, (75067/500000)⟩, ⟨257, true, (153713/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 32, [65, 28, 75], ⟨127, false, (7861/20000)⟩⟩, ⟨.polynomial 56, [45, 17, 72], ⟨469, true, (105351/250000)⟩⟩, ⟨.polynomial 36, [7], ⟨234, true, (56369/200000)⟩⟩, ⟨.polynomial 37, [35], ⟨13, true, (326967/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [74, 28, 96, 97, 13, 32, 23], ⟨467, true, (204477/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [75, 29, 97, 98, 95, 12, 11], ⟨567, true, (118287/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [76, 30, 98, 99, 40, 39, 86], ⟨167, true, (31299/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [76, 93, 20, 100, 28, 95, 88], ⟨368, true, (95963/1000000)⟩⟩]
def state55 : List Endpoint := [⟨368, true, (95963/1000000)⟩, ⟨167, true, (31299/250000)⟩, ⟨567, true, (118287/1000000)⟩, ⟨467, true, (204477/1000000)⟩, ⟨13, true, (326967/1000000)⟩, ⟨234, true, (56369/200000)⟩, ⟨469, true, (105351/250000)⟩, ⟨127, false, (7861/20000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨368, true, (95963/1000000)⟩, ⟨167, true, (31299/250000)⟩, ⟨567, true, (118287/1000000)⟩, ⟨467, true, (204477/1000000)⟩, ⟨13, true, (326967/1000000)⟩, ⟨234, true, (56369/200000)⟩, ⟨469, true, (105351/250000)⟩, ⟨127, false, (7861/20000)⟩, ⟨237, true, (8157/25000)⟩, ⟨248, true, (125759/1000000)⟩, ⟨14, true, (45387/125000)⟩, ⟨24, true, (4047/10000)⟩, ⟨14, false, (720851/1000000)⟩, ⟨279, true, (133551/1000000)⟩, ⟨47, true, (129129/1000000)⟩, ⟨367, true, (27487/200000)⟩, ⟨39, true, (347067/1000000)⟩, ⟨136, true, (12253/62500)⟩, ⟨689, true, (199837/1000000)⟩, ⟨149, true, (98337/1000000)⟩, ⟨479, true, (123959/1000000)⟩, ⟨129, true, (20441/200000)⟩, ⟨138, true, (120639/1000000)⟩, ⟨126, true, (139939/1000000)⟩, ⟨569, true, (169993/500000)⟩, ⟨247, false, (589883/1000000)⟩, ⟨17, true, (140967/1000000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 22, 23, 24, 26, 28, 31, 34, 37, 42, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [25, 3, 50, 52, 60, 10, 26], ⟨16, true, (28629/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,3, false⟩, [26, 4, 51, 53, 6, 9], ⟨236, true, (23969/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [27, 5, 52, 54, 53, 15], ⟨269, true, (13047/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,1, true⟩, [28, 6, 53, 55, 37, 51, 49], ⟨136, false, (370309/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [35, 10, 1, 56, 36, 23], ⟨146, false, (642591/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [36, 11, 2, 57, 36], ⟨469, false, (26121/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 7, 9, 47, 48, 45, 30], ⟨579, true, (25749/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 44, 27, 10, 17, 6, 62], ⟨17, true, (17623/125000)⟩⟩]
def state56 : List Endpoint := [⟨17, true, (17623/125000)⟩, ⟨579, true, (25749/200000)⟩, ⟨469, false, (26121/40000)⟩, ⟨146, false, (642591/1000000)⟩, ⟨136, false, (370309/1000000)⟩, ⟨269, true, (13047/100000)⟩, ⟨236, true, (23969/250000)⟩, ⟨16, true, (28629/200000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [2, 45, 28, 11, 61, 31, 29], ⟨127, true, (193647/1000000)⟩⟩, ⟨.polynomial 40, [23, 1, 50], ⟨14, true, (363113/1000000)⟩⟩, ⟨.polynomial 41, [66, 2, 50], ⟨15, true, (40873/125000)⟩⟩, ⟨.polynomial 42, [9, 34, 28], ⟨123, true, (431863/1000000)⟩⟩, ⟨.polynomial 65, [10, 62, 27], ⟨237, true, (326311/1000000)⟩⟩, ⟨.polynomial 2, [45, 4, 54], ⟨247, false, (73731/125000)⟩⟩, ⟨.polynomial 43, [66, 64, 17], ⟨247, true, (390477/1000000)⟩⟩, ⟨.polynomial 44, [64, 12, 33], ⟨289, true, (423307/1000000)⟩⟩]
def state57 : List Endpoint := [⟨289, true, (423307/1000000)⟩, ⟨247, true, (390477/1000000)⟩, ⟨247, false, (73731/125000)⟩, ⟨237, true, (326311/1000000)⟩, ⟨123, true, (431863/1000000)⟩, ⟨15, true, (40873/125000)⟩, ⟨14, true, (363113/1000000)⟩, ⟨127, true, (193647/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 45, [18, 9, 53], ⟨569, true, (5313/15625)⟩⟩, ⟨.polynomial 6, [28, 38, 77, 68, 49], ⟨29, true, (120827/1000000)⟩⟩, ⟨.polynomial 66, [23, 68, 5, 70, 4], ⟨236, true, (47943/500000)⟩⟩, ⟨.polynomial 9, [72, 69, 71, 10, 5], ⟨126, true, (139953/1000000)⟩⟩, ⟨.polynomial 10, [72, 33, 71, 70, 6], ⟨269, true, (65239/500000)⟩⟩, ⟨.polynomial 57, [25, 21, 79, 43, 17], ⟨38, true, (28757/250000)⟩⟩, ⟨.polynomial 12, [27, 63, 7, 70, 54], ⟨347, true, (109491/500000)⟩⟩, ⟨.polynomial 69, [76, 66, 32, 68, 56], ⟨148, true, (116049/1000000)⟩⟩]
def state58 : List Endpoint := [⟨148, true, (116049/1000000)⟩, ⟨347, true, (109491/500000)⟩, ⟨38, true, (28757/250000)⟩, ⟨269, true, (65239/500000)⟩, ⟨126, true, (139953/1000000)⟩, ⟨236, true, (47943/500000)⟩, ⟨29, true, (120827/1000000)⟩, ⟨569, true, (5313/15625)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 15, [84, 43, 79, 77, 36], ⟨129, true, (51111/500000)⟩⟩, ⟨.polynomial 67, [10, 63, 38, 66, 32], ⟨479, true, (12399/100000)⟩⟩, ⟨.polynomial 16, [77, 65, 1, 68, 56], ⟨149, true, (98339/1000000)⟩⟩, ⟨.polynomial 50, [76, 43, 11, 85, 6, 5, 63], ⟨689, true, (39987/200000)⟩⟩, ⟨.polynomial 19, [33, 27, 76, 87, 81, 86, 62], ⟨46, true, (218727/1000000)⟩⟩, ⟨.polynomial 51, [33, 81, 28, 34, 87, 82, 64], ⟨136, true, (196079/1000000)⟩⟩, ⟨.polynomial 60, [0, 15, 31, 35, 76, 82, 62], ⟨367, true, (68739/500000)⟩⟩, ⟨.polynomial 20, [88, 44, 75, 13, 87, 82, 61], ⟨47, true, (64567/500000)⟩⟩]
def state59 : List Endpoint := [⟨47, true, (64567/500000)⟩, ⟨367, true, (68739/500000)⟩, ⟨136, true, (196079/1000000)⟩, ⟨46, true, (218727/1000000)⟩, ⟨689, true, (39987/200000)⟩, ⟨149, true, (98339/1000000)⟩, ⟨479, true, (12399/100000)⟩, ⟨129, true, (51111/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨47, true, (64567/500000)⟩, ⟨367, true, (68739/500000)⟩, ⟨136, true, (196079/1000000)⟩, ⟨46, true, (218727/1000000)⟩, ⟨689, true, (39987/200000)⟩, ⟨149, true, (98339/1000000)⟩, ⟨479, true, (12399/100000)⟩, ⟨148, true, (116049/1000000)⟩, ⟨347, true, (109491/500000)⟩, ⟨269, true, (65239/500000)⟩, ⟨126, true, (139953/1000000)⟩, ⟨236, true, (47943/500000)⟩, ⟨569, true, (5313/15625)⟩, ⟨247, true, (390477/1000000)⟩, ⟨247, false, (73731/125000)⟩, ⟨123, true, (431863/1000000)⟩, ⟨15, true, (40873/125000)⟩, ⟨14, true, (363113/1000000)⟩, ⟨127, true, (193647/1000000)⟩, ⟨17, true, (17623/125000)⟩, ⟨579, true, (25749/200000)⟩, ⟨146, false, (642591/1000000)⟩, ⟨16, true, (28629/200000)⟩, ⟨467, true, (204477/1000000)⟩, ⟨234, true, (56369/200000)⟩, ⟨24, true, (4047/10000)⟩, ⟨14, false, (720851/1000000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 15, 17, 18, 20, 21, 22, 23, 24, 25, 27, 31, 35, 37, 43, 44, 59, 60, 61, 63, 64, 66, 68, 69, 70, 71, 72, 73, 74, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 24, [45, 5, 34, 48, 9, 38, 21], ⟨279, true, (33389/250000)⟩⟩, ⟨.polynomial 27, [26, 38, 49, 52, 55, 41, 27], ⟨257, true, (76873/500000)⟩⟩, ⟨.polynomial 62, [26, 39, 45, 0, 17, 42, 33], ⟨357, true, (75087/500000)⟩⟩, ⟨.polynomial 70, [20, 37, 25, 9, 6, 38, 24], ⟨79, true, (27957/250000)⟩⟩, ⟨.polynomial 68, [57, 56, 15], ⟨23, true, (140943/500000)⟩⟩, ⟨.polynomial 31, [5, 24, 43], ⟨14, true, (181559/500000)⟩⟩, ⟨.polynomial 71, [6, 2, 12], ⟨49, true, (45619/125000)⟩⟩, ⟨.polynomial 72, [58, 3, 27], ⟨59, true, (333573/1000000)⟩⟩]
def state60 : List Endpoint := [⟨59, true, (333573/1000000)⟩, ⟨49, true, (45619/125000)⟩, ⟨14, true, (181559/500000)⟩, ⟨23, true, (140943/500000)⟩, ⟨79, true, (27957/250000)⟩, ⟨357, true, (75087/500000)⟩, ⟨257, true, (76873/500000)⟩, ⟨279, true, (33389/250000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 54, [32, 35, 50], ⟨248, true, (25169/200000)⟩⟩, ⟨.polynomial 55, [20, 19, 11], ⟨123, true, (215959/500000)⟩⟩, ⟨.polynomial 64, [21, 55, 11], ⟨237, true, (81591/250000)⟩⟩, ⟨.polynomial 73, [58, 41, 20], ⟨469, false, (653017/1000000)⟩⟩, ⟨.polynomial 35, [56, 21, 16], ⟨289, true, (423413/1000000)⟩⟩, ⟨.polynomial 56, [36, 19, 47], ⟨469, true, (421467/1000000)⟩⟩, ⟨.polynomial 36, [9], ⟨234, true, (140943/500000)⟩⟩, ⟨.polynomial 37, [31], ⟨13, true, (40873/125000)⟩⟩]
def state61 : List Endpoint := [⟨13, true, (40873/125000)⟩, ⟨234, true, (140943/500000)⟩, ⟨469, true, (421467/1000000)⟩, ⟨289, true, (423413/1000000)⟩, ⟨469, false, (653017/1000000)⟩, ⟨237, true, (81591/250000)⟩, ⟨123, true, (215959/500000)⟩, ⟨248, true, (25169/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [49, 27, 68, 69, 16, 29, 24], ⟨467, true, (51123/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [50, 28, 69, 70, 68, 15, 14], ⟨567, true, (118303/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [51, 29, 70, 71, 37, 36, 59], ⟨167, true, (31303/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [51, 21, 29, 30, 10, 61, 26], ⟨468, true, (53053/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [51, 58, 38, 33, 5, 63], ⟨347, true, (218987/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [52, 59, 39, 34, 11, 50], ⟨137, false, (347189/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [36, 5, 67, 69, 76, 16, 41], ⟨16, true, (71577/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,3, false⟩, [37, 6, 68, 70, 8, 12], ⟨236, true, (95901/1000000)⟩⟩]
def state62 : List Endpoint := [⟨236, true, (95901/1000000)⟩, ⟨16, true, (71577/500000)⟩, ⟨137, false, (347189/1000000)⟩, ⟨347, true, (218987/1000000)⟩, ⟨468, true, (53053/500000)⟩, ⟨167, true, (31303/250000)⟩, ⟨567, true, (118303/1000000)⟩, ⟨467, true, (51123/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨236, true, (95901/1000000)⟩, ⟨16, true, (71577/500000)⟩, ⟨137, false, (347189/1000000)⟩, ⟨347, true, (218987/1000000)⟩, ⟨468, true, (53053/500000)⟩, ⟨167, true, (31303/250000)⟩, ⟨567, true, (118303/1000000)⟩, ⟨467, true, (51123/250000)⟩, ⟨13, true, (40873/125000)⟩, ⟨469, true, (421467/1000000)⟩, ⟨289, true, (423413/1000000)⟩, ⟨469, false, (653017/1000000)⟩, ⟨237, true, (81591/250000)⟩, ⟨123, true, (215959/500000)⟩, ⟨59, true, (333573/1000000)⟩, ⟨49, true, (45619/125000)⟩, ⟨14, true, (181559/500000)⟩, ⟨23, true, (140943/500000)⟩, ⟨357, true, (75087/500000)⟩, ⟨279, true, (33389/250000)⟩, ⟨136, true, (196079/1000000)⟩, ⟨149, true, (98339/1000000)⟩, ⟨479, true, (12399/100000)⟩, ⟨269, true, (65239/500000)⟩, ⟨569, true, (5313/15625)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 23, 26, 29, 30, 33, 36, 51, 52, 54, 55, 58, 59, 60, 62, 63, 66, 69, 70, 71, 73, 74, 75, 76, 78] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [27, 9, 23, 37, 28, 21], ⟨146, false, (321291/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 6, 8, 33, 34, 32, 25], ⟨579, true, (8047/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [13, 31, 24, 9, 18, 3, 41], ⟨17, true, (140991/1000000)⟩⟩]
def state63 : List Endpoint := [⟨17, true, (140991/1000000)⟩, ⟨579, true, (8047/62500)⟩, ⟨146, false, (321291/500000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-140943/500000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-40873/125000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-45619/125000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-333573/1000000),[])]
def factor5 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-215959/500000),[])]
def factor8 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-423413/1000000),[])]
def factor9 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor10 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-95901/1000000),[])]
def factor13 : Polynomial := [(-1,[2, 7]), (1,[1, 7]), ((247407/1000000),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-53053/500000),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-5313/15625),[])]
def factor16 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-71577/500000),[])]
def factor17 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-196079/1000000),[])]
def factor18 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-65239/500000),[])]
def factor19 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-81591/250000),[])]
def factor20 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-8047/62500),[])]
def factor21 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-140991/1000000),[])]
def factor22 : Polynomial := [(-1,[2, 9]), (-1,[5, 8]), (1,[2, 5]), ((347189/1000000),[])]
def factor23 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-218987/1000000),[])]
def factor24 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-75087/500000),[])]
def factor25 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-33389/250000),[])]
def factor26 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-118303/1000000),[])]
def factor28 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[5]),(-1,[3])]
def factor33 : Polynomial := [(1,[2]),(-1,[4])]
def factor34 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation41
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation41
def factor41 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation42
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation42
def factor42 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor43 : Polynomial := [(-1,[2, 11]), (1,[1, 11]), ((249/1000),[])]
def factor44 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-93/1000),[])]
def factor45 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state63, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (140943/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((140943/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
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
  · have he := hb (⟨13, true, (40873/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((40873/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (45619/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((45619/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (333573/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((333573/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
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
  · have he := hb (⟨123, true, (215959/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((215959/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (423413/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((423413/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (95901/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((95901/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, false, (247407/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,3,6)) ≤ (((247407/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (53053/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((53053/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (5313/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((5313/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (71577/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((71577/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (196079/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((196079/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (65239/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((65239/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (81591/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((81591/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (8047/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((8047/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (140991/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((140991/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, false, (347189/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,1,7)) ≤ (((347189/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (218987/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((218987/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (75087/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((75087/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (33389/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((33389/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (118303/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((118303/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation41.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation41.rel.index facts true).getD [] = (CoordinateRelation41.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation41.rel.terms) hs (by decide +kernel) hr
    unfold factor41
    norm_num [CoordinateRelation41.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation42.terms (by simpa [CoordinateRelation42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation42.terms) hs (by decide +kernel) hr
    unfold factor42
    norm_num [CoordinateRelation42.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨238, false, (249/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,3,8)) ≤ (((249/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((105369/250000),(86343/200000)), ((207323/1000000),(50697/200000)), ((426609/500000),(871717/1000000)), ((701451/1000000),(864727/1000000)), ((849857/1000000),(13636/15625)), ((49427/62500),(860231/1000000)), ((352527/1000000),(364841/1000000)), ((144343/1000000),(75221/500000)), ((88623/250000),(23019/62500)), ((189969/250000),(769117/1000000)), ((238021/250000),1), ((139769/1000000),(363209/1000000)), ((207323/1000000),(295461/1000000)), ((955223/1000000),1)]

def box0 : Box := [((93589/250000),(125859/250000)), ((23151/125000),(193377/500000)), ((651183/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((149483/200000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(93589/250000)⟩, ⟨0,1,false,(193377/500000)⟩, ⟨0,2,true,(306623/500000)⟩, ⟨1,1,true,(23151/125000)⟩, ⟨1,5,true,(307409/500000)⟩, ⟨2,0,false,(125859/250000)⟩, ⟨2,2,true,(651183/1000000)⟩, ⟨2,5,true,(149483/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((93589/250000),(125859/250000)), ((23151/125000),(76743/200000)), ((677987/1000000),(220/251)), ((23343/55000),(220/251)), ((656673/1000000),(220/251)), ((149483/200000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((134531/1000000),(31657/55000)), ((23151/125000),(343327/1000000)), ((843091/1000000),1)]
def cutGroup1 : List Cut := [⟨3,13,true,(74549/100000)⟩, ⟨4,4,true,(656673/1000000)⟩, ⟨4,12,false,(343327/1000000)⟩, ⟨4,13,true,(843091/1000000)⟩, ⟨5,12,true,(23151/125000)⟩, ⟨6,11,true,(134531/1000000)⟩, ⟨7,1,false,(76743/200000)⟩, ⟨7,2,true,(677987/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((93589/250000),(125859/250000)), ((23151/125000),(76743/200000)), ((677987/1000000),(874657/1000000)), ((23343/55000),(220/251)), ((656673/1000000),(220/251)), ((149483/200000),(865469/1000000)), ((31/251),(220/251)), ((69549/500000),(840743/1000000)), ((31/251),(220/251)), ((31/251),(220/251)), ((208379/250000),1), ((134531/1000000),(31657/55000)), ((23151/125000),(343327/1000000)), ((226723/250000),1)]
def cutGroup2 : List Cut := [⟨8,10,true,(608621/1000000)⟩, ⟨9,13,true,(843781/1000000)⟩, ⟨10,2,false,(874657/1000000)⟩, ⟨10,10,true,(208379/250000)⟩, ⟨11,5,false,(865469/1000000)⟩, ⟨11,13,true,(226723/250000)⟩, ⟨12,7,true,(69549/500000)⟩, ⟨13,7,false,(840743/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((93589/250000),(125859/250000)), ((23151/125000),(76743/200000)), ((677987/1000000),(874657/1000000)), ((23343/55000),(220/251)), ((656673/1000000),(220/251)), ((149483/200000),(865469/1000000)), ((157843/500000),(20301/40000)), ((69549/500000),(70573/200000)), ((31/251),(220/251)), ((473369/1000000),(813751/1000000)), ((208379/250000),1), ((134531/1000000),(31657/55000)), ((23151/125000),(343327/1000000)), ((226723/250000),1)]
def cutGroup3 : List Cut := [⟨14,6,false,(873073/1000000)⟩, ⟨15,7,false,(508117/1000000)⟩, ⟨16,6,true,(9109/31250)⟩, ⟨17,6,false,(20301/40000)⟩, ⟨17,7,false,(70573/200000)⟩, ⟨18,6,true,(157843/500000)⟩, ⟨19,9,true,(473369/1000000)⟩, ⟨20,9,false,(813751/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((93589/250000),(125859/250000)), ((23151/125000),(76743/200000)), ((677987/1000000),(874657/1000000)), ((23343/55000),(220/251)), ((656673/1000000),(220/251)), ((149483/200000),(865469/1000000)), ((161161/500000),(20301/40000)), ((69549/500000),(70573/200000)), ((322897/1000000),(329627/500000)), ((473369/1000000),(813751/1000000)), ((208379/250000),1), ((134531/1000000),(31657/55000)), ((23151/125000),(343327/1000000)), ((226723/250000),1)]
def cutGroup4 : List Cut := [⟨21,8,true,(71771/250000)⟩, ⟨22,8,false,(39871/50000)⟩, ⟨23,8,false,(24357/31250)⟩, ⟨24,8,false,(362989/500000)⟩, ⟨25,8,true,(79691/250000)⟩, ⟨26,6,true,(161161/500000)⟩, ⟨27,8,false,(329627/500000)⟩, ⟨28,8,true,(322897/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((194323/500000),(241637/500000)), ((23151/125000),(76743/200000)), ((361399/500000),(874657/1000000)), ((23343/55000),(220/251)), ((363877/500000),(220/251)), ((149483/200000),(865469/1000000)), ((161161/500000),(430473/1000000)), ((69549/500000),(70573/200000)), ((322897/1000000),(52409/125000)), ((142189/200000),(389869/500000)), ((208379/250000),1), ((134531/1000000),(31657/55000)), ((23151/125000),(343327/1000000)), ((226723/250000),1)]
def cutGroup5 : List Cut := [⟨29,9,false,(389869/500000)⟩, ⟨30,0,false,(241637/500000)⟩, ⟨30,4,true,(363877/500000)⟩, ⟨30,8,false,(52409/125000)⟩, ⟨30,9,true,(142189/200000)⟩, ⟨31,0,true,(194323/500000)⟩, ⟨31,2,true,(361399/500000)⟩, ⟨31,6,false,(430473/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((194323/500000),(241637/500000)), ((23151/125000),(76743/200000)), ((363877/500000),(13636/15625)), ((119123/250000),(865469/1000000)), ((363877/500000),(874657/1000000)), ((149483/200000),(865469/1000000)), ((161161/500000),(430473/1000000)), ((69549/500000),(39771/200000)), ((322897/1000000),(52409/125000)), ((142189/200000),(389869/500000)), ((208379/250000),1), ((13489/100000),(523867/1000000)), ((23151/125000),(343327/1000000)), ((226723/250000),1)]
def cutGroup6 : List Cut := [⟨31,7,false,(39771/200000)⟩, ⟨32,3,false,(865469/1000000)⟩, ⟨33,2,true,(363877/500000)⟩, ⟨33,4,false,(874657/1000000)⟩, ⟨34,11,true,(13489/100000)⟩, ⟨35,2,false,(13636/15625)⟩, ⟨35,3,true,(119123/250000)⟩, ⟨35,11,false,(523867/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((194323/500000),(113807/250000)), ((12209/62500),(76743/200000)), ((363877/500000),(13636/15625)), ((119123/250000),(864727/1000000)), ((388829/500000),(13636/15625)), ((149483/200000),(864727/1000000)), ((161161/500000),(430473/1000000)), ((69549/500000),(39771/200000)), ((322897/1000000),(52409/125000)), ((142189/200000),(389869/500000)), ((208379/250000),1), ((13489/100000),(523867/1000000)), ((12209/62500),(343327/1000000)), ((466709/500000),1)]
def cutGroup7 : List Cut := [⟨36,4,false,(13636/15625)⟩, ⟨37,3,false,(864727/1000000)⟩, ⟨38,5,false,(864727/1000000)⟩, ⟨39,12,true,(12209/62500)⟩, ⟨40,1,true,(12209/62500)⟩, ⟨41,0,false,(113807/250000)⟩, ⟨41,4,true,(388829/500000)⟩, ⟨41,13,true,(466709/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((416153/1000000),(113807/250000)), ((207323/1000000),(50697/200000)), ((814563/1000000),(13636/15625)), ((119123/250000),(864727/1000000)), ((388829/500000),(13636/15625)), ((49427/62500),(864727/1000000)), ((161161/500000),(430473/1000000)), ((69549/500000),(39771/200000)), ((322897/1000000),(52409/125000)), ((142189/200000),(389869/500000)), ((208379/250000),1), ((13489/100000),(523867/1000000)), ((12209/62500),(37671/125000)), ((466709/500000),1)]
def cutGroup8 : List Cut := [⟨42,2,true,(388829/500000)⟩, ⟨0,0,true,(416153/1000000)⟩, ⟨0,1,false,(50697/200000)⟩, ⟨0,2,true,(814563/1000000)⟩, ⟨1,1,true,(207323/1000000)⟩, ⟨1,5,true,(391519/500000)⟩, ⟨2,5,true,(49427/62500)⟩, ⟨4,12,false,(37671/125000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((416153/1000000),(113807/250000)), ((207323/1000000),(50697/200000)), ((814563/1000000),(871717/1000000)), ((641287/1000000),(864727/1000000)), ((388829/500000),(13636/15625)), ((49427/62500),(860231/1000000)), ((161161/500000),(430473/1000000)), ((69549/500000),(39771/200000)), ((322897/1000000),(52409/125000)), ((142189/200000),(389869/500000)), ((238021/250000),1), ((139769/1000000),(363209/1000000)), ((207323/1000000),(37671/125000)), ((466709/500000),1)]
def cutGroup9 : List Cut := [⟨5,12,true,(207323/1000000)⟩, ⟨6,11,true,(139769/1000000)⟩, ⟨43,11,false,(443789/1000000)⟩, ⟨10,2,false,(871717/1000000)⟩, ⟨10,3,true,(641287/1000000)⟩, ⟨10,10,true,(238021/250000)⟩, ⟨10,11,false,(363209/1000000)⟩, ⟨11,5,false,(860231/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((416153/1000000),(113807/250000)), ((207323/1000000),(50697/200000)), ((814563/1000000),(871717/1000000)), ((641287/1000000),(864727/1000000)), ((388829/500000),(13636/15625)), ((49427/62500),(860231/1000000)), ((337801/1000000),(430473/1000000)), ((144343/1000000),(39771/200000)), ((340879/1000000),(52409/125000)), ((142189/200000),(19331/25000)), ((238021/250000),1), ((139769/1000000),(363209/1000000)), ((207323/1000000),(37671/125000)), ((955223/1000000),1)]
def cutGroup10 : List Cut := [⟨11,13,true,(59193/62500)⟩, ⟨12,7,true,(144343/1000000)⟩, ⟨16,6,true,(161181/500000)⟩, ⟨18,6,true,(337801/1000000)⟩, ⟨44,8,true,(329517/1000000)⟩, ⟨44,9,false,(19331/25000)⟩, ⟨44,13,true,(955223/1000000)⟩, ⟨25,8,true,(340879/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((416153/1000000),(86343/200000)), ((207323/1000000),(50697/200000)), ((814563/1000000),(871717/1000000)), ((701451/1000000),(864727/1000000)), ((849857/1000000),(13636/15625)), ((49427/62500),(860231/1000000)), ((352527/1000000),(430473/1000000)), ((144343/1000000),(39771/200000)), ((88623/250000),(23019/62500)), ((142189/200000),(769117/1000000)), ((238021/250000),1), ((139769/1000000),(363209/1000000)), ((207323/1000000),(295461/1000000)), ((955223/1000000),1)]
def cutGroup11 : List Cut := [⟨26,6,true,(352527/1000000)⟩, ⟨28,8,true,(88623/250000)⟩, ⟨28,12,false,(295461/1000000)⟩, ⟨29,3,true,(701451/1000000)⟩, ⟨29,9,false,(769117/1000000)⟩, ⟨30,0,false,(86343/200000)⟩, ⟨30,4,true,(849857/1000000)⟩, ⟨30,8,false,(23019/62500)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨30,9,true,(189969/250000)⟩, ⟨31,0,true,(105369/250000)⟩, ⟨31,2,true,(426609/500000)⟩, ⟨31,6,false,(364841/1000000)⟩, ⟨31,7,false,(75221/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state63, e.Holds (areaVars W)) :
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
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state63, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor45.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor45 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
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
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  exact coordinate_false p hs hstate63

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmpmp
