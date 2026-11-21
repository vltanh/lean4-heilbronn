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

/-! The scalar contradiction of the BC/FS route rpmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmpmm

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (7,4,2) false, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (6,8,0) true, Bracket.fact (7,2,1) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (6,0,9) false, Bracket.fact (6,0,4) false, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) false, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) false :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (1,6,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (6,0,4) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 4, .hull 5, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .central false, .hull 3, .hull 4, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨2, .central false, .hull 4, .hull 6, false, false⟩, ⟨4, .central false, .hull 2, .hull 4, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (6,8,0) true) :: (Bracket.fact (7,2,1) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨0, .hull 3, .central false, .hull 2, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht8 (by rfl)
  let tb20 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (7,4,2) false) :: tb16
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central true, .hull 3, .hull 4, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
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
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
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
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,3,4,1,6⟩
def clause : Clause := [[(1,[234, 126]), (-1,[123, 246]), (-1,[236, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,4,6⟩
def clause : Clause := [[(1,[23, 346]), (-1,[34, 236]), (-1,[36, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,6⟩
def clause : Clause := [[(1,[23, 356]), (-1,[35, 236]), (-1,[36, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (-1,[137, 45]), (1,[347, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (-1,[124, 36]), (1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 3 6 0 2 4 1
def clause : Clause := [[(1,[24, 136]), (-1,[124, 36]), (-1,[14, 236]), (-1,[12, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 3 7 0 2 4 1
def clause : Clause := [[(-1,[24, 137]), (1,[124, 37]), (-1,[14, 237]), (-1,[12, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 5 7 0 2 3 1
def clause : Clause := [[(-1,[23, 157]), (-1,[123, 57]), (1,[13, 257]), (-1,[12, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C15

namespace C16
def terms : SignedPoly := [((249/1000),[]), (-1,[(2,3,8)])]
def clause : Clause := [(terms.index facts).getD []]
end C16

namespace C17
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C17

namespace C18
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨3,0,2,1,6⟩
def clause : Clause := [[(1,[23, 136]), (-1,[13, 236]), (-1,[36, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨3,0,2,1,7⟩
def clause : Clause := [[(-1,[23, 137]), (-1,[13, 237]), (1,[37, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 6 0 3 4 1
def clause : Clause := [[(1,[34, 126]), (-1,[134, 26]), (-1,[14, 236]), (-1,[13, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 6 0 2 3 1
def clause : Clause := [[(-1,[23, 146]), (1,[123, 46]), (-1,[13, 246]), (-1,[12, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [[(-1,[23]), (-1,[13]), (1,[12]), (1,[123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.quad (2,3,8,4) [6] false
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 5 6 0 2 3 1
def clause : Clause := [[(-1,[23, 156]), (1,[123, 56]), (-1,[13, 256]), (-1,[12, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 7 9 0 5 1 6
def clause : Clause := [[(-1,[15, 679]), (1,[156, 79]), (-1,[16, 579]), (-1,[56, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    signed_clause hs C15.terms (by simpa [C15.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C16.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 1) (by decide) hO
      change sarea (W 2) (W 3) (W 8) < 249/1000 at hcap
      norm_num [C16.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C17.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C17.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [58, 50, 57, 55, 15], ⟨13, true, (170017/1000000)⟩⟩, ⟨.polynomial 1, [59, 38, 58, 45, 9], ⟨24, true, (21873/100000)⟩⟩, ⟨.polynomial 2, [44, 38, 43, 39, 12], ⟨126, true, (99119/1000000)⟩⟩, ⟨.polynomial 3, [61, 35, 2, 47, 11], ⟨34, true, (251287/1000000)⟩⟩, ⟨.polynomial 4, [0, 45, 58, 48, 21], ⟨346, true, (28447/250000)⟩⟩, ⟨.polynomial 5, [60, 46, 59, 48, 22], ⟨356, true, (75469/500000)⟩⟩, ⟨.polynomial 6, [38, 55, 30, 61, 35, 59, 17], ⟨347, true, (569/4000)⟩⟩, ⟨.polynomial 7, [51, 54, 39, 63, 44, 61, 15], ⟨46, true, (39731/250000)⟩⟩]
def state0 : List Endpoint := [⟨46, true, (39731/250000)⟩, ⟨347, true, (569/4000)⟩, ⟨356, true, (75469/500000)⟩, ⟨346, true, (28447/250000)⟩, ⟨34, true, (251287/1000000)⟩, ⟨126, true, (99119/1000000)⟩, ⟨24, true, (21873/100000)⟩, ⟨13, true, (170017/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [45, 62, 60, 49, 65, 3, 24], ⟨136, true, (22029/200000)⟩⟩, ⟨.polynomial 9, [7, 38, 61, 49, 66, 2, 16], ⟨37, true, (127111/1000000)⟩⟩, ⟨.polynomial 10, [65, 34, 59, 42, 0, 37, 22], ⟨357, true, (62843/500000)⟩⟩, ⟨.polynomial 11, [69, 33, 53, 60, 68, 0, 24], ⟨257, true, (96339/1000000)⟩⟩, ⟨.polynomial 12, [53, 48, 7], ⟨234, true, (74947/250000)⟩⟩, ⟨.polynomial 13, [54, 48, 7], ⟨235, true, (168469/500000)⟩⟩, ⟨.polynomial 14, [55, 11, 5], ⟨123, true, (37783/125000)⟩⟩, ⟨.polynomial 15, [65], ⟨13, true, (279/1000)⟩⟩]
def state1 : List Endpoint := [⟨13, true, (279/1000)⟩, ⟨123, true, (37783/125000)⟩, ⟨235, true, (168469/500000)⟩, ⟨234, true, (74947/250000)⟩, ⟨257, true, (96339/1000000)⟩, ⟨357, true, (62843/500000)⟩, ⟨37, true, (127111/1000000)⟩, ⟨136, true, (22029/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [], ⟨238, false, (249/1000)⟩⟩, ⟨.polynomial 17, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [35, 59, 72, 74, 14, 5], ⟨346, true, (118249/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,5, false⟩, [36, 60, 73, 75, 74, 5], ⟨356, true, (163371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,1, false⟩, [37, 61, 74, 76, 4, 5], ⟨136, true, (124727/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [38, 62, 75, 77, 74, 59, 54], ⟨456, true, (27891/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [39, 63, 76, 78, 74, 59, 54], ⟨146, true, (341407/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [40, 64, 77, 79, 72, 11, 12], ⟨567, true, (10073/100000)⟩⟩]
def state2 : List Endpoint := [⟨567, true, (10073/100000)⟩, ⟨146, true, (341407/1000000)⟩, ⟨456, true, (27891/200000)⟩, ⟨136, true, (124727/1000000)⟩, ⟨356, true, (163371/1000000)⟩, ⟨346, true, (118249/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [36, 48, 70, 75, 72, 49, 45], ⟨579, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [36, 47, 71, 74, 23, 63, 62], ⟨247, true, (3219/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [37, 48, 72, 75, 82, 61, 23], ⟨267, true, (46931/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, true⟩, [38, 49, 73, 76, 81, 7, 6], ⟨367, true, (53693/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [39, 50, 74, 77, 20, 6, 5], ⟨467, true, (34131/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [39, 10, 65, 70, 86, 13, 81], ⟨16, true, (145419/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [40, 11, 66, 71, 15, 67], ⟨126, true, (102397/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, true⟩, [41, 12, 67, 72, 38, 34], ⟨146, false, (752987/1000000)⟩⟩]
def state3 : List Endpoint := [⟨146, false, (752987/1000000)⟩, ⟨126, true, (102397/1000000)⟩, ⟨16, true, (145419/1000000)⟩, ⟨467, true, (34131/200000)⟩, ⟨367, true, (53693/500000)⟩, ⟨267, true, (46931/500000)⟩, ⟨247, true, (3219/15625)⟩, ⟨579, true, (28993/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 4,9, true⟩, [42, 13, 68, 73, 38, 34], ⟨469, false, (2991/4000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,9, true⟩, [42, 13, 68, 74, 37, 33], ⟨569, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [1, 52, 57, 5, 71, 3, 68], ⟨127, true, (33847/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [1, 53, 10, 11, 85, 5, 80], ⟨17, true, (6421/50000)⟩⟩, ⟨.polynomial 18, [87, 0, 60], ⟨14, true, (15721/50000)⟩⟩, ⟨.polynomial 19, [86, 1, 59], ⟨15, true, (15721/50000)⟩⟩, ⟨.polynomial 20, [79, 74, 19], ⟨234, true, (304249/1000000)⟩⟩, ⟨.polynomial 21, [80, 74, 19], ⟨235, true, (349371/1000000)⟩⟩]
def state4 : List Endpoint := [⟨235, true, (349371/1000000)⟩, ⟨234, true, (304249/1000000)⟩, ⟨15, true, (15721/50000)⟩, ⟨14, true, (15721/50000)⟩, ⟨17, true, (6421/50000)⟩, ⟨127, true, (33847/250000)⟩, ⟨569, false, (659989/1000000)⟩, ⟨469, false, (2991/4000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨235, true, (349371/1000000)⟩, ⟨234, true, (304249/1000000)⟩, ⟨15, true, (15721/50000)⟩, ⟨14, true, (15721/50000)⟩, ⟨17, true, (6421/50000)⟩, ⟨127, true, (33847/250000)⟩, ⟨569, false, (659989/1000000)⟩, ⟨469, false, (2991/4000)⟩, ⟨146, false, (752987/1000000)⟩, ⟨126, true, (102397/1000000)⟩, ⟨467, true, (34131/200000)⟩, ⟨367, true, (53693/500000)⟩, ⟨267, true, (46931/500000)⟩, ⟨247, true, (3219/15625)⟩, ⟨579, true, (28993/250000)⟩, ⟨567, true, (10073/100000)⟩, ⟨456, true, (27891/200000)⟩, ⟨136, true, (124727/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 22, 23, 24, 41, 45, 48, 50, 52, 53, 54, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 81, 85, 89, 91, 93, 94, 95, 96, 97, 98] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 22, [50, 9, 17], ⟨123, true, (80031/250000)⟩⟩, ⟨.polynomial 23, [51, 13, 12], ⟨237, true, (36781/125000)⟩⟩, ⟨.polynomial 24, [15, 7, 37], ⟨124, true, (108601/250000)⟩⟩, ⟨.polynomial 25, [38, 13, 34], ⟨146, true, (71331/200000)⟩⟩, ⟨.polynomial 26, [19, 18, 33], ⟨569, true, (154851/500000)⟩⟩, ⟨.polynomial 1, [64, 2, 63, 6, 28], ⟨24, true, (226509/1000000)⟩⟩, ⟨.polynomial 3, [65, 49, 26, 7, 29], ⟨34, true, (4813/15625)⟩⟩, ⟨.polynomial 4, [0, 57, 62, 8, 35], ⟨346, true, (65691/500000)⟩⟩]
def state5 : List Endpoint := [⟨346, true, (65691/500000)⟩, ⟨34, true, (4813/15625)⟩, ⟨24, true, (226509/1000000)⟩, ⟨569, true, (154851/500000)⟩, ⟨146, true, (71331/200000)⟩, ⟨124, true, (108601/250000)⟩, ⟨237, true, (36781/125000)⟩, ⟨123, true, (80031/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 5, [64, 58, 63, 8, 36], ⟨356, true, (166039/1000000)⟩⟩, ⟨.polynomial 27, [29, 59, 64, 8, 37], ⟨136, true, (128559/1000000)⟩⟩, ⟨.polynomial 28, [69, 50, 30, 8, 33], ⟨37, true, (81851/500000)⟩⟩, ⟨.polynomial 29, [54, 68, 14, 61, 31, 58, 38], ⟨126, true, (112779/1000000)⟩⟩, ⟨.polynomial 10, [68, 47, 64, 55, 1, 50, 37], ⟨357, true, (16461/125000)⟩⟩, ⟨.polynomial 30, [72, 9, 33, 60, 71, 5, 36], ⟨46, true, (208597/1000000)⟩⟩, ⟨.polynomial 11, [73, 47, 13, 66, 72, 1, 40], ⟨257, true, (102979/1000000)⟩⟩, ⟨.polynomial 31, [74, 33, 38], ⟨13, false, (62999/100000)⟩⟩]
def state6 : List Endpoint := [⟨13, false, (62999/100000)⟩, ⟨257, true, (102979/1000000)⟩, ⟨46, true, (208597/1000000)⟩, ⟨357, true, (16461/125000)⟩, ⟨126, true, (112779/1000000)⟩, ⟨37, true, (81851/500000)⟩, ⟨136, true, (128559/1000000)⟩, ⟨356, true, (166039/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 12, [66, 63, 8], ⟨234, true, (158691/500000)⟩⟩, ⟨.polynomial 13, [67, 63, 8], ⟨235, true, (352039/1000000)⟩⟩, ⟨.polynomial 14, [68, 6, 8], ⟨123, true, (167169/500000)⟩⟩, ⟨.polynomial 32, [38], ⟨248, true, (1/5)⟩⟩, ⟨.polynomial 15, [22], ⟨13, true, (15721/50000)⟩⟩, ⟨.polynomial 15, [5], ⟨15, false, (62999/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [50, 72, 77, 79, 15, 5], ⟨346, true, (671/5000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,5, false⟩, [51, 73, 78, 80, 79, 5], ⟨356, true, (166611/1000000)⟩⟩]
def state7 : List Endpoint := [⟨356, true, (166611/1000000)⟩, ⟨346, true, (671/5000)⟩, ⟨15, false, (62999/100000)⟩, ⟨13, true, (15721/50000)⟩, ⟨248, true, (1/5)⟩, ⟨123, true, (167169/500000)⟩, ⟨235, true, (352039/1000000)⟩, ⟨234, true, (158691/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 3,1, false⟩, [52, 74, 79, 81, 3, 5], ⟨136, true, (13921/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [53, 75, 80, 82, 28, 22, 68], ⟨146, true, (363769/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [54, 76, 81, 83, 78, 11, 13], ⟨567, true, (51721/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [55, 77, 82, 84, 31, 32, 67], ⟨167, true, (21939/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [6, 61, 32, 80, 22, 76, 25], ⟨247, true, (105399/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [7, 62, 33, 81, 86, 75, 17], ⟨267, true, (95919/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, true⟩, [8, 63, 34, 82, 85, 6, 5], ⟨367, true, (57413/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [9, 64, 35, 83, 17, 47, 5], ⟨467, true, (7311/40000)⟩⟩]
def state8 : List Endpoint := [⟨467, true, (7311/40000)⟩, ⟨367, true, (57413/500000)⟩, ⟨267, true, (95919/1000000)⟩, ⟨247, true, (105399/500000)⟩, ⟨167, true, (21939/200000)⟩, ⟨567, true, (51721/500000)⟩, ⟨146, true, (363769/1000000)⟩, ⟨136, true, (13921/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨467, true, (7311/40000)⟩, ⟨367, true, (57413/500000)⟩, ⟨267, true, (95919/1000000)⟩, ⟨247, true, (105399/500000)⟩, ⟨167, true, (21939/200000)⟩, ⟨567, true, (51721/500000)⟩, ⟨136, true, (13921/100000)⟩, ⟨356, true, (166611/1000000)⟩, ⟨346, true, (671/5000)⟩, ⟨15, false, (62999/100000)⟩, ⟨13, true, (15721/50000)⟩, ⟨248, true, (1/5)⟩, ⟨13, false, (62999/100000)⟩, ⟨126, true, (112779/1000000)⟩, ⟨569, true, (154851/500000)⟩, ⟨124, true, (108601/250000)⟩, ⟨15, true, (15721/50000)⟩, ⟨14, true, (15721/50000)⟩, ⟨569, false, (659989/1000000)⟩, ⟨469, false, (2991/4000)⟩, ⟨146, false, (752987/1000000)⟩, ⟨456, true, (27891/200000)⟩, ⟨238, false, (249/1000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 16, 20, 27, 29, 34, 35, 38, 39, 40, 48, 51, 53, 54, 55, 56, 57, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [26, 8, 47, 50, 58, 10, 17], ⟨16, true, (155401/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [21, 5, 1, 36, 37, 33, 15], ⟨579, true, (29941/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [21, 32, 36, 2, 17, 15, 47], ⟨127, true, (137921/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [21, 33, 1, 8, 19, 2, 54], ⟨17, true, (33881/250000)⟩⟩, ⟨.polynomial 18, [57, 0, 39], ⟨14, true, (80381/250000)⟩⟩, ⟨.polynomial 19, [57, 1, 38], ⟨15, true, (80381/250000)⟩⟩, ⟨.polynomial 20, [56, 53, 14], ⟨234, true, (1601/5000)⟩⟩, ⟨.polynomial 21, [57, 53, 14], ⟨235, true, (352611/1000000)⟩⟩]
def state9 : List Endpoint := [⟨235, true, (352611/1000000)⟩, ⟨234, true, (1601/5000)⟩, ⟨15, true, (80381/250000)⟩, ⟨14, true, (80381/250000)⟩, ⟨17, true, (33881/250000)⟩, ⟨127, true, (137921/1000000)⟩, ⟨579, true, (29941/250000)⟩, ⟨16, true, (155401/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 22, [58, 21, 14], ⟨123, true, (344989/1000000)⟩⟩, ⟨.polynomial 23, [59, 11, 10], ⟨237, true, (60749/200000)⟩⟩, ⟨.polynomial 24, [13, 7, 45], ⟨124, true, (441719/1000000)⟩⟩, ⟨.polynomial 25, [46, 11, 15], ⟨146, true, (38547/100000)⟩⟩, ⟨.polynomial 26, [17, 10, 42], ⟨569, true, (158103/500000)⟩⟩, ⟨.polynomial 1, [72, 2, 71, 6, 38], ⟨24, true, (231849/1000000)⟩⟩, ⟨.polynomial 3, [73, 57, 24, 7, 39], ⟨34, true, (331959/1000000)⟩⟩, ⟨.polynomial 4, [0, 65, 70, 8, 44], ⟨346, true, (139939/1000000)⟩⟩]
def state10 : List Endpoint := [⟨346, true, (139939/1000000)⟩, ⟨34, true, (331959/1000000)⟩, ⟨24, true, (231849/1000000)⟩, ⟨569, true, (158103/500000)⟩, ⟨146, true, (38547/100000)⟩, ⟨124, true, (441719/1000000)⟩, ⟨237, true, (60749/200000)⟩, ⟨123, true, (344989/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 5, [72, 66, 71, 8, 45], ⟨356, true, (83367/500000)⟩⟩, ⟨.polynomial 27, [27, 67, 72, 8, 46], ⟨136, true, (28299/200000)⟩⟩, ⟨.polynomial 28, [77, 58, 28, 8, 43], ⟨37, true, (92009/500000)⟩⟩, ⟨.polynomial 29, [62, 76, 14, 69, 29, 66, 47], ⟨126, true, (117491/1000000)⟩⟩, ⟨.polynomial 33, [74, 60, 57, 30, 72, 63, 43], ⟨47, true, (95441/1000000)⟩⟩, ⟨.polynomial 10, [77, 56, 73, 64, 2, 59, 48], ⟨357, true, (6751/50000)⟩⟩, ⟨.polynomial 30, [81, 10, 32, 69, 80, 6, 47], ⟨46, true, (9079/40000)⟩⟩, ⟨.polynomial 11, [82, 56, 14, 75, 81, 1, 35], ⟨257, true, (22409/200000)⟩⟩]
def state11 : List Endpoint := [⟨257, true, (22409/200000)⟩, ⟨46, true, (9079/40000)⟩, ⟨357, true, (6751/50000)⟩, ⟨47, true, (95441/1000000)⟩, ⟨126, true, (117491/1000000)⟩, ⟨37, true, (92009/500000)⟩, ⟨136, true, (28299/200000)⟩, ⟨356, true, (83367/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 34, [3, 20, 59], ⟨14, true, (64793/200000)⟩⟩, ⟨.polynomial 12, [75, 72, 9], ⟨234, true, (325939/1000000)⟩⟩, ⟨.polynomial 13, [76, 72, 9], ⟨235, true, (176367/500000)⟩⟩, ⟨.polynomial 14, [77, 7, 9], ⟨123, true, (175993/500000)⟩⟩, ⟨.polynomial 15, [22], ⟨13, true, (80381/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [58, 79, 84, 86, 14, 3], ⟨346, true, (141171/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,5, false⟩, [59, 80, 85, 87, 86, 3], ⟨356, true, (4169/25000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,1, false⟩, [60, 81, 86, 88, 2, 3], ⟨136, true, (144521/1000000)⟩⟩]
def state12 : List Endpoint := [⟨136, true, (144521/1000000)⟩, ⟨356, true, (4169/25000)⟩, ⟨346, true, (141171/1000000)⟩, ⟨13, true, (80381/250000)⟩, ⟨123, true, (175993/500000)⟩, ⟨235, true, (176367/500000)⟩, ⟨234, true, (325939/1000000)⟩, ⟨14, true, (64793/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [61, 82, 87, 89, 84, 8, 10], ⟨567, true, (106103/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [62, 83, 88, 90, 29, 30, 73], ⟨167, true, (111763/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [43, 67, 30, 86, 20, 82, 23], ⟨247, true, (106333/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [44, 68, 31, 87, 92, 81, 15], ⟨267, true, (19323/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, true⟩, [45, 69, 32, 88, 91, 5, 4], ⟨367, true, (14559/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [46, 70, 33, 89, 14, 58, 25], ⟨467, true, (188691/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [64, 8, 85, 88, 96, 9, 13], ⟨16, true, (157747/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [59, 5, 1, 74, 75, 71, 26], ⟨579, true, (120567/1000000)⟩⟩]
def state13 : List Endpoint := [⟨579, true, (120567/1000000)⟩, ⟨16, true, (157747/1000000)⟩, ⟨467, true, (188691/1000000)⟩, ⟨367, true, (14559/125000)⟩, ⟨267, true, (19323/200000)⟩, ⟨247, true, (106333/500000)⟩, ⟨167, true, (111763/1000000)⟩, ⟨567, true, (106103/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨579, true, (120567/1000000)⟩, ⟨16, true, (157747/1000000)⟩, ⟨467, true, (188691/1000000)⟩, ⟨367, true, (14559/125000)⟩, ⟨267, true, (19323/200000)⟩, ⟨247, true, (106333/500000)⟩, ⟨167, true, (111763/1000000)⟩, ⟨567, true, (106103/1000000)⟩, ⟨136, true, (144521/1000000)⟩, ⟨356, true, (4169/25000)⟩, ⟨346, true, (141171/1000000)⟩, ⟨13, true, (80381/250000)⟩, ⟨47, true, (95441/1000000)⟩, ⟨126, true, (117491/1000000)⟩, ⟨124, true, (441719/1000000)⟩, ⟨15, true, (80381/250000)⟩, ⟨15, false, (62999/100000)⟩, ⟨248, true, (1/5)⟩, ⟨13, false, (62999/100000)⟩, ⟨569, false, (659989/1000000)⟩, ⟨469, false, (2991/4000)⟩, ⟨146, false, (752987/1000000)⟩, ⟨456, true, (27891/200000)⟩, ⟨238, false, (249/1000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 19, 20, 29, 34, 49, 51, 52, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [20, 31, 35, 2, 14, 13, 46], ⟨127, true, (139417/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [20, 32, 1, 8, 16, 2, 53], ⟨17, true, (137029/1000000)⟩⟩, ⟨.polynomial 18, [14, 0, 38], ⟨14, true, (32547/100000)⟩⟩, ⟨.polynomial 19, [56, 1, 37], ⟨15, true, (323029/1000000)⟩⟩, ⟨.polynomial 20, [55, 52, 14], ⟨234, true, (327171/1000000)⟩⟩, ⟨.polynomial 21, [56, 52, 14], ⟨235, true, (8819/25000)⟩⟩, ⟨.polynomial 22, [57, 19, 14], ⟨123, true, (88753/250000)⟩⟩, ⟨.polynomial 23, [58, 11, 10], ⟨237, true, (306087/1000000)⟩⟩]
def state14 : List Endpoint := [⟨237, true, (306087/1000000)⟩, ⟨123, true, (88753/250000)⟩, ⟨235, true, (8819/25000)⟩, ⟨234, true, (327171/1000000)⟩, ⟨15, true, (323029/1000000)⟩, ⟨14, true, (32547/100000)⟩, ⟨17, true, (137029/1000000)⟩, ⟨127, true, (139417/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 24, [13, 7, 44], ⟨124, true, (445083/1000000)⟩⟩, ⟨.polynomial 25, [45, 11, 15], ⟨146, true, (196727/500000)⟩⟩, ⟨.polynomial 26, [17, 10, 41], ⟨569, true, (31967/100000)⟩⟩, ⟨.polynomial 1, [70, 2, 69, 6, 37], ⟨24, true, (234253/1000000)⟩⟩, ⟨.polynomial 3, [71, 56, 23, 7, 38], ⟨34, true, (169401/500000)⟩⟩, ⟨.polynomial 4, [0, 64, 68, 8, 43], ⟨346, true, (17863/125000)⟩⟩, ⟨.polynomial 5, [70, 65, 69, 8, 44], ⟨356, true, (83383/500000)⟩⟩, ⟨.polynomial 27, [26, 66, 70, 8, 45], ⟨136, true, (14517/100000)⟩⟩]
def state15 : List Endpoint := [⟨136, true, (14517/100000)⟩, ⟨356, true, (83383/500000)⟩, ⟨346, true, (17863/125000)⟩, ⟨34, true, (169401/500000)⟩, ⟨24, true, (234253/1000000)⟩, ⟨569, true, (31967/100000)⟩, ⟨146, true, (196727/500000)⟩, ⟨124, true, (445083/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 28, [75, 57, 27, 8, 42], ⟨37, true, (188429/1000000)⟩⟩, ⟨.polynomial 29, [61, 74, 14, 68, 28, 65, 46], ⟨126, true, (23743/200000)⟩⟩, ⟨.polynomial 33, [72, 59, 56, 29, 71, 62, 42], ⟨47, true, (19239/200000)⟩⟩, ⟨.polynomial 10, [75, 55, 72, 63, 2, 58, 47], ⟨357, true, (2121/15625)⟩⟩, ⟨.polynomial 30, [79, 10, 31, 68, 78, 6, 46], ⟨46, true, (231769/1000000)⟩⟩, ⟨.polynomial 11, [80, 55, 14, 74, 79, 1, 39], ⟨257, true, (3551/31250)⟩⟩, ⟨.polynomial 34, [3, 20, 58], ⟨14, true, (20389/62500)⟩⟩, ⟨.polynomial 12, [74, 71, 9], ⟨234, true, (41113/125000)⟩⟩]
def state16 : List Endpoint := [⟨234, true, (41113/125000)⟩, ⟨14, true, (20389/62500)⟩, ⟨257, true, (3551/31250)⟩, ⟨46, true, (231769/1000000)⟩, ⟨357, true, (2121/15625)⟩, ⟨47, true, (19239/200000)⟩, ⟨126, true, (23743/200000)⟩, ⟨37, true, (188429/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 13, [75, 71, 9], ⟨235, true, (176383/500000)⟩⟩, ⟨.polynomial 14, [76, 7, 9], ⟨123, true, (71377/200000)⟩⟩, ⟨.polynomial 15, [22], ⟨13, true, (323029/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [57, 78, 82, 84, 14, 3], ⟨346, true, (5731/40000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,5, false⟩, [58, 79, 83, 85, 84, 3], ⟨356, true, (166767/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,1, false⟩, [59, 80, 84, 86, 2, 3], ⟨136, true, (29179/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [60, 81, 85, 87, 83, 8, 10], ⟨567, true, (106599/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [61, 82, 86, 88, 29, 30, 72], ⟨167, true, (112407/1000000)⟩⟩]
def state17 : List Endpoint := [⟨167, true, (112407/1000000)⟩, ⟨567, true, (106599/1000000)⟩, ⟨136, true, (29179/200000)⟩, ⟨356, true, (166767/1000000)⟩, ⟨346, true, (5731/40000)⟩, ⟨13, true, (323029/1000000)⟩, ⟨123, true, (71377/200000)⟩, ⟨235, true, (176383/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨167, true, (112407/1000000)⟩, ⟨567, true, (106599/1000000)⟩, ⟨136, true, (29179/200000)⟩, ⟨356, true, (166767/1000000)⟩, ⟨346, true, (5731/40000)⟩, ⟨13, true, (323029/1000000)⟩, ⟨14, true, (20389/62500)⟩, ⟨46, true, (231769/1000000)⟩, ⟨47, true, (19239/200000)⟩, ⟨126, true, (23743/200000)⟩, ⟨24, true, (234253/1000000)⟩, ⟨569, true, (31967/100000)⟩, ⟨146, true, (196727/500000)⟩, ⟨124, true, (445083/1000000)⟩, ⟨15, true, (323029/1000000)⟩, ⟨17, true, (137029/1000000)⟩, ⟨15, false, (62999/100000)⟩, ⟨248, true, (1/5)⟩, ⟨13, false, (62999/100000)⟩, ⟨569, false, (659989/1000000)⟩, ⟨469, false, (2991/4000)⟩, ⟨146, false, (752987/1000000)⟩, ⟨456, true, (27891/200000)⟩, ⟨238, false, (249/1000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 9, 11, 13, 14, 20, 21, 22, 23, 28, 30, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [16, 34, 15, 53, 10, 49, 13], ⟨247, true, (106759/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [17, 35, 16, 54, 58, 48, 10], ⟨267, true, (24199/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, true⟩, [18, 36, 17, 55, 57, 5, 4], ⟨367, true, (116853/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [19, 37, 18, 56, 10, 25, 15], ⟨467, true, (95289/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [31, 8, 52, 55, 62, 9, 10], ⟨16, true, (158277/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [26, 5, 1, 41, 42, 38, 16], ⟨579, true, (24199/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [26, 37, 41, 2, 19, 15, 52], ⟨127, true, (139987/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [26, 38, 1, 8, 21, 2, 59], ⟨17, true, (6869/50000)⟩⟩]
def state18 : List Endpoint := [⟨17, true, (6869/50000)⟩, ⟨127, true, (139987/1000000)⟩, ⟨579, true, (24199/200000)⟩, ⟨16, true, (158277/1000000)⟩, ⟨467, true, (95289/500000)⟩, ⟨367, true, (116853/1000000)⟩, ⟨267, true, (24199/250000)⟩, ⟨247, true, (106759/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 18, [16, 0, 44], ⟨14, true, (13063/40000)⟩⟩, ⟨.polynomial 19, [62, 1, 43], ⟨15, true, (16169/50000)⟩⟩, ⟨.polynomial 20, [61, 58, 14], ⟨234, true, (13171/40000)⟩⟩, ⟨.polynomial 21, [62, 58, 14], ⟨235, true, (352767/1000000)⟩⟩, ⟨.polynomial 22, [63, 21, 14], ⟨123, true, (35761/100000)⟩⟩, ⟨.polynomial 23, [64, 11, 10], ⟨237, true, (306649/1000000)⟩⟩, ⟨.polynomial 24, [13, 7, 50], ⟨124, true, (89301/200000)⟩⟩, ⟨.polynomial 25, [51, 11, 15], ⟨146, true, (79197/200000)⟩⟩]
def state19 : List Endpoint := [⟨146, true, (79197/200000)⟩, ⟨124, true, (89301/200000)⟩, ⟨237, true, (306649/1000000)⟩, ⟨123, true, (35761/100000)⟩, ⟨235, true, (352767/1000000)⟩, ⟨234, true, (13171/40000)⟩, ⟨15, true, (16169/50000)⟩, ⟨14, true, (13063/40000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 26, [17, 10, 47], ⟨569, true, (160297/500000)⟩⟩, ⟨.polynomial 1, [76, 2, 75, 6, 43], ⟨24, true, (235151/1000000)⟩⟩, ⟨.polynomial 3, [77, 62, 23, 7, 44], ⟨34, true, (170289/500000)⟩⟩, ⟨.polynomial 4, [0, 70, 74, 8, 49], ⟨346, true, (17967/125000)⟩⟩, ⟨.polynomial 27, [25, 71, 75, 7, 50], ⟨136, true, (146051/1000000)⟩⟩, ⟨.polynomial 28, [80, 62, 26, 7, 47], ⟨37, true, (94701/500000)⟩⟩, ⟨.polynomial 29, [66, 79, 13, 73, 27, 70, 51], ⟨126, true, (29751/250000)⟩⟩, ⟨.polynomial 33, [77, 64, 61, 28, 76, 67, 47], ⟨47, true, (19271/200000)⟩⟩]
def state20 : List Endpoint := [⟨47, true, (19271/200000)⟩, ⟨126, true, (29751/250000)⟩, ⟨37, true, (94701/500000)⟩, ⟨136, true, (146051/1000000)⟩, ⟨346, true, (17967/125000)⟩, ⟨34, true, (170289/500000)⟩, ⟨24, true, (235151/1000000)⟩, ⟨569, true, (160297/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 10, [80, 60, 77, 68, 2, 63, 52], ⟨357, true, (135903/1000000)⟩⟩, ⟨.polynomial 30, [84, 9, 30, 73, 83, 5, 51], ⟨46, true, (14573/62500)⟩⟩, ⟨.polynomial 11, [85, 60, 13, 79, 84, 1, 44], ⟨257, true, (114039/1000000)⟩⟩, ⟨.polynomial 34, [3, 19, 63], ⟨14, true, (65347/200000)⟩⟩, ⟨.polynomial 12, [79, 76, 8], ⟨234, true, (41217/125000)⟩⟩, ⟨.polynomial 14, [80, 6, 8], ⟨123, true, (71611/200000)⟩⟩, ⟨.polynomial 15, [20], ⟨13, true, (16169/50000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [61, 82, 86, 88, 12, 2], ⟨346, true, (28767/200000)⟩⟩]
def state21 : List Endpoint := [⟨346, true, (28767/200000)⟩, ⟨13, true, (16169/50000)⟩, ⟨123, true, (71611/200000)⟩, ⟨234, true, (41217/125000)⟩, ⟨14, true, (65347/200000)⟩, ⟨257, true, (114039/1000000)⟩, ⟨46, true, (14573/62500)⟩, ⟨357, true, (135903/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 3,1, false⟩, [62, 83, 87, 89, 1, 2], ⟨136, true, (146221/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [63, 84, 88, 90, 86, 6, 8], ⟨567, true, (667/6250)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [64, 85, 89, 91, 26, 27, 75], ⟨167, true, (22521/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [51, 69, 27, 88, 17, 84, 20], ⟨247, true, (10693/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [52, 70, 28, 89, 93, 83, 13], ⟨267, true, (48419/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, true⟩, [53, 71, 29, 90, 92, 40, 4], ⟨367, true, (58471/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [54, 72, 30, 91, 12, 60, 22], ⟨467, true, (95579/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [66, 7, 87, 90, 97, 8, 11], ⟨16, true, (158399/1000000)⟩⟩]
def state22 : List Endpoint := [⟨16, true, (158399/1000000)⟩, ⟨467, true, (95579/500000)⟩, ⟨367, true, (58471/500000)⟩, ⟨267, true, (48419/500000)⟩, ⟨247, true, (10693/50000)⟩, ⟨167, true, (22521/200000)⟩, ⟨567, true, (667/6250)⟩, ⟨136, true, (146221/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨16, true, (158399/1000000)⟩, ⟨467, true, (95579/500000)⟩, ⟨367, true, (58471/500000)⟩, ⟨267, true, (48419/500000)⟩, ⟨247, true, (10693/50000)⟩, ⟨167, true, (22521/200000)⟩, ⟨567, true, (667/6250)⟩, ⟨136, true, (146221/1000000)⟩, ⟨346, true, (28767/200000)⟩, ⟨13, true, (16169/50000)⟩, ⟨47, true, (19271/200000)⟩, ⟨126, true, (29751/250000)⟩, ⟨569, true, (160297/500000)⟩, ⟨124, true, (89301/200000)⟩, ⟨235, true, (352767/1000000)⟩, ⟨15, true, (16169/50000)⟩, ⟨356, true, (166767/1000000)⟩, ⟨15, false, (62999/100000)⟩, ⟨248, true, (1/5)⟩, ⟨13, false, (62999/100000)⟩, ⟨569, false, (659989/1000000)⟩, ⟨469, false, (2991/4000)⟩, ⟨146, false, (752987/1000000)⟩, ⟨456, true, (27891/200000)⟩, ⟨238, false, (249/1000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 23, 25, 28, 30, 43, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [22, 5, 1, 37, 38, 34, 12], ⟨579, true, (121109/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [22, 33, 37, 2, 14, 12, 48], ⟨127, true, (701/5000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [22, 34, 1, 8, 17, 2, 55], ⟨17, true, (137463/1000000)⟩⟩, ⟨.polynomial 18, [13, 0, 40], ⟨14, true, (163409/500000)⟩⟩, ⟨.polynomial 19, [58, 1, 39], ⟨15, true, (323463/1000000)⟩⟩, ⟨.polynomial 20, [57, 54, 13], ⟨234, true, (65967/200000)⟩⟩, ⟨.polynomial 22, [58, 17, 13], ⟨123, true, (14329/40000)⟩⟩, ⟨.polynomial 23, [59, 10, 9], ⟨237, true, (15339/50000)⟩⟩]
def state23 : List Endpoint := [⟨237, true, (15339/50000)⟩, ⟨123, true, (14329/40000)⟩, ⟨234, true, (65967/200000)⟩, ⟨15, true, (323463/1000000)⟩, ⟨14, true, (163409/500000)⟩, ⟨17, true, (137463/1000000)⟩, ⟨127, true, (701/5000)⟩, ⟨579, true, (121109/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 24, [12, 6, 45], ⟨124, true, (22353/50000)⟩⟩, ⟨.polynomial 25, [46, 10, 14], ⟨146, true, (396763/1000000)⟩⟩, ⟨.polynomial 26, [16, 9, 42], ⟨569, true, (320829/1000000)⟩⟩, ⟨.polynomial 1, [71, 2, 70, 5, 38], ⟨24, true, (29433/125000)⟩⟩, ⟨.polynomial 3, [72, 57, 21, 6, 39], ⟨34, true, (341027/1000000)⟩⟩, ⟨.polynomial 4, [0, 65, 69, 7, 44], ⟨346, true, (143953/1000000)⟩⟩, ⟨.polynomial 27, [23, 66, 70, 7, 45], ⟨136, true, (73129/500000)⟩⟩, ⟨.polynomial 28, [75, 57, 24, 7, 42], ⟨37, true, (189629/1000000)⟩⟩]
def state24 : List Endpoint := [⟨37, true, (189629/1000000)⟩, ⟨136, true, (73129/500000)⟩, ⟨346, true, (143953/1000000)⟩, ⟨34, true, (341027/1000000)⟩, ⟨24, true, (29433/125000)⟩, ⟨569, true, (320829/1000000)⟩, ⟨146, true, (396763/1000000)⟩, ⟨124, true, (22353/50000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 29, [61, 74, 12, 68, 25, 65, 46], ⟨126, true, (11907/100000)⟩⟩, ⟨.polynomial 33, [72, 59, 56, 26, 71, 62, 42], ⟨47, true, (12049/125000)⟩⟩, ⟨.polynomial 10, [75, 55, 72, 63, 2, 58, 47], ⟨357, true, (135941/1000000)⟩⟩, ⟨.polynomial 30, [79, 9, 28, 68, 78, 5, 46], ⟨46, true, (233577/1000000)⟩⟩, ⟨.polynomial 11, [80, 55, 13, 74, 79, 1, 39], ⟨257, true, (22827/200000)⟩⟩, ⟨.polynomial 34, [3, 18, 58], ⟨14, true, (65371/200000)⟩⟩, ⟨.polynomial 12, [74, 71, 8], ⟨234, true, (329953/1000000)⟩⟩, ⟨.polynomial 14, [75, 6, 8], ⟨123, true, (44791/125000)⟩⟩]
def state25 : List Endpoint := [⟨123, true, (44791/125000)⟩, ⟨234, true, (329953/1000000)⟩, ⟨14, true, (65371/200000)⟩, ⟨257, true, (22827/200000)⟩, ⟨46, true, (233577/1000000)⟩, ⟨357, true, (135941/1000000)⟩, ⟨47, true, (12049/125000)⟩, ⟨126, true, (11907/100000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 15, [19], ⟨13, true, (323463/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [56, 77, 81, 83, 12, 2], ⟨346, true, (71989/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,1, false⟩, [57, 78, 82, 84, 1, 2], ⟨136, true, (73149/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [58, 79, 83, 85, 81, 6, 8], ⟨567, true, (106749/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [59, 80, 84, 86, 25, 26, 70], ⟨167, true, (28167/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [46, 64, 26, 83, 17, 79, 20], ⟨247, true, (53497/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [47, 65, 27, 84, 88, 78, 13], ⟨267, true, (6053/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, true⟩, [48, 66, 28, 85, 87, 47, 4], ⟨367, true, (116963/1000000)⟩⟩]
def state26 : List Endpoint := [⟨367, true, (116963/1000000)⟩, ⟨267, true, (6053/62500)⟩, ⟨247, true, (53497/250000)⟩, ⟨167, true, (28167/250000)⟩, ⟨567, true, (106749/1000000)⟩, ⟨136, true, (73149/500000)⟩, ⟨346, true, (71989/500000)⟩, ⟨13, true, (323463/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [49, 67, 29, 86, 12, 55, 22], ⟨467, true, (191333/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [61, 7, 82, 85, 92, 8, 11], ⟨16, true, (158427/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [56, 5, 1, 71, 72, 68, 23], ⟨579, true, (60569/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [56, 67, 71, 2, 26, 18, 82], ⟨127, true, (140277/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [56, 68, 1, 8, 31, 2, 89], ⟨17, true, (137483/1000000)⟩⟩, ⟨.polynomial 18, [19, 0, 74], ⟨14, true, (523/1600)⟩⟩, ⟨.polynomial 19, [92, 1, 73], ⟨15, true, (323483/1000000)⟩⟩, ⟨.polynomial 20, [91, 88, 13], ⟨234, true, (164989/500000)⟩⟩]
def state27 : List Endpoint := [⟨234, true, (164989/500000)⟩, ⟨15, true, (323483/1000000)⟩, ⟨14, true, (523/1600)⟩, ⟨17, true, (137483/1000000)⟩, ⟨127, true, (140277/1000000)⟩, ⟨579, true, (60569/500000)⟩, ⟨16, true, (158427/1000000)⟩, ⟨467, true, (191333/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨234, true, (164989/500000)⟩, ⟨15, true, (323483/1000000)⟩, ⟨14, true, (523/1600)⟩, ⟨17, true, (137483/1000000)⟩, ⟨127, true, (140277/1000000)⟩, ⟨579, true, (60569/500000)⟩, ⟨467, true, (191333/1000000)⟩, ⟨367, true, (116963/1000000)⟩, ⟨267, true, (6053/62500)⟩, ⟨247, true, (53497/250000)⟩, ⟨167, true, (28167/250000)⟩, ⟨567, true, (106749/1000000)⟩, ⟨136, true, (73149/500000)⟩, ⟨13, true, (323463/1000000)⟩, ⟨126, true, (11907/100000)⟩, ⟨235, true, (352767/1000000)⟩, ⟨356, true, (166767/1000000)⟩, ⟨15, false, (62999/100000)⟩, ⟨248, true, (1/5)⟩, ⟨13, false, (62999/100000)⟩, ⟨569, false, (659989/1000000)⟩, ⟨469, false, (2991/4000)⟩, ⟨146, false, (752987/1000000)⟩, ⟨456, true, (27891/200000)⟩, ⟨238, false, (249/1000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15, 23, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 22, [51, 14, 12], ⟨123, true, (11199/31250)⟩⟩, ⟨.polynomial 23, [52, 9, 8], ⟨237, true, (306811/1000000)⟩⟩, ⟨.polynomial 24, [11, 6, 39], ⟨124, true, (89453/200000)⟩⟩, ⟨.polynomial 25, [40, 9, 13], ⟨146, true, (397001/1000000)⟩⟩, ⟨.polynomial 26, [15, 9, 36], ⟨569, true, (320887/1000000)⟩⟩, ⟨.polynomial 3, [64, 50, 18, 5, 32], ⟨34, true, (341139/1000000)⟩⟩, ⟨.polynomial 4, [0, 57, 61, 6, 37], ⟨346, true, (144007/1000000)⟩⟩, ⟨.polynomial 27, [20, 58, 62, 6, 38], ⟨136, true, (73153/500000)⟩⟩]
def state28 : List Endpoint := [⟨136, true, (73153/500000)⟩, ⟨346, true, (144007/1000000)⟩, ⟨34, true, (341139/1000000)⟩, ⟨569, true, (320887/1000000)⟩, ⟨146, true, (397001/1000000)⟩, ⟨124, true, (89453/200000)⟩, ⟨237, true, (306811/1000000)⟩, ⟨123, true, (11199/31250)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 28, [67, 50, 21, 6, 35], ⟨37, true, (189683/1000000)⟩⟩, ⟨.polynomial 29, [54, 66, 11, 60, 22, 58, 39], ⟨126, true, (23817/200000)⟩⟩, ⟨.polynomial 33, [64, 52, 49, 23, 63, 55, 35], ⟨47, true, (96401/1000000)⟩⟩, ⟨.polynomial 10, [67, 48, 64, 56, 2, 51, 40], ⟨357, true, (2719/20000)⟩⟩, ⟨.polynomial 30, [71, 8, 25, 61, 70, 5, 39], ⟨46, true, (233697/1000000)⟩⟩, ⟨.polynomial 11, [72, 48, 12, 66, 71, 1, 32], ⟨257, true, (57079/500000)⟩⟩, ⟨.polynomial 34, [3, 17, 51], ⟨14, true, (81721/250000)⟩⟩, ⟨.polynomial 12, [66, 64, 8], ⟨234, true, (330007/1000000)⟩⟩]
def state29 : List Endpoint := [⟨234, true, (330007/1000000)⟩, ⟨14, true, (81721/250000)⟩, ⟨257, true, (57079/500000)⟩, ⟨46, true, (233697/1000000)⟩, ⟨357, true, (2719/20000)⟩, ⟨47, true, (96401/1000000)⟩, ⟨126, true, (23817/200000)⟩, ⟨37, true, (189683/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 14, [67, 6, 8], ⟨123, true, (358391/1000000)⟩⟩, ⟨.polynomial 15, [18], ⟨13, true, (323483/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [49, 69, 73, 75, 12, 2], ⟨346, true, (72007/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,1, false⟩, [50, 70, 74, 76, 1, 2], ⟨136, true, (36579/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [51, 71, 75, 77, 73, 6, 8], ⟨567, true, (26689/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [52, 72, 76, 78, 24, 25, 63], ⟨167, true, (112689/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,3, false⟩, [39, 57, 25, 75, 81, 37, 5], ⟨237, true, (153409/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [40, 58, 26, 76, 10, 46, 19], ⟨467, true, (95693/500000)⟩⟩]
def state30 : List Endpoint := [⟨467, true, (95693/500000)⟩, ⟨237, true, (153409/500000)⟩, ⟨167, true, (112689/1000000)⟩, ⟨567, true, (26689/250000)⟩, ⟨136, true, (36579/250000)⟩, ⟨346, true, (72007/500000)⟩, ⟨13, true, (323483/1000000)⟩, ⟨123, true, (358391/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [52, 5, 73, 75, 82, 6, 9], ⟨16, true, (79217/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, true⟩, [52, 5, 15, 76, 51, 50], ⟨156, false, (744747/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [48, 4, 2, 63, 64, 60, 21], ⟨579, true, (24229/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [48, 59, 63, 3, 24, 17, 74], ⟨127, true, (28061/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [48, 60, 1, 7, 29, 3, 80], ⟨17, true, (8593/62500)⟩⟩, ⟨.polynomial 18, [18, 0, 66], ⟨14, true, (326889/1000000)⟩⟩, ⟨.polynomial 19, [83, 1, 65], ⟨15, true, (10109/31250)⟩⟩, ⟨.polynomial 20, [82, 80, 12], ⟨234, true, (165007/500000)⟩⟩]
def state31 : List Endpoint := [⟨234, true, (165007/500000)⟩, ⟨15, true, (10109/31250)⟩, ⟨14, true, (326889/1000000)⟩, ⟨17, true, (8593/62500)⟩, ⟨127, true, (28061/200000)⟩, ⟨579, true, (24229/200000)⟩, ⟨156, false, (744747/1000000)⟩, ⟨16, true, (79217/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨234, true, (165007/500000)⟩, ⟨15, true, (10109/31250)⟩, ⟨14, true, (326889/1000000)⟩, ⟨17, true, (8593/62500)⟩, ⟨127, true, (28061/200000)⟩, ⟨579, true, (24229/200000)⟩, ⟨156, false, (744747/1000000)⟩, ⟨467, true, (95693/500000)⟩, ⟨237, true, (153409/500000)⟩, ⟨167, true, (112689/1000000)⟩, ⟨567, true, (26689/250000)⟩, ⟨136, true, (36579/250000)⟩, ⟨13, true, (323483/1000000)⟩, ⟨126, true, (23817/200000)⟩, ⟨235, true, (352767/1000000)⟩, ⟨356, true, (166767/1000000)⟩, ⟨15, false, (62999/100000)⟩, ⟨248, true, (1/5)⟩, ⟨13, false, (62999/100000)⟩, ⟨569, false, (659989/1000000)⟩, ⟨146, false, (752987/1000000)⟩, ⟨456, true, (27891/200000)⟩, ⟨238, false, (249/1000)⟩, ⟨135, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 22, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 22, [47, 13, 11], ⟨123, true, (358401/1000000)⟩⟩, ⟨.polynomial 25, [35, 8, 10], ⟨146, true, (15883/40000)⟩⟩, ⟨.polynomial 26, [12, 7, 31], ⟨569, true, (320901/1000000)⟩⟩, ⟨.polynomial 3, [58, 45, 15, 3, 27], ⟨34, true, (170583/500000)⟩⟩, ⟨.polynomial 4, [0, 51, 55, 4, 32], ⟨346, true, (144021/1000000)⟩⟩, ⟨.polynomial 27, [17, 52, 56, 4, 33], ⟨136, true, (73159/500000)⟩⟩, ⟨.polynomial 28, [61, 45, 18, 14, 30], ⟨37, true, (2964/15625)⟩⟩, ⟨.polynomial 29, [49, 60, 9, 54, 19, 52, 34], ⟨126, true, (119089/1000000)⟩⟩]
def state32 : List Endpoint := [⟨126, true, (119089/1000000)⟩, ⟨37, true, (2964/15625)⟩, ⟨136, true, (73159/500000)⟩, ⟨346, true, (144021/1000000)⟩, ⟨34, true, (170583/500000)⟩, ⟨569, true, (320901/1000000)⟩, ⟨146, true, (15883/40000)⟩, ⟨123, true, (358401/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 33, [58, 47, 44, 20, 57, 50, 31], ⟨47, true, (96403/1000000)⟩⟩, ⟨.polynomial 10, [61, 43, 58, 51, 2, 46, 35], ⟨357, true, (8497/62500)⟩⟩, ⟨.polynomial 30, [65, 8, 22, 55, 64, 5, 34], ⟨46, true, (233733/1000000)⟩⟩, ⟨.polynomial 11, [66, 43, 10, 60, 65, 1, 29], ⟨257, true, (114163/1000000)⟩⟩, ⟨.polynomial 34, [3, 15, 46], ⟨14, true, (326891/1000000)⟩⟩, ⟨.polynomial 12, [60, 58, 8], ⟨234, true, (330021/1000000)⟩⟩, ⟨.polynomial 14, [61, 6, 8], ⟨123, true, (358407/1000000)⟩⟩, ⟨.polynomial 35, [3, 19, 47], ⟨125, true, (86867/250000)⟩⟩]
def state33 : List Endpoint := [⟨125, true, (86867/250000)⟩, ⟨123, true, (358407/1000000)⟩, ⟨234, true, (330021/1000000)⟩, ⟨14, true, (326891/1000000)⟩, ⟨257, true, (114163/1000000)⟩, ⟨46, true, (233733/1000000)⟩, ⟨357, true, (8497/62500)⟩, ⟨47, true, (96403/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 15, [17], ⟨13, true, (10109/31250)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [45, 64, 68, 70, 13, 3], ⟨346, true, (72011/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,1, false⟩, [46, 65, 69, 71, 1, 3], ⟨136, true, (1829/12500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [47, 66, 70, 72, 20, 3, 59], ⟨156, true, (350291/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [48, 67, 71, 73, 69, 8, 10], ⟨567, true, (106757/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [49, 68, 72, 74, 24, 25, 60], ⟨167, true, (14087/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [38, 54, 25, 71, 11, 43, 20], ⟨467, true, (95701/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [48, 5, 68, 70, 77, 6, 10], ⟨16, true, (39609/250000)⟩⟩]
def state34 : List Endpoint := [⟨16, true, (39609/250000)⟩, ⟨467, true, (95701/500000)⟩, ⟨167, true, (14087/125000)⟩, ⟨567, true, (106757/1000000)⟩, ⟨156, true, (350291/1000000)⟩, ⟨136, true, (1829/12500)⟩, ⟨346, true, (72011/500000)⟩, ⟨13, true, (10109/31250)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨16, true, (39609/250000)⟩, ⟨467, true, (95701/500000)⟩, ⟨167, true, (14087/125000)⟩, ⟨567, true, (106757/1000000)⟩, ⟨156, true, (350291/1000000)⟩, ⟨136, true, (1829/12500)⟩, ⟨346, true, (72011/500000)⟩, ⟨13, true, (10109/31250)⟩, ⟨357, true, (8497/62500)⟩, ⟨47, true, (96403/1000000)⟩, ⟨569, true, (320901/1000000)⟩, ⟨15, true, (10109/31250)⟩, ⟨156, false, (744747/1000000)⟩, ⟨235, true, (352767/1000000)⟩, ⟨356, true, (166767/1000000)⟩, ⟨15, false, (62999/100000)⟩, ⟨248, true, (1/5)⟩, ⟨569, false, (659989/1000000)⟩, ⟨146, false, (752987/1000000)⟩, ⟨238, false, (249/1000)⟩, ⟨135, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 14, 15, 21, 25, 30, 38, 39, 40, 41, 43, 44, 46, 47, 48, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [18, 2, 1, 29, 30, 26, 10], ⟨579, true, (121147/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [18, 25, 0, 4, 12, 1, 42], ⟨17, true, (137489/1000000)⟩⟩, ⟨.polynomial 18, [11, 0, 31], ⟨14, true, (81723/250000)⟩⟩, ⟨.polynomial 19, [45, 1, 30], ⟨15, true, (323489/1000000)⟩⟩, ⟨.polynomial 20, [44, 42, 10], ⟨234, true, (165011/500000)⟩⟩, ⟨.polynomial 26, [8, 4, 29], ⟨569, true, (40113/125000)⟩⟩, ⟨.polynomial 3, [53, 41, 13, 1, 27], ⟨34, true, (341173/1000000)⟩⟩, ⟨.polynomial 4, [0, 47, 51, 2, 30], ⟨346, true, (18003/125000)⟩⟩]
def state35 : List Endpoint := [⟨346, true, (18003/125000)⟩, ⟨34, true, (341173/1000000)⟩, ⟨569, true, (40113/125000)⟩, ⟨234, true, (165011/500000)⟩, ⟨15, true, (323489/1000000)⟩, ⟨14, true, (81723/250000)⟩, ⟨17, true, (137489/1000000)⟩, ⟨579, true, (121147/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 29, [43, 53, 5, 48, 15, 46, 30], ⟨126, true, (11909/100000)⟩⟩, ⟨.polynomial 33, [52, 42, 40, 16, 51, 44, 29], ⟨47, true, (24101/250000)⟩⟩, ⟨.polynomial 36, [57, 14, 17, 47, 56, 24, 31], ⟨56, true, (108581/500000)⟩⟩, ⟨.polynomial 37, [7, 35, 11, 10, 0, 36, 23], ⟨79, true, (46643/500000)⟩⟩, ⟨.polynomial 38, [2, 0, 40], ⟨49, true, (28269/100000)⟩⟩, ⟨.polynomial 39, [55, 1, 12], ⟨59, true, (307433/1000000)⟩⟩, ⟨.polynomial 12, [54, 52, 6], ⟨234, true, (41253/125000)⟩⟩, ⟨.polynomial 14, [55, 6, 20], ⟨123, true, (35841/100000)⟩⟩]
def state36 : List Endpoint := [⟨123, true, (35841/100000)⟩, ⟨234, true, (41253/125000)⟩, ⟨59, true, (307433/1000000)⟩, ⟨49, true, (28269/100000)⟩, ⟨79, true, (46643/500000)⟩, ⟨56, true, (108581/500000)⟩, ⟨47, true, (24101/250000)⟩, ⟨126, true, (11909/100000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 15, [12], ⟨13, true, (323489/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,1, false⟩, [40, 57, 61, 62, 0, 1], ⟨136, true, (146321/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,3, false⟩, [33, 45, 16, 60, 65, 31, 2], ⟨237, true, (306821/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [34, 46, 17, 61, 12, 55, 54], ⟨347, true, (200059/1000000)⟩⟩, ⟨.polynomial 3, [67, 55, 3, 5, 41], ⟨34, true, (170587/500000)⟩⟩, ⟨.polynomial 4, [0, 61, 65, 6, 44], ⟨346, true, (5761/40000)⟩⟩, ⟨.polynomial 12, [62, 60, 0], ⟨234, true, (13201/40000)⟩⟩]
def state37 : List Endpoint := [⟨234, true, (13201/40000)⟩, ⟨346, true, (5761/40000)⟩, ⟨34, true, (170587/500000)⟩, ⟨347, true, (200059/1000000)⟩, ⟨237, true, (306821/1000000)⟩, ⟨136, true, (146321/1000000)⟩, ⟨13, true, (323489/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-323489/1000000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-28269/100000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-307433/1000000),[])]
def factor5 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-323489/1000000),[])]
def factor6 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-13201/40000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-1/5),[])]
def factor10 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-40113/125000),[])]
def factor14 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-39609/250000),[])]
def factor15 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-146321/1000000),[])]
def factor16 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-306821/1000000),[])]
def factor17 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-121147/1000000),[])]
def factor18 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-137489/1000000),[])]
def factor19 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-200059/1000000),[])]
def factor20 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-8497/62500),[])]
def factor21 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-106757/1000000),[])]
def factor22 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5]),(-1,[3])]
def factor28 : Polynomial := [(1,[2]),(-1,[4])]
def factor29 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation37
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation37
def factor37 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation38
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation38
def factor38 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation39
def terms : SignedPoly := [((249/1000),[]), (-1,[(2,3,8)])]
end CoordinateRelation39
def factor39 : Polynomial := [(-1,[2, 11]), (1,[1, 11]), ((249/1000),[])]
def factor40 : Polynomial := [(-1,[2, 11]), (1,[1, 11]), ((249/1000),[])]
def factor41 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state37, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨13, true, (323489/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((323489/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (28269/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((28269/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (307433/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((307433/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨15, true, (323489/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((323489/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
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
  · have he := hb (⟨234, true, (13201/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((13201/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (1/5)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((1/5):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (40113/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((40113/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (39609/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((39609/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (146321/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((146321/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (306821/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((306821/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (121147/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((121147/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (137489/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((137489/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (200059/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((200059/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (8497/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((8497/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (106757/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((106757/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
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
  · have he := p.contact_order
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation37.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation37.rel.index facts true).getD [] = (CoordinateRelation37.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation37.rel.terms) hs (by decide +kernel) hr
    unfold factor37
    norm_num [CoordinateRelation37.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation38.terms (by simpa [CoordinateRelation38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation38.terms) hs (by decide +kernel) hr
    unfold factor38
    norm_num [CoordinateRelation38.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation39.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 1) (by decide) hO
      change sarea (W 2) (W 3) (W 8) < 249/1000 at hcap
      norm_num [CoordinateRelation39.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation39.terms) hs (by decide +kernel) hr
    unfold factor39
    norm_num [CoordinateRelation39.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨238, false, (249/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,3,8)) ≤ (((249/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨368, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((204813/500000),(13597/31250)), ((204217/1000000),(676/3125)), ((416459/500000),(54493/62500)), ((391673/500000),(432511/500000)), ((156763/200000),(872801/1000000)), ((104943/125000),(860901/1000000)), ((83051/200000),(442777/1000000)), ((13929/100000),(82081/500000)), ((185921/500000),(211331/500000)), ((705459/1000000),(753661/1000000)), ((967297/1000000),1), ((39249/250000),(30841/100000)), ((204217/1000000),(137129/500000)), ((24591/25000),1)]

def box0 : Box := [((370523/1000000),(507423/1000000)), ((45951/250000),(48971/125000)), ((319671/500000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((369797/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(370523/1000000)⟩, ⟨0,1,false,(48971/125000)⟩, ⟨0,2,true,(76029/125000)⟩, ⟨1,1,true,(45951/250000)⟩, ⟨1,5,true,(151977/250000)⟩, ⟨2,0,false,(507423/1000000)⟩, ⟨2,2,true,(319671/500000)⟩, ⟨2,5,true,(369797/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((370523/1000000),(507423/1000000)), ((45951/250000),(48971/125000)), ((319671/500000),(220/251)), ((476439/1000000),(220/251)), ((319671/500000),(220/251)), ((369797/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((134259/1000000),(31657/55000)), ((45951/250000),(3881/10000)), ((32399/40000),1)]
def cutGroup1 : List Cut := [⟨3,13,true,(659869/1000000)⟩, ⟨4,4,true,(6119/10000)⟩, ⟨4,12,false,(3881/10000)⟩, ⟨4,13,true,(32399/40000)⟩, ⟨5,4,true,(319671/500000)⟩, ⟨6,12,true,(45951/250000)⟩, ⟨7,11,true,(134259/1000000)⟩, ⟨8,3,true,(476439/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((370523/1000000),(507423/1000000)), ((45951/250000),(48971/125000)), ((319671/500000),(874703/1000000)), ((476439/1000000),(220/251)), ((319671/500000),(220/251)), ((369797/500000),(865741/1000000)), ((319931/1000000),(220/251)), ((134607/1000000),(67091/125000)), ((31/251),(220/251)), ((31/251),(220/251)), ((800691/1000000),1), ((134259/1000000),(31657/55000)), ((45951/250000),(3881/10000)), ((450153/500000),1)]
def cutGroup2 : List Cut := [⟨9,10,true,(33563/62500)⟩, ⟨10,2,false,(874703/1000000)⟩, ⟨10,10,true,(800691/1000000)⟩, ⟨11,5,false,(865741/1000000)⟩, ⟨11,13,true,(450153/500000)⟩, ⟨12,7,true,(134607/1000000)⟩, ⟨13,7,false,(67091/125000)⟩, ⟨14,6,true,(319931/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((370523/1000000),(507423/1000000)), ((45951/250000),(48971/125000)), ((319671/500000),(874703/1000000)), ((476439/1000000),(220/251)), ((319671/500000),(220/251)), ((369797/500000),(865741/1000000)), ((319931/1000000),(569691/1000000)), ((134607/1000000),(23863/62500)), ((277633/1000000),(86391/125000)), ((444089/1000000),(825107/1000000)), ((800691/1000000),1), ((134259/1000000),(31657/55000)), ((45951/250000),(3881/10000)), ((450153/500000),1)]
def cutGroup3 : List Cut := [⟨15,6,false,(569691/1000000)⟩, ⟨15,7,false,(23863/62500)⟩, ⟨16,9,true,(444089/1000000)⟩, ⟨17,9,false,(825107/1000000)⟩, ⟨18,8,true,(277633/1000000)⟩, ⟨19,8,false,(844033/1000000)⟩, ⟨20,8,false,(740229/1000000)⟩, ⟨21,8,false,(86391/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((379869/1000000),(48791/100000)), ((45951/250000),(48971/125000)), ((705053/1000000),(874703/1000000)), ((476439/1000000),(220/251)), ((179159/250000),(220/251)), ((369797/500000),(865741/1000000)), ((319931/1000000),(569691/1000000)), ((134607/1000000),(23863/62500)), ((31863/100000),(211331/500000)), ((705459/1000000),(780173/1000000)), ((800691/1000000),1), ((134259/1000000),(31657/55000)), ((45951/250000),(3881/10000)), ((450153/500000),1)]
def cutGroup4 : List Cut := [⟨22,8,true,(31863/100000)⟩, ⟨23,9,false,(780173/1000000)⟩, ⟨24,0,false,(48791/100000)⟩, ⟨24,4,true,(179159/250000)⟩, ⟨24,8,false,(211331/500000)⟩, ⟨24,9,true,(705459/1000000)⟩, ⟨25,0,true,(379869/1000000)⟩, ⟨25,2,true,(705053/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((379869/1000000),(48791/100000)), ((45951/250000),(676/3125)), ((705053/1000000),(874703/1000000)), ((391673/500000),(865741/1000000)), ((179159/250000),(220/251)), ((391673/500000),(865741/1000000)), ((83051/200000),(442777/1000000)), ((134607/1000000),(82081/500000)), ((31863/100000),(211331/500000)), ((705459/1000000),(780173/1000000)), ((800691/1000000),1), ((134259/1000000),(31657/55000)), ((45951/250000),(3881/10000)), ((450153/500000),1)]
def cutGroup5 : List Cut := [⟨25,6,false,(442777/1000000)⟩, ⟨25,7,false,(203131/1000000)⟩, ⟨26,1,false,(676/3125)⟩, ⟨26,3,true,(391673/500000)⟩, ⟨26,6,true,(83051/200000)⟩, ⟨26,7,false,(82081/500000)⟩, ⟨27,3,false,(865741/1000000)⟩, ⟨27,5,true,(391673/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((379869/1000000),(48791/100000)), ((45951/250000),(676/3125)), ((179159/250000),(872801/1000000)), ((391673/500000),(432511/500000)), ((179159/250000),(872801/1000000)), ((391673/500000),(432511/500000)), ((83051/200000),(442777/1000000)), ((134607/1000000),(82081/500000)), ((31863/100000),(211331/500000)), ((705459/1000000),(780173/1000000)), ((800691/1000000),1), ((134607/1000000),(268771/500000)), ((45951/250000),(3881/10000)), ((450153/500000),1)]
def cutGroup6 : List Cut := [⟨28,2,true,(179159/250000)⟩, ⟨28,4,false,(874703/1000000)⟩, ⟨29,11,true,(134607/1000000)⟩, ⟨30,2,false,(872801/1000000)⟩, ⟨30,11,false,(268771/500000)⟩, ⟨31,4,false,(872801/1000000)⟩, ⟨32,3,false,(432511/500000)⟩, ⟨33,5,false,(432511/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((379869/1000000),(13597/31250)), ((47923/250000),(676/3125)), ((391673/500000),(872801/1000000)), ((391673/500000),(432511/500000)), ((391673/500000),(872801/1000000)), ((809787/1000000),(432511/500000)), ((83051/200000),(442777/1000000)), ((134607/1000000),(82081/500000)), ((31863/100000),(211331/500000)), ((705459/1000000),(780173/1000000)), ((800691/1000000),1), ((134607/1000000),(219567/500000)), ((47923/250000),(3881/10000)), ((923949/1000000),1)]
def cutGroup7 : List Cut := [⟨34,12,true,(47923/250000)⟩, ⟨35,0,false,(13597/31250)⟩, ⟨35,1,true,(47923/250000)⟩, ⟨35,5,true,(809787/1000000)⟩, ⟨36,4,true,(391673/500000)⟩, ⟨37,13,true,(923949/1000000)⟩, ⟨38,2,true,(391673/500000)⟩, ⟨39,11,false,(219567/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((204813/500000),(13597/31250)), ((204217/1000000),(676/3125)), ((416459/500000),(872801/1000000)), ((391673/500000),(432511/500000)), ((391673/500000),(872801/1000000)), ((104943/125000),(432511/500000)), ((83051/200000),(442777/1000000)), ((134607/1000000),(82081/500000)), ((31863/100000),(211331/500000)), ((705459/1000000),(780173/1000000)), ((800691/1000000),1), ((139099/1000000),(403829/1000000)), ((204217/1000000),(352059/1000000)), ((923949/1000000),1)]
def cutGroup8 : List Cut := [⟨0,0,true,(204813/500000)⟩, ⟨0,2,true,(416459/500000)⟩, ⟨1,1,true,(204217/1000000)⟩, ⟨1,5,true,(104943/125000)⟩, ⟨4,12,false,(352059/1000000)⟩, ⟨6,12,true,(204217/1000000)⟩, ⟨7,11,true,(139099/1000000)⟩, ⟨40,11,false,(403829/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((204813/500000),(13597/31250)), ((204217/1000000),(676/3125)), ((416459/500000),(54493/62500)), ((391673/500000),(432511/500000)), ((156763/200000),(872801/1000000)), ((104943/125000),(860901/1000000)), ((83051/200000),(442777/1000000)), ((13929/100000),(82081/500000)), ((31863/100000),(211331/500000)), ((705459/1000000),(780173/1000000)), ((967297/1000000),1), ((139099/1000000),(30841/100000)), ((204217/1000000),(293203/1000000)), ((24591/25000),1)]
def cutGroup9 : List Cut := [⟨10,2,false,(54493/62500)⟩, ⟨10,10,true,(967297/1000000)⟩, ⟨10,11,false,(30841/100000)⟩, ⟨11,4,true,(156763/200000)⟩, ⟨11,5,false,(860901/1000000)⟩, ⟨11,12,false,(293203/1000000)⟩, ⟨11,13,true,(24591/25000)⟩, ⟨12,7,true,(13929/100000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨41,11,true,(39249/250000)⟩, ⟨42,8,true,(334583/1000000)⟩, ⟨42,9,false,(753661/1000000)⟩, ⟨22,8,true,(185921/500000)⟩, ⟨22,12,false,(137129/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state37, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state37, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor24.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor24 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : False := by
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
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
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
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  exact coordinate_false p hs hstate37

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmpmm
