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

/-! The scalar contradiction of the BC/FS route rpmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmmp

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (6,8,0) true, Bracket.fact (4,6,1) false, Bracket.fact (4,6,9) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,1) false, Bracket.fact (6,9,3) false, Bracket.fact (7,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (6,0,9) false, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) false, Bracket.fact (0,4,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) false :: Bracket.fact (0,4,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (4,6,9) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (6,0,9) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨2, .central false, .hull 4, .hull 6, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨0, .hull 4, .central false, .hull 2, false, false⟩, ⟨6, .hull 6, .central false, .hull 4, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (6,8,0) true) :: (Bracket.fact (4,6,1) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨0, .hull 3, .central false, .hull 2, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
  let tb17 := (Bracket.fact (7,9,4) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
  exact ht17

def seeds : List Endpoint := [⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,4,5) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((31657/55000))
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
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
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
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,2,3,4,1⟩
def clause : Clause := [[(-1,[23, 14]), (1,[24, 13]), (-1,[12, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.six 3 6 0 2 4 1
def clause : Clause := [[(1,[24, 136]), (-1,[124, 36]), (-1,[14, 236]), (-1,[12, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.six 4 1 0 2 3 9
def clause : Clause := [[(-1,[23, 149]), (-1,[239, 14]), (1,[39, 124]), (-1,[29, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def terms : SignedPoly := [(1,[(2,3,4)]),(-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C5

namespace C6
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C6

namespace C7
def terms : SignedPoly := earSupportTerms (3,2,0,5,4) false (33124/15625)
def clause : Clause := [(terms.index facts).getD []]
end C7

namespace C8
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,2,5,6⟩
def clause : Clause := [[(1,[23, 356]), (-1,[35, 236]), (-1,[36, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 4 7 0 2 3 1
def clause : Clause := [[(-1,[23, 147]), (-1,[123, 47]), (1,[13, 247]), (-1,[12, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [[(-1,[23]), (-1,[13]), (1,[12]), (1,[123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    signed_clause hs C5.terms (by simpa [C5.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.1) (by decide +kernel),
    signed_clause hs C6.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C6.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 3 2 0 5 4 false (66/125) (2/5) (66/125) (33124/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,2,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,0,5) false (2/5) (556731883/3465055000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (2,0,5) false (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 0 5 true
              [(-1,[1]), (-1,[0, 4]), (1,[0, 1])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [58, 51, 57, 54, 14], ⟨13, true, (9167/62500)⟩⟩, ⟨.polynomial 1, [59, 30, 54, 45, 13], ⟨235, true, (22731/200000)⟩⟩, ⟨.polynomial 2, [44, 54, 53, 47, 59, 34, 16], ⟨136, true, (107343/1000000)⟩⟩, ⟨.polynomial 3, [61, 27, 46, 54, 58, 36, 9], ⟨39, true, (32689/200000)⟩⟩, ⟨.polynomial 4, [49, 44, 1], ⟨123, true, (293343/1000000)⟩⟩, ⟨.polynomial 5, [63], ⟨234, true, (279/1000)⟩⟩, ⟨.polynomial 6, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [22, 52, 59, 63, 61, 1], ⟨346, true, (113773/1000000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (113773/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨123, true, (293343/1000000)⟩, ⟨39, true, (32689/200000)⟩, ⟨136, true, (107343/1000000)⟩, ⟨235, true, (22731/200000)⟩, ⟨13, true, (9167/62500)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 3,5, false⟩, [23, 53, 60, 64, 61, 6], ⟨356, true, (115459/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,9, false⟩, [24, 54, 61, 65, 5, 52], ⟨369, true, (94939/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,6, true⟩, [21, 37, 58, 60, 62, 2, 1], ⟨367, true, (49413/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, true⟩, [21, 36, 58, 61, 26, 20, 19], ⟨237, false, (126401/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, true⟩, [20, 9, 52, 57, 18, 14], ⟨146, false, (752987/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, true⟩, [21, 10, 53, 58, 17, 13], ⟨156, false, (373471/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [2, 3, 51, 59, 71, 13, 61], ⟨16, true, (100897/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,9, true⟩, [22, 5, 51, 60, 20, 16], ⟨469, false, (15273/20000)⟩⟩]
def state1 : List Endpoint := [⟨469, false, (15273/20000)⟩, ⟨16, true, (100897/1000000)⟩, ⟨156, false, (373471/500000)⟩, ⟨146, false, (752987/1000000)⟩, ⟨237, false, (126401/200000)⟩, ⟨367, true, (49413/500000)⟩, ⟨369, true, (94939/1000000)⟩, ⟨356, true, (115459/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,3, true⟩, [22, 41, 55, 57, 25, 24], ⟨237, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 34, 40, 42, 43, 37, 35], ⟨579, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [2, 34, 40, 41, 69, 3, 64], ⟨17, true, (116613/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [3, 35, 41, 42, 61, 59, 57], ⟨127, true, (133361/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [6, 37, 39, 41, 54, 53, 12], ⟨347, true, (76831/500000)⟩⟩, ⟨.polynomial 7, [15, 24], ⟨235, true, (12703/62500)⟩⟩, ⟨.polynomial 8, [72, 3, 47], ⟨14, true, (302613/1000000)⟩⟩, ⟨.polynomial 9, [42, 5, 39], ⟨569, true, (75493/250000)⟩⟩]
def state2 : List Endpoint := [⟨569, true, (75493/250000)⟩, ⟨14, true, (302613/1000000)⟩, ⟨235, true, (12703/62500)⟩, ⟨347, true, (76831/500000)⟩, ⟨127, true, (133361/1000000)⟩, ⟨17, true, (116613/1000000)⟩, ⟨579, true, (28993/250000)⟩, ⟨237, false, (294981/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def kept3 : List Endpoint := [⟨569, true, (75493/250000)⟩, ⟨14, true, (302613/1000000)⟩, ⟨235, true, (12703/62500)⟩, ⟨347, true, (76831/500000)⟩, ⟨127, true, (133361/1000000)⟩, ⟨17, true, (116613/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (15273/20000)⟩, ⟨146, false, (752987/1000000)⟩, ⟨346, true, (113773/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨123, true, (293343/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked3 : references state2 [0, 1, 2, 3, 4, 5, 7, 8, 11, 16, 17, 19, 24, 28, 32, 35, 37, 38, 39, 40, 43, 44, 45, 46, 49, 50, 51, 52, 54, 55, 57, 58, 59, 60, 61, 64, 66, 68, 69, 70, 72, 73, 74, 76, 77, 78, 80, 81, 82] = some kept3 := by decide +kernel

def steps3 : List Step := [⟨.polynomial 0, [48, 1, 47, 45, 17], ⟨13, true, (7811/50000)⟩⟩, ⟨.polynomial 10, [45, 39, 44, 3, 19], ⟨356, true, (33671/250000)⟩⟩, ⟨.polynomial 2, [38, 45, 3, 40, 49, 11, 19], ⟨136, true, (4533/40000)⟩⟩, ⟨.polynomial 11, [51, 27, 14, 45, 50, 6, 19], ⟨247, true, (51151/500000)⟩⟩, ⟨.polynomial 12, [52, 14, 18], ⟨13, false, (62999/100000)⟩⟩, ⟨.polynomial 4, [43, 40, 2], ⟨123, true, (11973/40000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [24, 44, 49, 52, 48, 2, 9], ⟨467, true, (27003/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [25, 45, 50, 53, 12, 11, 34], ⟨167, true, (106727/1000000)⟩⟩]
def state3 : List Endpoint := [⟨167, true, (106727/1000000)⟩, ⟨467, true, (27003/250000)⟩, ⟨123, true, (11973/40000)⟩, ⟨13, false, (62999/100000)⟩, ⟨247, true, (51151/500000)⟩, ⟨136, true, (4533/40000)⟩, ⟨356, true, (33671/250000)⟩, ⟨13, true, (7811/50000)⟩] ++ kept3
theorem checked3 : replayWithCorners facts clauses kept3 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 3,6, true⟩, [23, 34, 48, 50, 51, 17, 6], ⟨367, true, (50709/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, true⟩, [23, 6, 44, 47, 22, 21], ⟨156, false, (149321/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [16, 1, 44, 48, 57, 9, 15], ⟨16, true, (1667/15625)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [19, 3, 4, 35, 36, 32, 11], ⟨579, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [19, 31, 35, 5, 13, 1, 51], ⟨17, true, (60097/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [3, 5, 33, 35, 44, 43, 22], ⟨347, true, (153859/1000000)⟩⟩, ⟨.polynomial 8, [56, 1, 38], ⟨14, true, (153097/500000)⟩⟩, ⟨.polynomial 13, [53, 49, 6], ⟨237, true, (143709/500000)⟩⟩]
def state4 : List Endpoint := [⟨237, true, (143709/500000)⟩, ⟨14, true, (153097/500000)⟩, ⟨347, true, (153859/1000000)⟩, ⟨17, true, (60097/500000)⟩, ⟨579, true, (118809/1000000)⟩, ⟨16, true, (1667/15625)⟩, ⟨156, false, (149321/200000)⟩, ⟨367, true, (50709/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 9, [36, 4, 35], ⟨569, true, (304809/1000000)⟩⟩, ⟨.polynomial 0, [65, 2, 64, 62, 34], ⟨13, true, (39417/250000)⟩⟩, ⟨.polynomial 2, [54, 61, 3, 56, 65, 27, 35], ⟨136, true, (7113/62500)⟩⟩, ⟨.polynomial 11, [67, 43, 13, 61, 66, 5, 14], ⟨247, true, (54043/500000)⟩⟩, ⟨.polynomial 4, [58, 55, 1], ⟨123, true, (9369/31250)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [39, 59, 64, 67, 63, 1, 7], ⟨467, true, (6831/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [40, 60, 65, 68, 9, 26, 49], ⟨167, true, (21499/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, true⟩, [37, 4, 58, 61, 36, 35], ⟨156, false, (373289/500000)⟩⟩]
def state5 : List Endpoint := [⟨156, false, (373289/500000)⟩, ⟨167, true, (21499/200000)⟩, ⟨467, true, (6831/62500)⟩, ⟨123, true, (9369/31250)⟩, ⟨247, true, (54043/500000)⟩, ⟨136, true, (7113/62500)⟩, ⟨13, true, (39417/250000)⟩, ⟨569, true, (304809/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [30, 15, 58, 62, 71, 6, 11], ⟨16, true, (2687/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [33, 2, 3, 49, 50, 46, 8], ⟨579, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [33, 45, 49, 4, 11, 1, 65], ⟨17, true, (60363/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [3, 4, 47, 49, 58, 57, 36], ⟨347, true, (15387/100000)⟩⟩, ⟨.polynomial 8, [70, 1, 52], ⟨14, true, (153363/500000)⟩⟩, ⟨.polynomial 9, [49, 3, 48], ⟨569, true, (7629/25000)⟩⟩, ⟨.polynomial 0, [78, 1, 77, 75, 47], ⟨13, true, (157883/1000000)⟩⟩, ⟨.polynomial 2, [67, 74, 2, 69, 78, 40, 48], ⟨136, true, (2847/25000)⟩⟩]
def state6 : List Endpoint := [⟨136, true, (2847/25000)⟩, ⟨13, true, (157883/1000000)⟩, ⟨569, true, (7629/25000)⟩, ⟨14, true, (153363/500000)⟩, ⟨347, true, (15387/100000)⟩, ⟨17, true, (60363/500000)⟩, ⟨579, true, (2979/25000)⟩, ⟨16, true, (2687/25000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨136, true, (2847/25000)⟩, ⟨13, true, (157883/1000000)⟩, ⟨569, true, (7629/25000)⟩, ⟨14, true, (153363/500000)⟩, ⟨347, true, (15387/100000)⟩, ⟨17, true, (60363/500000)⟩, ⟨123, true, (9369/31250)⟩, ⟨237, true, (143709/500000)⟩, ⟨367, true, (50709/500000)⟩, ⟨13, false, (62999/100000)⟩, ⟨127, true, (133361/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (15273/20000)⟩, ⟨146, false, (752987/1000000)⟩, ⟨346, true, (113773/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 3, 4, 5, 11, 16, 23, 27, 36, 38, 39, 40, 41, 44, 45, 46, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 77, 78, 79, 80] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.polynomial 11, [46, 25, 6, 41, 45, 4, 9], ⟨247, true, (54079/500000)⟩⟩, ⟨.polynomial 4, [39, 36, 1], ⟨123, true, (7497/25000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [21, 40, 44, 46, 43, 1, 6], ⟨467, true, (54657/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [22, 41, 45, 47, 8, 13, 30], ⟨167, true, (10761/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, true⟩, [21, 4, 39, 42, 20, 19], ⟨156, false, (373287/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [16, 13, 39, 43, 50, 6, 10], ⟨16, true, (53799/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [19, 2, 3, 31, 32, 28, 8], ⟨579, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [19, 27, 31, 4, 10, 1, 46], ⟨17, true, (60403/500000)⟩⟩]
def state7 : List Endpoint := [⟨17, true, (60403/500000)⟩, ⟨579, true, (119203/1000000)⟩, ⟨16, true, (53799/500000)⟩, ⟨156, false, (373287/500000)⟩, ⟨167, true, (10761/100000)⟩, ⟨467, true, (54657/500000)⟩, ⟨123, true, (7497/25000)⟩, ⟨247, true, (54079/500000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [3, 4, 29, 31, 39, 38, 22], ⟨347, true, (9617/62500)⟩⟩, ⟨.polynomial 8, [50, 1, 34], ⟨14, true, (153403/500000)⟩⟩, ⟨.polynomial 9, [31, 3, 30], ⟨569, true, (305203/1000000)⟩⟩, ⟨.polynomial 0, [57, 1, 56, 54, 29], ⟨13, true, (39479/250000)⟩⟩, ⟨.polynomial 2, [48, 54, 2, 50, 57, 26, 30], ⟨136, true, (11389/100000)⟩⟩, ⟨.polynomial 11, [59, 38, 11, 54, 58, 4, 22], ⟨247, true, (108169/1000000)⟩⟩, ⟨.polynomial 4, [52, 49, 1], ⟨123, true, (29989/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [34, 53, 57, 59, 56, 1, 6], ⟨467, true, (27329/250000)⟩⟩]
def state8 : List Endpoint := [⟨467, true, (27329/250000)⟩, ⟨123, true, (29989/100000)⟩, ⟨247, true, (108169/1000000)⟩, ⟨136, true, (11389/100000)⟩, ⟨13, true, (39479/250000)⟩, ⟨569, true, (305203/1000000)⟩, ⟨14, true, (153403/500000)⟩, ⟨347, true, (9617/62500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [35, 54, 58, 60, 8, 26, 43], ⟨167, true, (107627/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [28, 25, 51, 55, 62, 5, 9], ⟨16, true, (3363/31250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [31, 1, 2, 43, 44, 40, 7], ⟨579, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [31, 39, 43, 3, 9, 1, 58], ⟨17, true, (60409/500000)⟩⟩, ⟨.polynomial 8, [61, 0, 45], ⟨14, true, (153409/500000)⟩⟩, ⟨.polynomial 9, [42, 2, 41], ⟨569, true, (38151/125000)⟩⟩, ⟨.polynomial 0, [68, 1, 67, 65, 40], ⟨13, true, (157921/1000000)⟩⟩, ⟨.polynomial 2, [59, 65, 2, 61, 68, 37, 41], ⟨136, true, (28473/250000)⟩⟩]
def state9 : List Endpoint := [⟨136, true, (28473/250000)⟩, ⟨13, true, (157921/1000000)⟩, ⟨569, true, (38151/125000)⟩, ⟨14, true, (153409/500000)⟩, ⟨17, true, (60409/500000)⟩, ⟨579, true, (14901/125000)⟩, ⟨16, true, (3363/31250)⟩, ⟨167, true, (107627/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨136, true, (28473/250000)⟩, ⟨13, true, (157921/1000000)⟩, ⟨569, true, (38151/125000)⟩, ⟨14, true, (153409/500000)⟩, ⟨17, true, (60409/500000)⟩, ⟨123, true, (29989/100000)⟩, ⟨347, true, (9617/62500)⟩, ⟨237, true, (143709/500000)⟩, ⟨367, true, (50709/500000)⟩, ⟨13, false, (62999/100000)⟩, ⟨127, true, (133361/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (15273/20000)⟩, ⟨146, false, (752987/1000000)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 9, 15, 31, 32, 33, 34, 35, 36, 37, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 56, 57, 58, 61, 62, 63, 64, 65, 66, 68, 69, 70] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 11, [35, 19, 5, 31, 34, 6, 9], ⟨247, true, (108171/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [15, 29, 33, 34, 32, 0, 7], ⟨467, true, (109317/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [16, 30, 34, 35, 6, 12, 23], ⟨167, true, (107629/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [14, 11, 29, 31, 37, 4, 7], ⟨16, true, (107619/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [17, 1, 2, 23, 24, 21, 6], ⟨579, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [17, 20, 23, 3, 8, 1, 34], ⟨17, true, (120819/1000000)⟩⟩, ⟨.polynomial 8, [37, 0, 25], ⟨14, true, (306819/1000000)⟩⟩, ⟨.polynomial 9, [23, 2, 22], ⟨569, true, (305209/1000000)⟩⟩]
def state10 : List Endpoint := [⟨569, true, (305209/1000000)⟩, ⟨14, true, (306819/1000000)⟩, ⟨17, true, (120819/1000000)⟩, ⟨579, true, (119209/1000000)⟩, ⟨16, true, (107619/1000000)⟩, ⟨167, true, (107629/1000000)⟩, ⟨467, true, (109317/1000000)⟩, ⟨247, true, (108171/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-306819/1000000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-305209/1000000),[])]
def factor10 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-107619/1000000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-28473/250000),[])]
def factor12 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-143709/500000),[])]
def factor14 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-119209/1000000),[])]
def factor15 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-120819/1000000),[])]
def factor16 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[5]),(-1,[3])]
def factor25 : Polynomial := [(1,[2]),(-1,[4])]
def factor26 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[3]), (-1,[0]), ((-21/250),[])]
def factor34 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor35 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state10, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨49, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (306819/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((306819/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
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
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (305209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((305209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (107619/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((107619/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (28473/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((28473/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (143709/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((143709/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (119209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((119209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (120819/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((120819/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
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
  · have he := p.projected_bounds.overlap_rational.1
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]

def terminalBox : Box := [((419163/1000000),(553869/1000000)), ((13213/62500),(7427/20000)), ((352687/500000),(174107/200000)), ((503163/1000000),(85907/100000)), ((128091/200000),(174107/200000)), ((362991/500000),(85907/100000)), ((356257/1000000),(30089/62500)), ((14087/100000),(220481/1000000)), ((357747/1000000),(4129/6250)), ((67289/125000),(383593/500000)), ((430811/500000),1), ((14087/100000),(8493/15625)), ((13213/62500),(103183/200000)), ((898987/1000000),1)]

def box0 : Box := [((370523/1000000),(142419/250000)), ((45951/250000),(48971/125000)), ((76029/125000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((338671/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((656179/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(370523/1000000)⟩, ⟨0,1,false,(48971/125000)⟩, ⟨0,2,true,(76029/125000)⟩, ⟨1,1,true,(45951/250000)⟩, ⟨1,5,true,(151977/250000)⟩, ⟨2,13,true,(656179/1000000)⟩, ⟨3,0,false,(142419/250000)⟩, ⟨3,5,true,(338671/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((370523/1000000),(142419/250000)), ((45951/250000),(48971/125000)), ((76029/125000),(874703/1000000)), ((23343/55000),(220/251)), ((236017/500000),(220/251)), ((338671/500000),(865741/1000000)), ((31/251),(220/251)), ((134607/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((387173/500000),1), ((134259/1000000),(31657/55000)), ((45951/250000),(31657/55000)), ((851109/1000000),1)]
def cutGroup1 : List Cut := [⟨4,12,true,(45951/250000)⟩, ⟨5,11,true,(134259/1000000)⟩, ⟨6,2,false,(874703/1000000)⟩, ⟨6,10,true,(387173/500000)⟩, ⟨7,4,true,(236017/500000)⟩, ⟨7,5,false,(865741/1000000)⟩, ⟨7,13,true,(851109/1000000)⟩, ⟨8,7,true,(134607/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((370523/1000000),(142419/250000)), ((45951/250000),(48971/125000)), ((76029/125000),(874703/1000000)), ((23343/55000),(220/251)), ((236017/500000),(220/251)), ((338671/500000),(865741/1000000)), ((69201/250000),(607149/1000000)), ((134607/1000000),(260223/500000)), ((31/251),(220/251)), ((83201/200000),(165581/200000)), ((387173/500000),1), ((134259/1000000),(31657/55000)), ((45951/250000),(130953/250000)), ((851109/1000000),1)]
def cutGroup2 : List Cut := [⟨9,7,false,(279693/500000)⟩, ⟨9,12,false,(130953/250000)⟩, ⟨10,6,true,(54329/250000)⟩, ⟨11,6,false,(607149/1000000)⟩, ⟨11,7,false,(260223/500000)⟩, ⟨12,6,true,(69201/250000)⟩, ⟨13,9,true,(83201/200000)⟩, ⟨14,9,false,(165581/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((374021/1000000),(142419/250000)), ((45951/250000),(48971/125000)), ((76029/125000),(874703/1000000)), ((23343/55000),(220/251)), ((236017/500000),(220/251)), ((338671/500000),(865741/1000000)), ((38907/125000),(607149/1000000)), ((134607/1000000),(260223/500000)), ((63323/200000),(357733/500000)), ((83201/200000),(156087/200000)), ((387173/500000),1), ((134259/1000000),(31657/55000)), ((45951/250000),(130953/250000)), ((851109/1000000),1)]
def cutGroup3 : List Cut := [⟨15,8,true,(243971/1000000)⟩, ⟨16,8,false,(391593/500000)⟩, ⟨17,8,true,(69201/250000)⟩, ⟨18,6,true,(38907/125000)⟩, ⟨19,8,false,(357733/500000)⟩, ⟨20,8,true,(63323/200000)⟩, ⟨21,9,false,(156087/200000)⟩, ⟨22,0,true,(374021/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((374021/1000000),(142419/250000)), ((45951/250000),(48971/125000)), ((124263/200000),(872801/1000000)), ((23343/55000),(865741/1000000)), ((236017/500000),(874703/1000000)), ((338671/500000),(865741/1000000)), ((38907/125000),(126193/250000)), ((134607/1000000),(1629/6250)), ((63323/200000),(357733/500000)), ((482977/1000000),(156087/200000)), ((387173/500000),1), ((134607/1000000),(31657/55000)), ((45951/250000),(130953/250000)), ((851109/1000000),1)]
def cutGroup4 : List Cut := [⟨22,2,true,(124263/200000)⟩, ⟨22,6,false,(126193/250000)⟩, ⟨22,7,false,(1629/6250)⟩, ⟨23,9,true,(482977/1000000)⟩, ⟨24,3,false,(865741/1000000)⟩, ⟨25,4,false,(874703/1000000)⟩, ⟨26,11,true,(134607/1000000)⟩, ⟨27,2,false,(872801/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((374021/1000000),(142419/250000)), ((5919/31250),(48971/125000)), ((124263/200000),(872801/1000000)), ((458923/1000000),(432511/500000)), ((594269/1000000),(872801/1000000)), ((338671/500000),(432511/500000)), ((38907/125000),(126193/250000)), ((134607/1000000),(1629/6250)), ((63323/200000),(357733/500000)), ((482977/1000000),(156087/200000)), ((387173/500000),1), ((134607/1000000),(31657/55000)), ((5919/31250),(130953/250000)), ((851109/1000000),1)]
def cutGroup5 : List Cut := [⟨28,4,false,(872801/1000000)⟩, ⟨29,3,false,(432511/500000)⟩, ⟨30,5,false,(432511/500000)⟩, ⟨31,12,true,(5919/31250)⟩, ⟨32,1,true,(5919/31250)⟩, ⟨33,3,true,(458021/1000000)⟩, ⟨34,3,true,(458923/1000000)⟩, ⟨35,4,true,(594269/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((408257/1000000),(558203/1000000)), ((40721/200000),(383049/1000000)), ((16979/25000),(872801/1000000)), ((458923/1000000),(432511/500000)), ((594269/1000000),(872801/1000000)), ((178769/250000),(432511/500000)), ((38907/125000),(126193/250000)), ((134607/1000000),(1629/6250)), ((63323/200000),(357733/500000)), ((482977/1000000),(156087/200000)), ((387173/500000),1), ((34743/250000),(31657/55000)), ((40721/200000),(130953/250000)), ((851109/1000000),1)]
def cutGroup6 : List Cut := [⟨0,0,true,(408257/1000000)⟩, ⟨0,1,false,(383049/1000000)⟩, ⟨0,2,true,(16979/25000)⟩, ⟨1,1,true,(40721/200000)⟩, ⟨3,0,false,(558203/1000000)⟩, ⟨3,5,true,(178769/250000)⟩, ⟨4,12,true,(40721/200000)⟩, ⟨5,11,true,(34743/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((408257/1000000),(558203/1000000)), ((40721/200000),(383049/1000000)), ((16979/25000),(87191/100000)), ((458923/1000000),(432511/500000)), ((594269/1000000),(872801/1000000)), ((178769/250000),(215257/250000)), ((342919/1000000),(126193/250000)), ((69579/500000),(1629/6250)), ((63323/200000),(357733/500000)), ((482977/1000000),(156087/200000)), ((104777/125000),1), ((34743/250000),(287579/500000)), ((40721/200000),(259127/500000)), ((177619/200000),1)]
def cutGroup7 : List Cut := [⟨6,2,false,(87191/100000)⟩, ⟨6,10,true,(104777/125000)⟩, ⟨6,11,false,(287579/500000)⟩, ⟨7,5,false,(215257/250000)⟩, ⟨7,13,true,(177619/200000)⟩, ⟨8,7,true,(69579/500000)⟩, ⟨9,12,false,(259127/500000)⟩, ⟨18,6,true,(342919/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((408257/1000000),(558203/1000000)), ((40721/200000),(383049/1000000)), ((16979/25000),(87191/100000)), ((458923/1000000),(215257/250000)), ((594269/1000000),(87191/100000)), ((178769/250000),(215257/250000)), ((342919/1000000),(24397/50000)), ((69579/500000),(116001/500000)), ((347171/1000000),(670899/1000000)), ((259423/500000),(192677/250000)), ((104777/125000),1), ((34743/250000),(287579/500000)), ((40721/200000),(259127/500000)), ((177619/200000),1)]
def cutGroup8 : List Cut := [⟨19,8,false,(670899/1000000)⟩, ⟨20,8,true,(347171/1000000)⟩, ⟨21,9,false,(192677/250000)⟩, ⟨22,6,false,(24397/50000)⟩, ⟨22,7,false,(116001/500000)⟩, ⟨23,9,true,(259423/500000)⟩, ⟨24,3,false,(215257/250000)⟩, ⟨25,4,false,(87191/100000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((408257/1000000),(558203/1000000)), ((51389/250000),(383049/1000000)), ((16979/25000),(13612/15625)), ((458923/1000000),(53793/62500)), ((594269/1000000),(13612/15625)), ((178769/250000),(53793/62500)), ((342919/1000000),(24397/50000)), ((69579/500000),(116001/500000)), ((347171/1000000),(670899/1000000)), ((259423/500000),(192677/250000)), ((104777/125000),1), ((69579/500000),(142791/250000)), ((51389/250000),(259127/500000)), ((177619/200000),1)]
def cutGroup9 : List Cut := [⟨26,11,true,(69579/500000)⟩, ⟨27,2,false,(13612/15625)⟩, ⟨27,11,false,(142791/250000)⟩, ⟨28,4,false,(13612/15625)⟩, ⟨29,3,false,(53793/62500)⟩, ⟨30,5,false,(53793/62500)⟩, ⟨31,12,true,(51389/250000)⟩, ⟨32,1,true,(51389/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((419163/1000000),(553869/1000000)), ((210633/1000000),(7427/20000)), ((352687/500000),(13612/15625)), ((492257/1000000),(53793/62500)), ((628651/1000000),(13612/15625)), ((362991/500000),(53793/62500)), ((342919/1000000),(24397/50000)), ((69579/500000),(116001/500000)), ((347171/1000000),(670899/1000000)), ((259423/500000),(192677/250000)), ((104777/125000),1), ((69579/500000),(142791/250000)), ((51389/250000),(259127/500000)), ((177619/200000),1)]
def cutGroup10 : List Cut := [⟨33,3,true,(492257/1000000)⟩, ⟨35,4,true,(628651/1000000)⟩, ⟨0,0,true,(419163/1000000)⟩, ⟨0,1,false,(7427/20000)⟩, ⟨0,2,true,(352687/500000)⟩, ⟨1,1,true,(210633/1000000)⟩, ⟨3,0,false,(553869/1000000)⟩, ⟨3,5,true,(362991/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((419163/1000000),(553869/1000000)), ((210633/1000000),(7427/20000)), ((352687/500000),(174163/200000)), ((492257/1000000),(53793/62500)), ((628651/1000000),(13612/15625)), ((362991/500000),(429603/500000)), ((342919/1000000),(24397/50000)), ((14087/100000),(116001/500000)), ((347171/1000000),(670899/1000000)), ((259423/500000),(192677/250000)), ((430811/500000),1), ((70397/500000),(272517/500000)), ((210633/1000000),(259127/500000)), ((898987/1000000),1)]
def cutGroup11 : List Cut := [⟨4,12,true,(210633/1000000)⟩, ⟨5,11,true,(70397/500000)⟩, ⟨6,2,false,(174163/200000)⟩, ⟨6,10,true,(430811/500000)⟩, ⟨6,11,false,(272517/500000)⟩, ⟨7,5,false,(429603/500000)⟩, ⟨7,13,true,(898987/1000000)⟩, ⟨8,7,true,(14087/100000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((419163/1000000),(553869/1000000)), ((210633/1000000),(7427/20000)), ((352687/500000),(174163/200000)), ((492257/1000000),(53793/62500)), ((628651/1000000),(13612/15625)), ((362991/500000),(429603/500000)), ((356257/1000000),(30089/62500)), ((14087/100000),(220481/1000000)), ((357747/1000000),(4129/6250)), ((67289/125000),(383593/500000)), ((430811/500000),1), ((70397/500000),(272517/500000)), ((210633/1000000),(103183/200000)), ((898987/1000000),1)]
def cutGroup12 : List Cut := [⟨9,12,false,(103183/200000)⟩, ⟨18,6,true,(356257/1000000)⟩, ⟨19,8,false,(4129/6250)⟩, ⟨20,8,true,(357747/1000000)⟩, ⟨21,9,false,(383593/500000)⟩, ⟨22,6,false,(30089/62500)⟩, ⟨22,7,false,(220481/1000000)⟩, ⟨23,9,true,(67289/125000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((419163/1000000),(553869/1000000)), ((210633/1000000),(7427/20000)), ((352687/500000),(174107/200000)), ((492257/1000000),(85907/100000)), ((628651/1000000),(174107/200000)), ((362991/500000),(85907/100000)), ((356257/1000000),(30089/62500)), ((14087/100000),(220481/1000000)), ((357747/1000000),(4129/6250)), ((67289/125000),(383593/500000)), ((430811/500000),1), ((14087/100000),(8493/15625)), ((210633/1000000),(103183/200000)), ((898987/1000000),1)]
def cutGroup13 : List Cut := [⟨24,3,false,(429603/500000)⟩, ⟨25,4,false,(174163/200000)⟩, ⟨26,11,true,(14087/100000)⟩, ⟨27,2,false,(174107/200000)⟩, ⟨27,11,false,(8493/15625)⟩, ⟨28,4,false,(174107/200000)⟩, ⟨29,3,false,(85907/100000)⟩, ⟨30,5,false,(85907/100000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def cutGroup14 : List Cut := [⟨31,12,true,(13213/62500)⟩, ⟨32,1,true,(13213/62500)⟩, ⟨33,3,true,(503163/1000000)⟩, ⟨35,4,true,(128091/200000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state10, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck13
  have hbox := refineBox_sound hbox hf cutCheck14
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hEHQ hAFP hAFQ hACP hAEQ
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
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  exact coordinate_bounds p hs hstate10

end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (3,9,7) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,6,8) true, Bracket.fact (0,4,6) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) false, Bracket.fact (0,4,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) false :: Bracket.fact (0,4,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-46150515037/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    apply Bracket.fact_intro (0,4,6) false
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 6 true
            [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((-57151897/250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,6) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,8) true) := by
    apply Bracket.fact_intro (0,6,8) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 8 false
            [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10])] ((-9302963243/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,8) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-19343159363/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((11866124201/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((7894689517/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-1205837577/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,4,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-18821623199/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((13793022663/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-6614815419/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-23104505251/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-24889411609/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,1,6) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-329831354257/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((4617474561/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,7,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-84975756019/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-4268654361/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,7,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-76931911567/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (1,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-59117595103/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (6,8,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (3,9,7) false) := by
    apply Bracket.fact_intro (3,9,7) false
    change sarea (W 3) (W 9) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 3 9 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (3,9,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (3,9,7) true) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,9,7) true hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (2,3,9)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
          [(1,[2, 13]), (-1,[1, 13])] ((659127/1000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (3,9,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨139, false, (15327181579/25000000000)⟩, ⟨359, false, (659127/1000000)⟩, ⟨135, false, (174107/200000)⟩, ⟨349, false, (35948868581/50000000000)⟩, ⟨278, false, (292190983591/500000000000)⟩, ⟨125, false, (16003697159/20000000000)⟩, ⟨249, false, (49287/62500)⟩, ⟨124, false, (85907/100000)⟩, ⟨237, false, (252836503311/500000000000)⟩, ⟨123, false, (56623623189/100000000000)⟩, ⟨234, false, (56623623189/100000000000)⟩, ⟨56, false, (574308255009/1000000000000)⟩, ⟨15, false, (76590888049/200000000000)⟩, ⟨49, false, (70384841/125000000)⟩, ⟨14, false, (439907/1000000)⟩, ⟨45, false, (26351939/50000000)⟩, ⟨13, false, (76590888049/200000000000)⟩, ⟨35, false, (174107/200000)⟩, ⟨34, false, (163911430507/200000000000)⟩, ⟨24, false, (13344107827/20000000000)⟩, ⟨23, false, (365070012363/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (149223533981/1000000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (14093/100000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (104885342259/500000000000)⟩, ⟨135, true, (64960403467/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106402052367/200000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (11878315231/62500000000)⟩, ⟨128, true, (102060180401/250000000000)⟩, ⟨127, true, (18821623199/100000000000)⟩, ⟨124, true, (12864763287/20000000000)⟩, ⟨239, true, (37535404211/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (41753/125000)⟩, ⟨234, true, (21008564739/125000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (90132400421/250000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (669417378389/1000000000000)⟩, ⟨34, true, (29900901/62500000)⟩, ⟨29, true, (11878315231/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (391248627661/1000000000000)⟩, ⟨24, true, (54615159/125000000)⟩, ⟨23, true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,9) false (15327181579/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((15327181579/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (659127/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((659127/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (174107/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((174107/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (35948868581/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((35948868581/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,8) false (292190983591/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 false
              [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9])] ((292190983591/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (16003697159/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((16003697159/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (49287/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((49287/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (85907/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((85907/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (252836503311/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((252836503311/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (56623623189/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((56623623189/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (56623623189/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((56623623189/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (574308255009/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((574308255009/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (76590888049/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((76590888049/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (70384841/125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((70384841/125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (439907/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((439907/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (26351939/50000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((26351939/50000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (76590888049/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((76590888049/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (174107/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((174107/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (163911430507/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((163911430507/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (13344107827/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((13344107827/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (365070012363/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((365070012363/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (1,6,9) true (149223533981/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 9 false
              [(-1,[6, 13]), (1,[5, 6]), (1,[7, 12]), (-1,[5, 12])] ((-149223533981/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (14093/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-14093/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,1,9) false (104885342259/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 true
              [(-1,[2, 13]), (-1,[5, 12]), (1,[2, 5])] ((-104885342259/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,1) true (64960403467/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-64960403467/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (106402052367/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-106402052367/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (11878315231/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-11878315231/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,8) false (102060180401/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-102060180401/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,7) false (18821623199/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-18821623199/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (12864763287/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-12864763287/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,9) true (37535404211/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 false
              [(-1,[2, 13]), (1,[1, 13])] ((-37535404211/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,5) true (41753/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-41753/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,4) true (21008564739/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-21008564739/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (90132400421/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-90132400421/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (669417378389/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-669417378389/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (29900901/62500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-29900901/62500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (11878315231/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-11878315231/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (391248627661/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-391248627661/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (54615159/125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-54615159/125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,2,3,4,1⟩
def clause : Clause := [[(-1,[23, 14]), (1,[24, 13]), (-1,[12, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(-1,[34, 57]), (-1,[35, 47]), (1,[37, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,1,6,7,8⟩
def clause : Clause := [[(1,[126, 278]), (-1,[127, 268]), (-1,[128, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,4,6⟩
def clause : Clause := [[(1,[23, 346]), (-1,[34, 236]), (-1,[36, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,6⟩
def clause : Clause := [[(1,[23, 356]), (-1,[35, 236]), (-1,[36, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,6,9⟩
def clause : Clause := [[(1,[23, 369]), (-1,[36, 239]), (-1,[39, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 6 0 2 4 1
def clause : Clause := [[(1,[24, 136]), (-1,[124, 36]), (-1,[14, 236]), (-1,[12, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 7 2 4 1 9
def clause : Clause := [[(-1,[124, 379]), (-1,[149, 237]), (-1,[129, 347]), (1,[249, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 9 0 4 1 7
def clause : Clause := [[(-1,[14, 379]), (-1,[147, 39]), (1,[17, 349]), (-1,[47, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 9 2 4 1 7
def clause : Clause := [[(-1,[124, 379]), (-1,[147, 239]), (1,[127, 349]), (-1,[247, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.supportPent (4,5,9,1,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def terms : SignedPoly := [(1,[(2,3,4)]),(-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨2,0,3,6,7⟩
def clause : Clause := [[(-1,[23, 267]), (1,[26, 237]), (-1,[27, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨2,3,1,6,7⟩
def clause : Clause := [[(-1,[123, 267]), (-1,[236, 127]), (1,[237, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 0 4 3 1 7 9
def clause : Clause := [[(1,[137, 49]), (-1,[179, 34]), (-1,[379, 14]), (-1,[139, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 6 0 3 7 9
def clause : Clause := [[(1,[37, 269]), (-1,[379, 26]), (-1,[79, 236]), (-1,[39, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 7 0 2 4 1
def clause : Clause := [[(-1,[24, 137]), (1,[124, 37]), (-1,[14, 237]), (-1,[12, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (-1,[379, 124]), (1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,3,6)
def clause : Clause := [[(1,[23]), (-1,[36]), (-1,[26]), (-1,[236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,2,3) 6
def clause : Clause := [[(1,[23]), (-1,[26]), (-1,[236]), (-1,[36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨2,3,6,7,9⟩
def clause : Clause := [[(-1,[236, 279]), (1,[237, 269]), (-1,[239, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨3,0,2,6,7⟩
def clause : Clause := [[(1,[23, 367]), (-1,[36, 237]), (-1,[37, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C22.terms (by simpa [C22.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.1) (by decide +kernel),
    signed_clause hs C23.terms (by
      have h := p.upper_area.1
      norm_num [C23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [63, 52, 60, 57, 19], ⟨13, true, (22919/125000)⟩⟩, ⟨.polynomial 1, [58, 51, 57, 52, 16], ⟨37, true, (202543/1000000)⟩⟩, ⟨.polynomial 2, [43, 39, 42, 40, 6], ⟨126, true, (94921/1000000)⟩⟩, ⟨.polynomial 3, [60, 49, 58, 51, 23], ⟨346, true, (10293/62500)⟩⟩, ⟨.polynomial 4, [60, 50, 59, 51, 24], ⟨356, true, (127811/500000)⟩⟩, ⟨.polynomial 5, [60, 48, 59, 51, 25], ⟨369, true, (168339/1000000)⟩⟩, ⟨.polynomial 6, [68, 33, 57, 48, 20], ⟨247, true, (114177/500000)⟩⟩, ⟨.polynomial 7, [64, 34, 58, 42, 21], ⟨347, true, (53403/250000)⟩⟩]
def state0 : List Endpoint := [⟨347, true, (53403/250000)⟩, ⟨247, true, (114177/500000)⟩, ⟨369, true, (168339/1000000)⟩, ⟨356, true, (127811/500000)⟩, ⟨346, true, (10293/62500)⟩, ⟨126, true, (94921/1000000)⟩, ⟨37, true, (202543/1000000)⟩, ⟨13, true, (22919/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [64, 32, 58, 3, 19], ⟨357, true, (29959/200000)⟩⟩, ⟨.polynomial 9, [8, 34, 58, 42, 9], ⟨15, true, (7897/62500)⟩⟩, ⟨.polynomial 10, [52, 35, 49, 40, 15], ⟨149, true, (108231/1000000)⟩⟩, ⟨.polynomial 11, [53, 66, 63, 57, 71, 7, 30], ⟨136, true, (151503/1000000)⟩⟩, ⟨.polynomial 12, [54, 43, 1, 57, 51, 4, 18], ⟨137, true, (16563/100000)⟩⟩, ⟨.polynomial 13, [65, 44, 40, 67, 64, 45, 16], ⟨17, true, (109857/1000000)⟩⟩, ⟨.polynomial 14, [56, 45, 41, 57, 7, 46, 17], ⟨127, true, (18867/100000)⟩⟩, ⟨.polynomial 15, [71, 36, 5, 46, 14, 38, 17], ⟨79, true, (523/5000)⟩⟩]
def state1 : List Endpoint := [⟨79, true, (523/5000)⟩, ⟨127, true, (18867/100000)⟩, ⟨17, true, (109857/1000000)⟩, ⟨137, true, (16563/100000)⟩, ⟨136, true, (151503/1000000)⟩, ⟨149, true, (108231/1000000)⟩, ⟨15, true, (7897/62500)⟩, ⟨357, true, (29959/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [67, 2, 43], ⟨14, true, (295857/1000000)⟩⟩, ⟨.polynomial 17, [63, 14, 5], ⟨123, true, (10607/31250)⟩⟩, ⟨.polynomial 18, [64, 54, 12], ⟨239, true, (354339/1000000)⟩⟩, ⟨.polynomial 19, [10, 50, 42], ⟨359, true, (67159/200000)⟩⟩, ⟨.polynomial 20, [73, 34], ⟨145, true, (6361/40000)⟩⟩, ⟨.polynomial 21, [4, 36], ⟨15, true, (71717/500000)⟩⟩, ⟨.polynomial 22, [85], ⟨234, true, (279/1000)⟩⟩, ⟨.polynomial 23, [2], ⟨134, false, (33639/40000)⟩⟩]
def state2 : List Endpoint := [⟨134, false, (33639/40000)⟩, ⟨234, true, (279/1000)⟩, ⟨15, true, (71717/500000)⟩, ⟨145, true, (6361/40000)⟩, ⟨359, true, (67159/200000)⟩, ⟨239, true, (354339/1000000)⟩, ⟨123, true, (10607/31250)⟩, ⟨14, true, (295857/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [44, 70, 79, 83, 81, 1], ⟨346, true, (48237/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,9, false⟩, [45, 71, 80, 84, 79, 6], ⟨369, true, (182109/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [43, 17, 76, 24, 75, 58, 51], ⟨179, true, (52737/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,6, true⟩, [42, 56, 77, 78, 82, 2, 22], ⟨367, true, (34833/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,3, true⟩, [42, 55, 14, 79, 46, 44], ⟨37, false, (110799/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,1, true⟩, [37, 1, 67, 75, 11, 14], ⟨126, true, (97123/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, true⟩, [6, 57, 17, 22, 40, 39], ⟨237, false, (503619/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [7, 58, 18, 23, 11, 59, 56], ⟨579, true, (119849/1000000)⟩⟩]
def state3 : List Endpoint := [⟨579, true, (119849/1000000)⟩, ⟨237, false, (503619/1000000)⟩, ⟨126, true, (97123/1000000)⟩, ⟨37, false, (110799/200000)⟩, ⟨367, true, (34833/250000)⟩, ⟨179, true, (52737/500000)⟩, ⟨369, true, (182109/1000000)⟩, ⟨346, true, (48237/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨579, true, (119849/1000000)⟩, ⟨237, false, (503619/1000000)⟩, ⟨126, true, (97123/1000000)⟩, ⟨37, false, (110799/200000)⟩, ⟨367, true, (34833/250000)⟩, ⟨179, true, (52737/500000)⟩, ⟨369, true, (182109/1000000)⟩, ⟨346, true, (48237/250000)⟩, ⟨134, false, (33639/40000)⟩, ⟨15, true, (71717/500000)⟩, ⟨145, true, (6361/40000)⟩, ⟨123, true, (10607/31250)⟩, ⟨14, true, (295857/1000000)⟩, ⟨79, true, (523/5000)⟩, ⟨136, true, (151503/1000000)⟩, ⟨357, true, (29959/200000)⟩, ⟨347, true, (53403/250000)⟩, ⟨247, true, (114177/500000)⟩, ⟨13, true, (22919/125000)⟩, ⟨359, false, (659127/1000000)⟩, ⟨135, false, (174107/200000)⟩, ⟨349, false, (35948868581/50000000000)⟩, ⟨249, false, (49287/62500)⟩, ⟨124, false, (85907/100000)⟩, ⟨123, false, (56623623189/100000000000)⟩, ⟨15, false, (76590888049/200000000000)⟩, ⟨49, false, (70384841/125000000)⟩, ⟨45, false, (26351939/50000000)⟩, ⟨24, false, (13344107827/20000000000)⟩, ⟨23, false, (365070012363/1000000000000)⟩, ⟨169, true, (149223533981/1000000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (104885342259/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106402052367/200000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (11878315231/62500000000)⟩, ⟨124, true, (12864763287/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (90132400421/250000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (669417378389/1000000000000)⟩, ⟨34, true, (29900901/62500000)⟩, ⟨29, true, (11878315231/62500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (391248627661/1000000000000)⟩, ⟨24, true, (54615159/125000000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 14, 15, 16, 20, 23, 24, 25, 31, 33, 34, 35, 38, 39, 41, 44, 45, 47, 51, 52, 54, 56, 57, 58, 59, 60, 63, 64, 66, 67, 68, 69, 70, 71, 74, 76, 78, 81, 83, 86, 87, 88, 89, 90, 92, 93, 94, 95] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [21, 33, 36, 16, 18, 12, 47], ⟨17, true, (65463/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [22, 34, 37, 17, 12, 45, 44], ⟨127, true, (267993/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [21, 2, 38, 17, 59, 57, 55], ⟨27, true, (117307/500000)⟩⟩, ⟨.polynomial 24, [51, 2, 37], ⟨14, true, (158463/500000)⟩⟩, ⟨.polynomial 25, [50, 6, 18], ⟨123, true, (170813/500000)⟩⟩, ⟨.polynomial 26, [51, 47, 9], ⟨237, true, (81333/250000)⟩⟩, ⟨.polynomial 27, [52, 46, 12], ⟨239, true, (368109/1000000)⟩⟩, ⟨.polynomial 28, [22, 43, 7], ⟨359, true, (90661/250000)⟩⟩]
def state4 : List Endpoint := [⟨359, true, (90661/250000)⟩, ⟨239, true, (368109/1000000)⟩, ⟨237, true, (81333/250000)⟩, ⟨123, true, (170813/500000)⟩, ⟨14, true, (158463/500000)⟩, ⟨27, true, (117307/500000)⟩, ⟨127, true, (267993/1000000)⟩, ⟨17, true, (65463/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 0, [65, 4, 62, 60, 36], ⟨13, true, (199211/1000000)⟩⟩, ⟨.polynomial 29, [66, 51, 6, 55, 10], ⟨26, true, (18969/200000)⟩⟩, ⟨.polynomial 30, [5, 52, 56, 8, 11], ⟨126, true, (56287/500000)⟩⟩, ⟨.polynomial 5, [61, 4, 60, 57, 40], ⟨369, true, (185617/1000000)⟩⟩, ⟨.polynomial 31, [8, 44, 59, 22, 37], ⟨149, true, (1806/15625)⟩⟩, ⟨.polynomial 32, [18, 65, 49, 9, 50, 61, 39], ⟨137, true, (35321/200000)⟩⟩, ⟨.polynomial 33, [50, 4, 27, 60, 63, 56, 17], ⟨269, true, (94003/1000000)⟩⟩, ⟨.polynomial 11, [59, 65, 11, 61, 69, 22, 43], ⟨136, true, (160729/1000000)⟩⟩]
def state5 : List Endpoint := [⟨136, true, (160729/1000000)⟩, ⟨269, true, (94003/1000000)⟩, ⟨137, true, (35321/200000)⟩, ⟨149, true, (1806/15625)⟩, ⟨369, true, (185617/1000000)⟩, ⟨126, true, (56287/500000)⟩, ⟨26, true, (18969/200000)⟩, ⟨13, true, (199211/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 34, [72, 2, 12, 10, 70, 32, 39], ⟨37, true, (116483/500000)⟩⟩, ⟨.polynomial 35, [11, 4, 53, 61, 10, 51, 25], ⟨279, true, (78277/500000)⟩⟩, ⟨.polynomial 15, [69, 23, 27, 54, 9, 18, 38], ⟨79, true, (24771/200000)⟩⟩, ⟨.polynomial 36, [9, 69, 65], ⟨23, true, (56169/200000)⟩⟩, ⟨.polynomial 17, [66, 9, 4], ⟨123, true, (366303/1000000)⟩⟩, ⟨.polynomial 18, [67, 6, 9], ⟨239, true, (18631/50000)⟩⟩, ⟨.polynomial 21, [18, 49], ⟨15, true, (153649/1000000)⟩⟩, ⟨.polynomial 22, [3], ⟨234, true, (56169/200000)⟩⟩]
def state6 : List Endpoint := [⟨234, true, (56169/200000)⟩, ⟨15, true, (153649/1000000)⟩, ⟨239, true, (18631/50000)⟩, ⟨123, true, (366303/1000000)⟩, ⟨23, true, (56169/200000)⟩, ⟨79, true, (24771/200000)⟩, ⟨279, true, (78277/500000)⟩, ⟨37, true, (116483/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [53, 70, 74, 14, 76, 0], ⟨346, true, (96709/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,7, false⟩, [54, 71, 75, 15, 8, 19], ⟨367, true, (142223/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,9, false⟩, [55, 72, 76, 16, 75, 4], ⟨369, true, (93383/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [56, 73, 77, 17, 8, 9, 63], ⟨679, true, (2341/20000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,2, false⟩, [29, 2, 70, 74, 8, 25], ⟨26, true, (47593/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,1, true⟩, [30, 3, 71, 75, 8, 27], ⟨126, true, (117131/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,9, true⟩, [31, 4, 72, 76, 8, 12], ⟨269, true, (97719/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [53, 64, 13, 48, 85, 27, 78], ⟨17, true, (68727/500000)⟩⟩]
def state7 : List Endpoint := [⟨17, true, (68727/500000)⟩, ⟨269, true, (97719/1000000)⟩, ⟨126, true, (117131/1000000)⟩, ⟨26, true, (47593/500000)⟩, ⟨679, true, (2341/20000)⟩, ⟨369, true, (93383/500000)⟩, ⟨367, true, (142223/1000000)⟩, ⟨346, true, (96709/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [40, 66, 18, 48, 24, 67, 64], ⟨579, true, (61409/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [54, 66, 69, 49, 12, 77, 76], ⟨127, true, (27147/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [53, 1, 70, 49, 14, 89, 87], ⟨27, true, (117679/500000)⟩⟩, ⟨.polynomial 37, [6, 85, 81], ⟨23, true, (140593/500000)⟩⟩, ⟨.polynomial 24, [84, 4, 70], ⟨14, true, (161727/500000)⟩⟩, ⟨.polynomial 25, [83, 7, 21], ⟨123, true, (18543/50000)⟩⟩, ⟨.polynomial 26, [84, 80, 12], ⟨237, true, (328223/1000000)⟩⟩, ⟨.polynomial 27, [85, 8, 12], ⟨239, true, (75497/200000)⟩⟩]
def state8 : List Endpoint := [⟨239, true, (75497/200000)⟩, ⟨237, true, (328223/1000000)⟩, ⟨123, true, (18543/50000)⟩, ⟨14, true, (161727/500000)⟩, ⟨23, true, (140593/500000)⟩, ⟨27, true, (117679/500000)⟩, ⟨127, true, (27147/100000)⟩, ⟨579, true, (61409/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨239, true, (75497/200000)⟩, ⟨237, true, (328223/1000000)⟩, ⟨123, true, (18543/50000)⟩, ⟨14, true, (161727/500000)⟩, ⟨23, true, (140593/500000)⟩, ⟨27, true, (117679/500000)⟩, ⟨127, true, (27147/100000)⟩, ⟨579, true, (61409/500000)⟩, ⟨679, true, (2341/20000)⟩, ⟨346, true, (96709/500000)⟩, ⟨15, true, (153649/1000000)⟩, ⟨279, true, (78277/500000)⟩, ⟨37, true, (116483/500000)⟩, ⟨237, false, (503619/1000000)⟩, ⟨179, true, (52737/500000)⟩, ⟨134, false, (33639/40000)⟩, ⟨145, true, (6361/40000)⟩, ⟨357, true, (29959/200000)⟩, ⟨347, true, (53403/250000)⟩, ⟨247, true, (114177/500000)⟩, ⟨359, false, (659127/1000000)⟩, ⟨135, false, (174107/200000)⟩, ⟨349, false, (35948868581/50000000000)⟩, ⟨249, false, (49287/62500)⟩, ⟨124, false, (85907/100000)⟩, ⟨123, false, (56623623189/100000000000)⟩, ⟨15, false, (76590888049/200000000000)⟩, ⟨49, false, (70384841/125000000)⟩, ⟨45, false, (26351939/50000000)⟩, ⟨24, false, (13344107827/20000000000)⟩, ⟨23, false, (365070012363/1000000000000)⟩, ⟨169, true, (149223533981/1000000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (104885342259/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106402052367/200000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (11878315231/62500000000)⟩, ⟨124, true, (12864763287/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (90132400421/250000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (669417378389/1000000000000)⟩, ⟨34, true, (29900901/62500000)⟩, ⟨29, true, (11878315231/62500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (391248627661/1000000000000)⟩, ⟨24, true, (54615159/125000000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 12, 15, 17, 22, 23, 41, 45, 48, 50, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 28, [17, 37, 7], ⟨359, true, (365613/1000000)⟩⟩, ⟨.polynomial 38, [33, 8, 9], ⟨569, true, (83217/250000)⟩⟩, ⟨.polynomial 0, [6, 5, 56, 54, 31], ⟨13, true, (203/1000)⟩⟩, ⟨.polynomial 29, [7, 45, 8, 49, 16], ⟨26, true, (47693/500000)⟩⟩, ⟨.polynomial 30, [6, 46, 50, 10, 17], ⟨126, true, (59307/500000)⟩⟩, ⟨.polynomial 39, [51, 16, 5, 47, 18], ⟨269, true, (98617/1000000)⟩⟩, ⟨.polynomial 40, [56, 7, 18, 52, 36], ⟨367, true, (1787/12500)⟩⟩, ⟨.polynomial 5, [57, 7, 56, 53, 37], ⟨369, true, (94003/500000)⟩⟩]
def state9 : List Endpoint := [⟨369, true, (94003/500000)⟩, ⟨367, true, (1787/12500)⟩, ⟨269, true, (98617/1000000)⟩, ⟨126, true, (59307/500000)⟩, ⟨26, true, (47693/500000)⟩, ⟨13, true, (203/1000)⟩, ⟨569, true, (83217/250000)⟩, ⟨359, true, (365613/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 31, [11, 41, 55, 24, 34], ⟨149, true, (117169/1000000)⟩⟩, ⟨.polynomial 32, [23, 61, 46, 12, 47, 57, 36], ⟨137, true, (44421/250000)⟩⟩, ⟨.polynomial 11, [54, 60, 13, 56, 64, 19, 39], ⟨136, true, (20213/125000)⟩⟩, ⟨.polynomial 34, [67, 1, 14, 12, 65, 29, 35], ⟨37, true, (9483/40000)⟩⟩, ⟨.polynomial 35, [13, 3, 49, 56, 12, 47, 27], ⟨279, true, (158607/1000000)⟩⟩, ⟨.polynomial 15, [64, 27, 23, 50, 10, 20, 34], ⟨79, true, (1577/12500)⟩⟩, ⟨.polynomial 36, [10, 64, 60], ⟨23, true, (140693/500000)⟩⟩, ⟨.polynomial 17, [61, 10, 4], ⟨123, true, (186659/500000)⟩⟩]
def state10 : List Endpoint := [⟨123, true, (186659/500000)⟩, ⟨23, true, (140693/500000)⟩, ⟨79, true, (1577/12500)⟩, ⟨279, true, (158607/1000000)⟩, ⟨37, true, (9483/40000)⟩, ⟨136, true, (20213/125000)⟩, ⟨137, true, (44421/250000)⟩, ⟨149, true, (117169/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 41, [62, 58, 9], ⟨237, true, (1028/3125)⟩⟩, ⟨.polynomial 18, [63, 11, 9], ⟨239, true, (379623/1000000)⟩⟩, ⟨.polynomial 21, [21, 46], ⟨15, true, (156813/1000000)⟩⟩, ⟨.polynomial 22, [4], ⟨234, true, (140693/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [50, 66, 70, 16, 72, 0], ⟨346, true, (38711/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,7, false⟩, [51, 67, 71, 17, 9, 4], ⟨367, true, (72097/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,9, false⟩, [52, 68, 72, 18, 71, 4], ⟨369, true, (3771/20000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [53, 69, 73, 19, 26, 67, 63], ⟨146, true, (459409/1000000)⟩⟩]
def state11 : List Endpoint := [⟨146, true, (459409/1000000)⟩, ⟨369, true, (3771/20000)⟩, ⟨367, true, (72097/500000)⟩, ⟨346, true, (38711/200000)⟩, ⟨234, true, (140693/500000)⟩, ⟨15, true, (156813/1000000)⟩, ⟨239, true, (379623/1000000)⟩, ⟨237, true, (1028/3125)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [54, 70, 74, 20, 72, 43, 42], ⟨467, true, (79497/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [55, 71, 75, 21, 11, 12, 62], ⟨679, true, (1477/12500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, true⟩, [51, 15, 21, 72, 50, 41], ⟨146, false, (89273/125000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,2, false⟩, [40, 5, 69, 73, 12, 32], ⟨26, true, (95423/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,1, true⟩, [41, 6, 70, 74, 12, 34], ⟨126, true, (29767/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,9, true⟩, [42, 7, 71, 75, 11, 16], ⟨269, true, (99391/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [53, 64, 17, 49, 84, 33, 77], ⟨17, true, (2787/20000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [46, 66, 21, 49, 30, 67, 64], ⟨579, true, (123147/1000000)⟩⟩]
def state12 : List Endpoint := [⟨579, true, (123147/1000000)⟩, ⟨17, true, (2787/20000)⟩, ⟨269, true, (99391/1000000)⟩, ⟨126, true, (29767/250000)⟩, ⟨26, true, (95423/1000000)⟩, ⟨146, false, (89273/125000)⟩, ⟨679, true, (1477/12500)⟩, ⟨467, true, (79497/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [54, 66, 69, 50, 16, 76, 75], ⟨127, true, (136189/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [55, 67, 70, 51, 22, 9, 64], ⟨167, true, (2387/12500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [54, 2, 71, 51, 19, 89, 87], ⟨27, true, (14719/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [8, 1, 10, 70, 71, 68, 33], ⟨579, true, (24847/200000)⟩⟩, ⟨.polynomial 37, [8, 86, 82], ⟨23, true, (281423/1000000)⟩⟩, ⟨.polynomial 24, [85, 6, 72], ⟨14, true, (6507/20000)⟩⟩, ⟨.polynomial 25, [84, 9, 27], ⟨123, true, (93443/250000)⟩⟩, ⟨.polynomial 26, [85, 81, 17], ⟨237, true, (165097/500000)⟩⟩]
def state13 : List Endpoint := [⟨237, true, (165097/500000)⟩, ⟨123, true, (93443/250000)⟩, ⟨14, true, (6507/20000)⟩, ⟨23, true, (281423/1000000)⟩, ⟨579, true, (24847/200000)⟩, ⟨27, true, (14719/62500)⟩, ⟨167, true, (2387/12500)⟩, ⟨127, true, (136189/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨237, true, (165097/500000)⟩, ⟨123, true, (93443/250000)⟩, ⟨14, true, (6507/20000)⟩, ⟨23, true, (281423/1000000)⟩, ⟨579, true, (24847/200000)⟩, ⟨27, true, (14719/62500)⟩, ⟨127, true, (136189/500000)⟩, ⟨269, true, (99391/1000000)⟩, ⟨679, true, (1477/12500)⟩, ⟨369, true, (3771/20000)⟩, ⟨346, true, (38711/200000)⟩, ⟨15, true, (156813/1000000)⟩, ⟨279, true, (158607/1000000)⟩, ⟨37, true, (9483/40000)⟩, ⟨237, false, (503619/1000000)⟩, ⟨179, true, (52737/500000)⟩, ⟨134, false, (33639/40000)⟩, ⟨145, true, (6361/40000)⟩, ⟨357, true, (29959/200000)⟩, ⟨347, true, (53403/250000)⟩, ⟨247, true, (114177/500000)⟩, ⟨359, false, (659127/1000000)⟩, ⟨135, false, (174107/200000)⟩, ⟨349, false, (35948868581/50000000000)⟩, ⟨249, false, (49287/62500)⟩, ⟨124, false, (85907/100000)⟩, ⟨123, false, (56623623189/100000000000)⟩, ⟨15, false, (76590888049/200000000000)⟩, ⟨49, false, (70384841/125000000)⟩, ⟨45, false, (26351939/50000000)⟩, ⟨24, false, (13344107827/20000000000)⟩, ⟨23, false, (365070012363/1000000000000)⟩, ⟨169, true, (149223533981/1000000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (104885342259/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106402052367/200000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (11878315231/62500000000)⟩, ⟨124, true, (12864763287/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (90132400421/250000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (669417378389/1000000000000)⟩, ⟨34, true, (29900901/62500000)⟩, ⟨29, true, (11878315231/62500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (391248627661/1000000000000)⟩, ⟨24, true, (54615159/125000000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 7, 10, 14, 17, 19, 21, 27, 28, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 27, [47, 7, 9], ⟨239, true, (380941/1000000)⟩⟩, ⟨.polynomial 38, [34, 5, 9], ⟨569, true, (67079/200000)⟩⟩, ⟨.polynomial 0, [5, 4, 57, 55, 32], ⟨13, true, (40783/200000)⟩⟩, ⟨.polynomial 29, [6, 46, 8, 50, 17], ⟨26, true, (95457/1000000)⟩⟩, ⟨.polynomial 30, [5, 47, 51, 10, 18], ⟨126, true, (2983/25000)⟩⟩, ⟨.polynomial 39, [52, 17, 4, 48, 19], ⟨269, true, (49817/500000)⟩⟩, ⟨.polynomial 40, [57, 6, 19, 53, 37], ⟨367, true, (144509/1000000)⟩⟩, ⟨.polynomial 5, [58, 6, 57, 54, 38], ⟨369, true, (94443/500000)⟩⟩]
def state14 : List Endpoint := [⟨369, true, (94443/500000)⟩, ⟨367, true, (144509/1000000)⟩, ⟨269, true, (49817/500000)⟩, ⟨126, true, (2983/25000)⟩, ⟨26, true, (95457/1000000)⟩, ⟨13, true, (40783/200000)⟩, ⟨569, true, (67079/200000)⟩, ⟨239, true, (380941/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 31, [10, 42, 56, 25, 35], ⟨149, true, (117629/1000000)⟩⟩, ⟨.polynomial 32, [24, 62, 47, 11, 48, 58, 37], ⟨137, true, (177997/1000000)⟩⟩, ⟨.polynomial 11, [55, 61, 12, 57, 65, 20, 40], ⟨136, true, (40497/250000)⟩⟩, ⟨.polynomial 34, [68, 1, 13, 11, 66, 30, 36], ⟨37, true, (119353/500000)⟩⟩, ⟨.polynomial 35, [12, 3, 50, 57, 11, 48, 28], ⟨279, true, (39861/250000)⟩⟩, ⟨.polynomial 15, [65, 28, 24, 51, 10, 17, 35], ⟨79, true, (126959/1000000)⟩⟩, ⟨.polynomial 36, [10, 65, 61], ⟨23, true, (281457/1000000)⟩⟩, ⟨.polynomial 17, [62, 10, 4], ⟨123, true, (93577/250000)⟩⟩]
def state15 : List Endpoint := [⟨123, true, (93577/250000)⟩, ⟨23, true, (281457/1000000)⟩, ⟨79, true, (126959/1000000)⟩, ⟨279, true, (39861/250000)⟩, ⟨37, true, (119353/500000)⟩, ⟨136, true, (40497/250000)⟩, ⟨137, true, (177997/1000000)⟩, ⟨149, true, (117629/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 41, [63, 59, 9], ⟨237, true, (330509/1000000)⟩⟩, ⟨.polynomial 18, [64, 11, 9], ⟨239, true, (4769/12500)⟩⟩, ⟨.polynomial 21, [20, 47], ⟨15, true, (157733/1000000)⟩⟩, ⟨.polynomial 22, [4], ⟨234, true, (281457/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [51, 67, 71, 16, 73, 0], ⟨346, true, (193573/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,7, false⟩, [52, 68, 72, 17, 9, 4], ⟨367, true, (29001/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,9, false⟩, [53, 69, 73, 18, 72, 4], ⟨369, true, (189033/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [54, 70, 74, 19, 25, 68, 64], ⟨146, true, (460367/1000000)⟩⟩]
def state16 : List Endpoint := [⟨146, true, (460367/1000000)⟩, ⟨369, true, (189033/1000000)⟩, ⟨367, true, (29001/200000)⟩, ⟨346, true, (193573/1000000)⟩, ⟨234, true, (281457/1000000)⟩, ⟨15, true, (157733/1000000)⟩, ⟨239, true, (4769/12500)⟩, ⟨237, true, (330509/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [55, 71, 75, 20, 73, 44, 43], ⟨467, true, (159017/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [56, 72, 76, 21, 11, 12, 63], ⟨679, true, (118577/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, true⟩, [52, 15, 21, 73, 51, 42], ⟨146, false, (357081/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,2, false⟩, [41, 5, 70, 74, 12, 32], ⟨26, true, (95463/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,1, true⟩, [42, 6, 71, 75, 12, 34], ⟨126, true, (119419/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,9, true⟩, [43, 7, 72, 76, 11, 16], ⟨269, true, (12487/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [54, 65, 17, 50, 85, 32, 78], ⟨17, true, (69989/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [54, 66, 69, 50, 15, 76, 75], ⟨127, true, (136253/500000)⟩⟩]
def state17 : List Endpoint := [⟨127, true, (136253/500000)⟩, ⟨17, true, (69989/500000)⟩, ⟨269, true, (12487/125000)⟩, ⟨126, true, (119419/1000000)⟩, ⟨26, true, (95463/1000000)⟩, ⟨146, false, (357081/500000)⟩, ⟨679, true, (118577/1000000)⟩, ⟨467, true, (159017/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [55, 67, 70, 51, 21, 8, 64], ⟨167, true, (191121/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [54, 37, 71, 51, 18, 89, 87], ⟨27, true, (235669/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [7, 1, 9, 70, 71, 68, 32], ⟨579, true, (24913/200000)⟩⟩, ⟨.polynomial 37, [7, 86, 82], ⟨23, true, (281463/1000000)⟩⟩, ⟨.polynomial 24, [85, 5, 72], ⟨14, true, (162989/500000)⟩⟩, ⟨.polynomial 25, [84, 8, 26], ⟨123, true, (374407/1000000)⟩⟩, ⟨.polynomial 26, [85, 81, 16], ⟨237, true, (66201/200000)⟩⟩, ⟨.polynomial 27, [86, 9, 16], ⟨239, true, (381929/1000000)⟩⟩]
def state18 : List Endpoint := [⟨239, true, (381929/1000000)⟩, ⟨237, true, (66201/200000)⟩, ⟨123, true, (374407/1000000)⟩, ⟨14, true, (162989/500000)⟩, ⟨23, true, (281463/1000000)⟩, ⟨579, true, (24913/200000)⟩, ⟨27, true, (235669/1000000)⟩, ⟨167, true, (191121/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨239, true, (381929/1000000)⟩, ⟨237, true, (66201/200000)⟩, ⟨123, true, (374407/1000000)⟩, ⟨14, true, (162989/500000)⟩, ⟨23, true, (281463/1000000)⟩, ⟨579, true, (24913/200000)⟩, ⟨27, true, (235669/1000000)⟩, ⟨127, true, (136253/500000)⟩, ⟨679, true, (118577/1000000)⟩, ⟨346, true, (193573/1000000)⟩, ⟨15, true, (157733/1000000)⟩, ⟨279, true, (39861/250000)⟩, ⟨37, true, (119353/500000)⟩, ⟨237, false, (503619/1000000)⟩, ⟨179, true, (52737/500000)⟩, ⟨134, false, (33639/40000)⟩, ⟨145, true, (6361/40000)⟩, ⟨357, true, (29959/200000)⟩, ⟨347, true, (53403/250000)⟩, ⟨247, true, (114177/500000)⟩, ⟨359, false, (659127/1000000)⟩, ⟨135, false, (174107/200000)⟩, ⟨349, false, (35948868581/50000000000)⟩, ⟨249, false, (49287/62500)⟩, ⟨124, false, (85907/100000)⟩, ⟨123, false, (56623623189/100000000000)⟩, ⟨15, false, (76590888049/200000000000)⟩, ⟨49, false, (70384841/125000000)⟩, ⟨45, false, (26351939/50000000)⟩, ⟨24, false, (13344107827/20000000000)⟩, ⟨23, false, (365070012363/1000000000000)⟩, ⟨169, true, (149223533981/1000000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (104885342259/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106402052367/200000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (11878315231/62500000000)⟩, ⟨124, true, (12864763287/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (90132400421/250000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (669417378389/1000000000000)⟩, ⟨34, true, (29900901/62500000)⟩, ⟨29, true, (11878315231/62500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (391248627661/1000000000000)⟩, ⟨24, true, (54615159/125000000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 8, 14, 19, 21, 27, 28, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 38, [32, 5, 8], ⟨569, true, (168071/500000)⟩⟩, ⟨.polynomial 0, [5, 4, 55, 53, 30], ⟨13, true, (204199/1000000)⟩⟩, ⟨.polynomial 29, [6, 44, 8, 48, 15], ⟨26, true, (19099/200000)⟩⟩, ⟨.polynomial 30, [5, 45, 49, 10, 16], ⟨126, true, (119461/1000000)⟩⟩, ⟨.polynomial 39, [50, 15, 4, 46, 17], ⟨269, true, (99971/1000000)⟩⟩, ⟨.polynomial 40, [55, 6, 17, 51, 35], ⟨367, true, (145131/1000000)⟩⟩, ⟨.polynomial 5, [56, 6, 55, 52, 36], ⟨369, true, (94569/500000)⟩⟩, ⟨.polynomial 31, [10, 40, 54, 23, 33], ⟨149, true, (58891/500000)⟩⟩]
def state19 : List Endpoint := [⟨149, true, (58891/500000)⟩, ⟨369, true, (94569/500000)⟩, ⟨367, true, (145131/1000000)⟩, ⟨269, true, (99971/1000000)⟩, ⟨126, true, (119461/1000000)⟩, ⟨26, true, (19099/200000)⟩, ⟨13, true, (204199/1000000)⟩, ⟨569, true, (168071/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 32, [22, 60, 45, 11, 46, 56, 35], ⟨137, true, (178101/1000000)⟩⟩, ⟨.polynomial 11, [53, 59, 12, 55, 63, 18, 38], ⟨136, true, (81039/500000)⟩⟩, ⟨.polynomial 34, [66, 1, 13, 11, 64, 28, 34], ⟨37, true, (59827/250000)⟩⟩, ⟨.polynomial 35, [12, 3, 48, 55, 11, 46, 26], ⟨279, true, (159727/1000000)⟩⟩, ⟨.polynomial 15, [63, 26, 22, 49, 10, 17, 33], ⟨79, true, (15897/125000)⟩⟩, ⟨.polynomial 36, [10, 63, 59], ⟨23, true, (56299/200000)⟩⟩, ⟨.polynomial 17, [60, 10, 4], ⟨123, true, (374539/1000000)⟩⟩, ⟨.polynomial 41, [61, 57, 9], ⟨237, true, (331131/1000000)⟩⟩]
def state20 : List Endpoint := [⟨237, true, (331131/1000000)⟩, ⟨123, true, (374539/1000000)⟩, ⟨23, true, (56299/200000)⟩, ⟨79, true, (15897/125000)⟩, ⟨279, true, (159727/1000000)⟩, ⟨37, true, (59827/250000)⟩, ⟨136, true, (81039/500000)⟩, ⟨137, true, (178101/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 18, [62, 11, 9], ⟨239, true, (382109/1000000)⟩⟩, ⟨.polynomial 21, [20, 45], ⟨15, true, (158037/1000000)⟩⟩, ⟨.polynomial 22, [4], ⟨234, true, (56299/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [49, 65, 69, 16, 71, 0], ⟨346, true, (193583/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,7, false⟩, [50, 66, 70, 17, 9, 4], ⟨367, true, (36329/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,9, false⟩, [51, 67, 71, 18, 70, 4], ⟨369, true, (189183/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [52, 68, 72, 19, 25, 66, 62], ⟨146, true, (115173/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [53, 69, 73, 20, 71, 42, 41], ⟨467, true, (15903/100000)⟩⟩]
def state21 : List Endpoint := [⟨467, true, (15903/100000)⟩, ⟨146, true, (115173/250000)⟩, ⟨369, true, (189183/1000000)⟩, ⟨367, true, (36329/250000)⟩, ⟨346, true, (193583/1000000)⟩, ⟨234, true, (56299/200000)⟩, ⟨15, true, (158037/1000000)⟩, ⟨239, true, (382109/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [54, 70, 74, 21, 11, 12, 61], ⟨679, true, (7419/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, true⟩, [50, 15, 21, 71, 49, 40], ⟨146, false, (714157/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,2, false⟩, [39, 5, 68, 72, 12, 32], ⟨26, true, (95501/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,1, true⟩, [40, 6, 69, 73, 12, 34], ⟨126, true, (23897/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,9, true⟩, [41, 7, 70, 74, 11, 16], ⟨269, true, (100057/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [52, 63, 17, 48, 83, 32, 76], ⟨17, true, (140189/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [52, 64, 67, 48, 15, 74, 73], ⟨127, true, (34067/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [53, 65, 68, 49, 21, 8, 62], ⟨167, true, (95587/500000)⟩⟩]
def state22 : List Endpoint := [⟨167, true, (95587/500000)⟩, ⟨127, true, (34067/125000)⟩, ⟨17, true, (140189/1000000)⟩, ⟨269, true, (100057/1000000)⟩, ⟨126, true, (23897/200000)⟩, ⟨26, true, (95501/1000000)⟩, ⟨146, false, (714157/1000000)⟩, ⟨679, true, (7419/62500)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [52, 37, 69, 49, 18, 87, 85], ⟨27, true, (117861/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [7, 1, 9, 68, 69, 66, 32], ⟨579, true, (62331/500000)⟩⟩, ⟨.polynomial 37, [7, 84, 80], ⟨23, true, (281501/1000000)⟩⟩, ⟨.polynomial 24, [83, 5, 70], ⟨14, true, (326189/1000000)⟩⟩, ⟨.polynomial 25, [82, 8, 26], ⟨123, true, (374563/1000000)⟩⟩, ⟨.polynomial 26, [83, 79, 16], ⟨237, true, (82829/250000)⟩⟩, ⟨.polynomial 27, [84, 9, 16], ⟨239, true, (2389/6250)⟩⟩, ⟨.polynomial 38, [71, 5, 14], ⟨569, true, (168183/500000)⟩⟩]
def state23 : List Endpoint := [⟨569, true, (168183/500000)⟩, ⟨239, true, (2389/6250)⟩, ⟨237, true, (82829/250000)⟩, ⟨123, true, (374563/1000000)⟩, ⟨14, true, (326189/1000000)⟩, ⟨23, true, (281501/1000000)⟩, ⟨579, true, (62331/500000)⟩, ⟨27, true, (117861/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨569, true, (168183/500000)⟩, ⟨239, true, (2389/6250)⟩, ⟨237, true, (82829/250000)⟩, ⟨123, true, (374563/1000000)⟩, ⟨14, true, (326189/1000000)⟩, ⟨23, true, (281501/1000000)⟩, ⟨579, true, (62331/500000)⟩, ⟨27, true, (117861/500000)⟩, ⟨127, true, (34067/125000)⟩, ⟨346, true, (193583/1000000)⟩, ⟨15, true, (158037/1000000)⟩, ⟨279, true, (159727/1000000)⟩, ⟨37, true, (59827/250000)⟩, ⟨237, false, (503619/1000000)⟩, ⟨179, true, (52737/500000)⟩, ⟨134, false, (33639/40000)⟩, ⟨145, true, (6361/40000)⟩, ⟨357, true, (29959/200000)⟩, ⟨347, true, (53403/250000)⟩, ⟨247, true, (114177/500000)⟩, ⟨359, false, (659127/1000000)⟩, ⟨135, false, (174107/200000)⟩, ⟨349, false, (35948868581/50000000000)⟩, ⟨249, false, (49287/62500)⟩, ⟨124, false, (85907/100000)⟩, ⟨123, false, (56623623189/100000000000)⟩, ⟨15, false, (76590888049/200000000000)⟩, ⟨49, false, (70384841/125000000)⟩, ⟨45, false, (26351939/50000000)⟩, ⟨24, false, (13344107827/20000000000)⟩, ⟨23, false, (365070012363/1000000000000)⟩, ⟨169, true, (149223533981/1000000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (104885342259/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106402052367/200000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨124, true, (12864763287/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (90132400421/250000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (669417378389/1000000000000)⟩, ⟨34, true, (29900901/62500000)⟩, ⟨29, true, (11878315231/62500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (391248627661/1000000000000)⟩, ⟨24, true, (54615159/125000000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 9, 20, 22, 28, 29, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 0, [5, 4, 53, 51, 29], ⟨13, true, (204307/1000000)⟩⟩, ⟨.polynomial 29, [6, 43, 8, 46, 14], ⟨26, true, (11939/125000)⟩⟩, ⟨.polynomial 30, [5, 44, 47, 10, 15], ⟨126, true, (23899/200000)⟩⟩, ⟨.polynomial 39, [48, 14, 4, 45, 16], ⟨269, true, (100081/1000000)⟩⟩, ⟨.polynomial 40, [53, 6, 16, 49, 34], ⟨367, true, (145363/1000000)⟩⟩, ⟨.polynomial 5, [54, 6, 53, 50, 35], ⟨369, true, (189217/1000000)⟩⟩, ⟨.polynomial 31, [10, 39, 52, 22, 32], ⟨149, true, (117833/1000000)⟩⟩, ⟨.polynomial 32, [21, 58, 44, 11, 45, 54, 34], ⟨137, true, (35627/200000)⟩⟩]
def state24 : List Endpoint := [⟨137, true, (35627/200000)⟩, ⟨149, true, (117833/1000000)⟩, ⟨369, true, (189217/1000000)⟩, ⟨367, true, (145363/1000000)⟩, ⟨269, true, (100081/1000000)⟩, ⟨126, true, (23899/200000)⟩, ⟨26, true, (11939/125000)⟩, ⟨13, true, (204307/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 11, [51, 57, 12, 53, 61, 17, 37], ⟨136, true, (40527/250000)⟩⟩, ⟨.polynomial 34, [64, 1, 13, 11, 62, 27, 33], ⟨37, true, (59881/250000)⟩⟩, ⟨.polynomial 35, [12, 3, 47, 53, 11, 45, 25], ⟨279, true, (6393/40000)⟩⟩, ⟨.polynomial 15, [61, 25, 21, 48, 10, 17, 32], ⟨79, true, (63623/500000)⟩⟩, ⟨.polynomial 36, [10, 61, 57], ⟨23, true, (35189/125000)⟩⟩, ⟨.polynomial 41, [58, 55, 8], ⟨237, true, (331363/1000000)⟩⟩, ⟨.polynomial 18, [59, 10, 8], ⟨239, true, (191149/500000)⟩⟩, ⟨.polynomial 21, [19, 43], ⟨15, true, (158139/1000000)⟩⟩]
def state25 : List Endpoint := [⟨15, true, (158139/1000000)⟩, ⟨239, true, (191149/500000)⟩, ⟨237, true, (331363/1000000)⟩, ⟨23, true, (35189/125000)⟩, ⟨79, true, (63623/500000)⟩, ⟨279, true, (6393/40000)⟩, ⟨37, true, (59881/250000)⟩, ⟨136, true, (40527/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 22, [3], ⟨234, true, (35189/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [47, 62, 66, 15, 68, 0], ⟨346, true, (193587/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,7, false⟩, [48, 63, 67, 16, 8, 4], ⟨367, true, (14543/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,9, false⟩, [49, 64, 68, 17, 67, 4], ⟨369, true, (11827/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [50, 65, 69, 18, 24, 63, 60], ⟨146, true, (115201/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [51, 66, 70, 19, 68, 40, 39], ⟨467, true, (39759/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [52, 67, 71, 20, 10, 11, 59], ⟨679, true, (118747/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, true⟩, [48, 14, 20, 68, 47, 38], ⟨146, false, (178539/250000)⟩⟩]
def state26 : List Endpoint := [⟨146, false, (178539/250000)⟩, ⟨679, true, (118747/1000000)⟩, ⟨467, true, (39759/250000)⟩, ⟨146, true, (115201/250000)⟩, ⟨369, true, (11827/62500)⟩, ⟨367, true, (14543/100000)⟩, ⟨346, true, (193587/1000000)⟩, ⟨234, true, (35189/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 0,2, false⟩, [37, 5, 66, 69, 11, 31], ⟨26, true, (47757/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,9, true⟩, [38, 6, 67, 70, 10, 14], ⟨269, true, (10011/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [49, 60, 15, 45, 79, 30, 72], ⟨17, true, (7013/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [49, 61, 64, 45, 18, 6, 58], ⟨167, true, (191193/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [48, 34, 65, 45, 15, 82, 80], ⟨27, true, (117869/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 1, 7, 64, 65, 62, 29], ⟨579, true, (31173/250000)⟩⟩, ⟨.polynomial 37, [5, 79, 75], ⟨23, true, (140757/500000)⟩⟩, ⟨.polynomial 24, [78, 4, 66], ⟨14, true, (16313/50000)⟩⟩]
def state27 : List Endpoint := [⟨14, true, (16313/50000)⟩, ⟨23, true, (140757/500000)⟩, ⟨579, true, (31173/250000)⟩, ⟨27, true, (117869/500000)⟩, ⟨167, true, (191193/1000000)⟩, ⟨17, true, (7013/50000)⟩, ⟨269, true, (10011/100000)⟩, ⟨26, true, (47757/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨14, true, (16313/50000)⟩, ⟨23, true, (140757/500000)⟩, ⟨579, true, (31173/250000)⟩, ⟨27, true, (117869/500000)⟩, ⟨269, true, (10011/100000)⟩, ⟨146, false, (178539/250000)⟩, ⟨679, true, (118747/1000000)⟩, ⟨369, true, (11827/62500)⟩, ⟨367, true, (14543/100000)⟩, ⟨346, true, (193587/1000000)⟩, ⟨15, true, (158139/1000000)⟩, ⟨279, true, (6393/40000)⟩, ⟨37, true, (59881/250000)⟩, ⟨237, false, (503619/1000000)⟩, ⟨179, true, (52737/500000)⟩, ⟨134, false, (33639/40000)⟩, ⟨145, true, (6361/40000)⟩, ⟨357, true, (29959/200000)⟩, ⟨347, true, (53403/250000)⟩, ⟨247, true, (114177/500000)⟩, ⟨359, false, (659127/1000000)⟩, ⟨135, false, (174107/200000)⟩, ⟨349, false, (35948868581/50000000000)⟩, ⟨249, false, (49287/62500)⟩, ⟨124, false, (85907/100000)⟩, ⟨15, false, (76590888049/200000000000)⟩, ⟨49, false, (70384841/125000000)⟩, ⟨45, false, (26351939/50000000)⟩, ⟨24, false, (13344107827/20000000000)⟩, ⟨23, false, (365070012363/1000000000000)⟩, ⟨169, true, (149223533981/1000000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (104885342259/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106402052367/200000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨124, true, (12864763287/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (90132400421/250000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (669417378389/1000000000000)⟩, ⟨34, true, (29900901/62500000)⟩, ⟨29, true, (11878315231/62500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (391248627661/1000000000000)⟩, ⟨24, true, (54615159/125000000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 6, 8, 9, 12, 13, 14, 16, 21, 22, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 26, [44, 41, 8], ⟨237, true, (33143/100000)⟩⟩, ⟨.polynomial 27, [45, 5, 8], ⟨239, true, (191171/500000)⟩⟩, ⟨.polynomial 38, [33, 4, 8], ⟨569, true, (336439/1000000)⟩⟩, ⟨.polynomial 0, [4, 3, 55, 53, 31], ⟨13, true, (204343/1000000)⟩⟩, ⟨.polynomial 29, [5, 45, 7, 48, 17], ⟨26, true, (95517/1000000)⟩⟩, ⟨.polynomial 39, [49, 16, 3, 46, 18], ⟨269, true, (50059/500000)⟩⟩, ⟨.polynomial 40, [54, 5, 18, 50, 35], ⟨367, true, (18181/125000)⟩⟩, ⟨.polynomial 5, [55, 5, 54, 51, 36], ⟨369, true, (189243/1000000)⟩⟩]
def state28 : List Endpoint := [⟨369, true, (189243/1000000)⟩, ⟨367, true, (18181/125000)⟩, ⟨269, true, (50059/500000)⟩, ⟨26, true, (95517/1000000)⟩, ⟨13, true, (204343/1000000)⟩, ⟨569, true, (336439/1000000)⟩, ⟨239, true, (191171/500000)⟩, ⟨237, true, (33143/100000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 31, [8, 40, 53, 24, 33], ⟨149, true, (2357/20000)⟩⟩, ⟨.polynomial 32, [23, 59, 45, 9, 46, 55, 35], ⟨137, true, (178147/1000000)⟩⟩, ⟨.polynomial 11, [52, 58, 10, 54, 62, 19, 38], ⟨136, true, (162119/1000000)⟩⟩, ⟨.polynomial 34, [65, 1, 11, 10, 63, 29, 35], ⟨37, true, (239601/1000000)⟩⟩, ⟨.polynomial 35, [11, 3, 48, 54, 10, 46, 27], ⟨279, true, (159859/1000000)⟩⟩, ⟨.polynomial 15, [62, 27, 23, 49, 9, 15, 34], ⟨79, true, (12727/100000)⟩⟩, ⟨.polynomial 36, [9, 62, 58], ⟨23, true, (281517/1000000)⟩⟩, ⟨.polynomial 41, [59, 56, 8], ⟨237, true, (41431/125000)⟩⟩]
def state29 : List Endpoint := [⟨237, true, (41431/125000)⟩, ⟨23, true, (281517/1000000)⟩, ⟨79, true, (12727/100000)⟩, ⟨279, true, (159859/1000000)⟩, ⟨37, true, (239601/1000000)⟩, ⟨136, true, (162119/1000000)⟩, ⟨137, true, (178147/1000000)⟩, ⟨149, true, (2357/20000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 18, [60, 10, 8], ⟨239, true, (382361/1000000)⟩⟩, ⟨.polynomial 21, [17, 44], ⟨15, true, (79087/500000)⟩⟩, ⟨.polynomial 22, [3], ⟨234, true, (281517/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [48, 63, 67, 14, 69, 0], ⟨346, true, (193589/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,7, false⟩, [49, 64, 68, 15, 8, 4], ⟨367, true, (2273/15625)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,9, false⟩, [50, 65, 69, 16, 68, 4], ⟨369, true, (2957/15625)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [51, 66, 70, 17, 22, 64, 61], ⟨146, true, (460841/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [52, 67, 71, 18, 69, 42, 41], ⟨467, true, (159037/1000000)⟩⟩]
def state30 : List Endpoint := [⟨467, true, (159037/1000000)⟩, ⟨146, true, (460841/1000000)⟩, ⟨369, true, (2957/15625)⟩, ⟨367, true, (2273/15625)⟩, ⟨346, true, (193589/1000000)⟩, ⟨234, true, (281517/1000000)⟩, ⟨15, true, (79087/500000)⟩, ⟨239, true, (382361/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [53, 68, 72, 19, 10, 11, 60], ⟨679, true, (59381/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,2, false⟩, [38, 4, 66, 69, 10, 28], ⟨26, true, (47759/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,9, true⟩, [39, 5, 67, 70, 9, 13], ⟨269, true, (3129/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [50, 60, 14, 46, 79, 27, 72], ⟨17, true, (28057/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [50, 61, 64, 46, 17, 5, 58], ⟨167, true, (191199/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [49, 31, 65, 46, 14, 82, 80], ⟨27, true, (235743/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [35, 1, 6, 64, 65, 62, 27], ⟨579, true, (124701/1000000)⟩⟩, ⟨.polynomial 37, [5, 79, 75], ⟨23, true, (140759/500000)⟩⟩]
def state31 : List Endpoint := [⟨23, true, (140759/500000)⟩, ⟨579, true, (124701/1000000)⟩, ⟨27, true, (235743/1000000)⟩, ⟨167, true, (191199/1000000)⟩, ⟨17, true, (28057/200000)⟩, ⟨269, true, (3129/31250)⟩, ⟨26, true, (47759/500000)⟩, ⟨679, true, (59381/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨23, true, (140759/500000)⟩, ⟨579, true, (124701/1000000)⟩, ⟨27, true, (235743/1000000)⟩, ⟨17, true, (28057/200000)⟩, ⟨269, true, (3129/31250)⟩, ⟨679, true, (59381/500000)⟩, ⟨369, true, (2957/15625)⟩, ⟨367, true, (2273/15625)⟩, ⟨346, true, (193589/1000000)⟩, ⟨15, true, (79087/500000)⟩, ⟨279, true, (159859/1000000)⟩, ⟨37, true, (239601/1000000)⟩, ⟨146, false, (178539/250000)⟩, ⟨237, false, (503619/1000000)⟩, ⟨179, true, (52737/500000)⟩, ⟨134, false, (33639/40000)⟩, ⟨145, true, (6361/40000)⟩, ⟨357, true, (29959/200000)⟩, ⟨347, true, (53403/250000)⟩, ⟨247, true, (114177/500000)⟩, ⟨135, false, (174107/200000)⟩, ⟨349, false, (35948868581/50000000000)⟩, ⟨249, false, (49287/62500)⟩, ⟨124, false, (85907/100000)⟩, ⟨15, false, (76590888049/200000000000)⟩, ⟨49, false, (70384841/125000000)⟩, ⟨45, false, (26351939/50000000)⟩, ⟨24, false, (13344107827/20000000000)⟩, ⟨23, false, (365070012363/1000000000000)⟩, ⟨169, true, (149223533981/1000000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (104885342259/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106402052367/200000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨124, true, (12864763287/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (90132400421/250000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (669417378389/1000000000000)⟩, ⟨34, true, (29900901/62500000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (54615159/125000000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 4, 5, 7, 10, 11, 12, 14, 19, 20, 37, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 86] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 24, [45, 3, 33], ⟨14, true, (65257/200000)⟩⟩, ⟨.polynomial 26, [44, 41, 8], ⟨237, true, (20717/62500)⟩⟩, ⟨.polynomial 27, [45, 6, 8], ⟨239, true, (47797/125000)⟩⟩, ⟨.polynomial 38, [33, 4, 8], ⟨569, true, (336463/1000000)⟩⟩, ⟨.polynomial 0, [4, 3, 54, 53, 31], ⟨13, true, (51089/250000)⟩⟩, ⟨.polynomial 29, [5, 45, 7, 48, 18], ⟨26, true, (95519/1000000)⟩⟩, ⟨.polynomial 39, [49, 16, 3, 46, 19], ⟨269, true, (10013/100000)⟩⟩, ⟨.polynomial 40, [54, 5, 18, 50, 35], ⟨367, true, (72739/500000)⟩⟩]
def state32 : List Endpoint := [⟨367, true, (72739/500000)⟩, ⟨269, true, (10013/100000)⟩, ⟨26, true, (95519/1000000)⟩, ⟨13, true, (51089/250000)⟩, ⟨569, true, (336463/1000000)⟩, ⟨239, true, (47797/125000)⟩, ⟨237, true, (20717/62500)⟩, ⟨14, true, (65257/200000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 5, [55, 5, 54, 51, 36], ⟨369, true, (189251/1000000)⟩⟩, ⟨.polynomial 31, [8, 40, 53, 25, 33], ⟨149, true, (3683/31250)⟩⟩, ⟨.polynomial 32, [24, 59, 45, 9, 46, 55, 35], ⟨137, true, (178151/1000000)⟩⟩, ⟨.polynomial 11, [52, 58, 10, 54, 61, 19, 38], ⟨136, true, (162123/1000000)⟩⟩, ⟨.polynomial 34, [63, 1, 11, 10, 62, 30, 35], ⟨37, true, (239629/1000000)⟩⟩, ⟨.polynomial 35, [11, 3, 48, 54, 10, 46, 28], ⟨279, true, (159871/1000000)⟩⟩, ⟨.polynomial 15, [62, 28, 23, 49, 9, 15, 34], ⟨79, true, (127277/1000000)⟩⟩, ⟨.polynomial 36, [9, 62, 58], ⟨23, true, (281519/1000000)⟩⟩]
def state33 : List Endpoint := [⟨23, true, (281519/1000000)⟩, ⟨79, true, (127277/1000000)⟩, ⟨279, true, (159871/1000000)⟩, ⟨37, true, (239629/1000000)⟩, ⟨136, true, (162123/1000000)⟩, ⟨137, true, (178151/1000000)⟩, ⟨149, true, (3683/31250)⟩, ⟨369, true, (189251/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 41, [59, 56, 8], ⟨237, true, (165739/500000)⟩⟩, ⟨.polynomial 18, [60, 10, 8], ⟨239, true, (382381/1000000)⟩⟩, ⟨.polynomial 21, [17, 44], ⟨15, true, (79093/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,7, false⟩, [47, 62, 66, 13, 6, 2], ⟨367, true, (145487/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,9, false⟩, [48, 63, 67, 14, 66, 2], ⟨369, true, (189253/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [49, 64, 68, 15, 20, 62, 59], ⟨146, true, (230427/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [50, 65, 69, 16, 67, 41, 40], ⟨467, true, (79519/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [51, 66, 70, 17, 8, 9, 58], ⟨679, true, (118767/1000000)⟩⟩]
def state34 : List Endpoint := [⟨679, true, (118767/1000000)⟩, ⟨467, true, (79519/500000)⟩, ⟨146, true, (230427/500000)⟩, ⟨369, true, (189253/1000000)⟩, ⟨367, true, (145487/1000000)⟩, ⟨15, true, (79093/500000)⟩, ⟨239, true, (382381/1000000)⟩, ⟨237, true, (165739/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 2,9, true⟩, [37, 4, 64, 67, 6, 10], ⟨269, true, (50067/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [47, 57, 11, 44, 75, 24, 69], ⟨17, true, (140293/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [47, 58, 61, 44, 14, 4, 55], ⟨167, true, (191201/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [39, 0, 4, 60, 61, 58, 23], ⟨579, true, (3897/31250)⟩⟩, ⟨.polynomial 24, [73, 2, 61], ⟨14, true, (326293/1000000)⟩⟩, ⟨.polynomial 26, [72, 69, 9], ⟨237, true, (331487/1000000)⟩⟩, ⟨.polynomial 27, [73, 5, 9], ⟨239, true, (382387/1000000)⟩⟩, ⟨.polynomial 38, [61, 3, 7], ⟨569, true, (336471/1000000)⟩⟩]
def state35 : List Endpoint := [⟨569, true, (336471/1000000)⟩, ⟨239, true, (382387/1000000)⟩, ⟨237, true, (331487/1000000)⟩, ⟨14, true, (326293/1000000)⟩, ⟨579, true, (3897/31250)⟩, ⟨167, true, (191201/1000000)⟩, ⟨17, true, (140293/1000000)⟩, ⟨269, true, (50067/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨569, true, (336471/1000000)⟩, ⟨239, true, (382387/1000000)⟩, ⟨237, true, (331487/1000000)⟩, ⟨14, true, (326293/1000000)⟩, ⟨579, true, (3897/31250)⟩, ⟨467, true, (79519/500000)⟩, ⟨15, true, (79093/500000)⟩, ⟨23, true, (281519/1000000)⟩, ⟨279, true, (159871/1000000)⟩, ⟨37, true, (239629/1000000)⟩, ⟨26, true, (95519/1000000)⟩, ⟨346, true, (193589/1000000)⟩, ⟨146, false, (178539/250000)⟩, ⟨237, false, (503619/1000000)⟩, ⟨179, true, (52737/500000)⟩, ⟨134, false, (33639/40000)⟩, ⟨145, true, (6361/40000)⟩, ⟨357, true, (29959/200000)⟩, ⟨347, true, (53403/250000)⟩, ⟨247, true, (114177/500000)⟩, ⟨135, false, (174107/200000)⟩, ⟨349, false, (35948868581/50000000000)⟩, ⟨249, false, (49287/62500)⟩, ⟨124, false, (85907/100000)⟩, ⟨15, false, (76590888049/200000000000)⟩, ⟨49, false, (70384841/125000000)⟩, ⟨45, false, (26351939/50000000)⟩, ⟨24, false, (13344107827/20000000000)⟩, ⟨23, false, (365070012363/1000000000000)⟩, ⟨169, true, (149223533981/1000000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (104885342259/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106402052367/200000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨124, true, (12864763287/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (90132400421/250000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (669417378389/1000000000000)⟩, ⟨34, true, (29900901/62500000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (54615159/125000000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 9, 13, 16, 18, 19, 26, 40, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 0, [7, 3, 50, 49, 27], ⟨13, true, (5109/25000)⟩⟩, ⟨.polynomial 39, [44, 9, 2, 41, 14], ⟨269, true, (20027/200000)⟩⟩, ⟨.polynomial 40, [49, 4, 11, 45, 30], ⟨367, true, (145489/1000000)⟩⟩, ⟨.polynomial 5, [50, 4, 49, 46, 31], ⟨369, true, (94627/500000)⟩⟩, ⟨.polynomial 31, [7, 35, 48, 20, 28], ⟨149, true, (58929/500000)⟩⟩, ⟨.polynomial 32, [19, 54, 40, 8, 41, 50, 30], ⟨137, true, (178153/1000000)⟩⟩, ⟨.polynomial 11, [47, 53, 9, 49, 56, 17, 33], ⟨136, true, (40531/250000)⟩⟩, ⟨.polynomial 34, [58, 1, 10, 9, 57, 25, 30], ⟨37, true, (119819/500000)⟩⟩]
def state36 : List Endpoint := [⟨37, true, (119819/500000)⟩, ⟨136, true, (40531/250000)⟩, ⟨137, true, (178153/1000000)⟩, ⟨149, true, (58929/500000)⟩, ⟨369, true, (94627/500000)⟩, ⟨367, true, (145489/1000000)⟩, ⟨269, true, (20027/200000)⟩, ⟨13, true, (5109/25000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 35, [10, 3, 43, 49, 9, 41, 23], ⟨279, true, (1279/8000)⟩⟩, ⟨.polynomial 15, [57, 23, 15, 44, 8, 13, 29], ⟨79, true, (1591/12500)⟩⟩, ⟨.polynomial 41, [53, 50, 7], ⟨237, true, (331489/1000000)⟩⟩, ⟨.polynomial 18, [54, 9, 7], ⟨239, true, (382389/1000000)⟩⟩, ⟨.polynomial 21, [15, 38], ⟨15, true, (15819/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,7, false⟩, [41, 56, 60, 23, 5, 2], ⟨367, true, (36373/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,9, false⟩, [42, 57, 61, 24, 60, 2], ⟨369, true, (37851/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [43, 58, 62, 25, 18, 56, 53], ⟨146, true, (230429/500000)⟩⟩]
def state37 : List Endpoint := [⟨146, true, (230429/500000)⟩, ⟨369, true, (37851/200000)⟩, ⟨367, true, (36373/250000)⟩, ⟨15, true, (15819/100000)⟩, ⟨239, true, (382389/1000000)⟩, ⟨237, true, (331489/1000000)⟩, ⟨79, true, (1591/12500)⟩, ⟨279, true, (1279/8000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [44, 59, 63, 26, 6, 7, 51], ⟨679, true, (7423/62500)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,9, true⟩, [30, 3, 57, 60, 5, 8], ⟨269, true, (12517/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [40, 50, 9, 37, 68, 21, 62], ⟨17, true, (17537/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [40, 51, 54, 37, 12, 3, 48], ⟨167, true, (95601/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [32, 0, 25, 53, 54, 51, 20], ⟨579, true, (24941/200000)⟩⟩, ⟨.polynomial 24, [66, 2, 54], ⟨14, true, (40787/125000)⟩⟩, ⟨.polynomial 26, [65, 62, 8], ⟨237, true, (82873/250000)⟩⟩, ⟨.polynomial 27, [66, 5, 8], ⟨239, true, (382391/1000000)⟩⟩]
def state38 : List Endpoint := [⟨239, true, (382391/1000000)⟩, ⟨237, true, (82873/250000)⟩, ⟨14, true, (40787/125000)⟩, ⟨579, true, (24941/200000)⟩, ⟨167, true, (95601/500000)⟩, ⟨17, true, (17537/125000)⟩, ⟨269, true, (12517/125000)⟩, ⟨679, true, (7423/62500)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨239, true, (382391/1000000)⟩, ⟨237, true, (82873/250000)⟩, ⟨14, true, (40787/125000)⟩, ⟨579, true, (24941/200000)⟩, ⟨679, true, (7423/62500)⟩, ⟨15, true, (15819/100000)⟩, ⟨23, true, (281519/1000000)⟩, ⟨26, true, (95519/1000000)⟩, ⟨179, true, (52737/500000)⟩, ⟨134, false, (33639/40000)⟩, ⟨145, true, (6361/40000)⟩, ⟨357, true, (29959/200000)⟩, ⟨135, false, (174107/200000)⟩, ⟨15, false, (76590888049/200000000000)⟩, ⟨24, false, (13344107827/20000000000)⟩, ⟨23, false, (365070012363/1000000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨124, true, (12864763287/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (669417378389/1000000000000)⟩, ⟨34, true, (29900901/62500000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 7, 11, 31, 34, 38, 39, 40, 41, 44, 48, 51, 52, 54, 55, 57, 59, 61, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 28, [11, 19, 3], ⟨359, true, (147/400)⟩⟩, ⟨.polynomial 38, [17, 4, 5], ⟨569, true, (336473/1000000)⟩⟩, ⟨.polynomial 0, [8, 4, 33, 32, 16], ⟨13, true, (204361/1000000)⟩⟩, ⟨.polynomial 31, [5, 20, 29, 13, 16], ⟨149, true, (117859/1000000)⟩⟩, ⟨.polynomial 35, [5, 0, 23, 27, 4, 22, 13], ⟨279, true, (159877/1000000)⟩⟩, ⟨.polynomial 15, [34, 13, 10, 24, 2, 8, 17], ⟨79, true, (127281/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [21, 31, 34, 13, 0, 1, 25], ⟨679, true, (118769/1000000)⟩⟩]
def state39 : List Endpoint := [⟨679, true, (118769/1000000)⟩, ⟨79, true, (127281/1000000)⟩, ⟨279, true, (159877/1000000)⟩, ⟨149, true, (117859/1000000)⟩, ⟨13, true, (204361/1000000)⟩, ⟨569, true, (336473/1000000)⟩, ⟨359, true, (147/400)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-281519/1000000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-40787/125000),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-147/400),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-336473/1000000),[])]
def factor10 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-159877/1000000),[])]
def factor11 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-118769/1000000),[])]
def factor14 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5]),(-1,[3])]
def factor20 : Polynomial := [(1,[2]),(-1,[4])]
def factor21 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[3]), (-1,[0]), ((-21/250),[])]
def factor29 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state39, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (281519/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((281519/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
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
  · have he := hb (⟨14, true, (40787/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((40787/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (147/400)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((147/400):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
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
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (336473/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((336473/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (159877/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((159877/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (118769/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((118769/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_bounds.overlap_rational.1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]

def terminalBox : Box := [((454361/1000000),(531079/1000000)), ((231741/1000000),(158271/500000)), ((772191/1000000),(434649/500000)), ((552499/1000000),(85567/100000)), ((681769/1000000),(434649/500000)), ((192559/250000),(85567/100000)), ((382593/1000000),(90589/200000)), ((149321/1000000),(190477/1000000)), ((53147/125000),(2587/4000)), ((577663/1000000),(763821/1000000)), ((226669/250000),1), ((144263/1000000),(27973/62500)), ((231741/1000000),(92907/200000)), ((468279/500000),1)]

def box0 : Box := [((106777/250000),(266387/500000)), ((3364/15625),(181129/500000)), ((143937/200000),(174107/200000)), ((503163/1000000),(85907/100000)), ((128091/200000),(174107/200000)), ((188351/250000),(85907/100000)), ((356257/1000000),(30089/62500)), ((14087/100000),(220481/1000000)), ((357747/1000000),(4129/6250)), ((67289/125000),(383593/500000)), ((430811/500000),1), ((35483/250000),(8493/15625)), ((3364/15625),(103183/200000)), ((898987/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(106777/250000)⟩, ⟨0,1,false,(181129/500000)⟩, ⟨0,2,true,(143937/200000)⟩, ⟨1,1,true,(3364/15625)⟩, ⟨2,0,false,(266387/500000)⟩, ⟨2,5,true,(188351/250000)⟩, ⟨3,12,true,(3364/15625)⟩, ⟨4,11,true,(35483/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((106777/250000),(266387/500000)), ((3364/15625),(181129/500000)), ((143937/200000),(435159/500000)), ((503163/1000000),(85907/100000)), ((128091/200000),(174107/200000)), ((188351/250000),(214517/250000)), ((356257/1000000),(30089/62500)), ((141979/1000000),(220481/1000000)), ((357747/1000000),(4129/6250)), ((67289/125000),(383593/500000)), ((437127/500000),1), ((35483/250000),(527301/1000000)), ((3364/15625),(2467/5000)), ((921221/1000000),1)]
def cutGroup1 : List Cut := [⟨5,2,false,(435159/500000)⟩, ⟨5,10,true,(437127/500000)⟩, ⟨5,11,false,(527301/1000000)⟩, ⟨6,12,false,(100607/200000)⟩, ⟨7,5,false,(214517/250000)⟩, ⟨7,12,false,(2467/5000)⟩, ⟨7,13,true,(921221/1000000)⟩, ⟨8,7,true,(141979/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((214757/500000),(266387/500000)), ((3364/15625),(178401/500000)), ((143937/200000),(435159/500000)), ((503163/1000000),(85907/100000)), ((128091/200000),(174107/200000)), ((188351/250000),(214517/250000)), ((73221/200000),(30089/62500)), ((141979/1000000),(220481/1000000)), ((197319/500000),(328283/500000)), ((67289/125000),(382863/500000)), ((437127/500000),1), ((35483/250000),(527301/1000000)), ((3364/15625),(95677/200000)), ((921221/1000000),1)]
def cutGroup2 : List Cut := [⟨9,12,false,(95677/200000)⟩, ⟨10,8,true,(375173/1000000)⟩, ⟨11,1,false,(178401/500000)⟩, ⟨11,6,true,(73221/200000)⟩, ⟨12,8,false,(328283/500000)⟩, ⟨13,8,true,(197319/500000)⟩, ⟨14,9,false,(382863/500000)⟩, ⟨15,0,true,(214757/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((214757/500000),(266387/500000)), ((3364/15625),(178401/500000)), ((73709/100000),(435159/500000)), ((503163/1000000),(214517/250000)), ((128091/200000),(435159/500000)), ((188351/250000),(214517/250000)), ((73221/200000),(463829/1000000)), ((145793/1000000),(100901/500000)), ((404323/1000000),(328283/500000)), ((275789/500000),(382863/500000)), ((437127/500000),1), ((35483/250000),(527301/1000000)), ((3364/15625),(95677/200000)), ((921221/1000000),1)]
def cutGroup3 : List Cut := [⟨15,2,true,(73709/100000)⟩, ⟨15,6,false,(463829/1000000)⟩, ⟨15,7,false,(100901/500000)⟩, ⟨16,9,true,(275789/500000)⟩, ⟨17,7,true,(145793/1000000)⟩, ⟨18,8,true,(404323/1000000)⟩, ⟨19,3,false,(214517/250000)⟩, ⟨20,4,false,(435159/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((214757/500000),(266387/500000)), ((217053/1000000),(178401/500000)), ((73709/100000),(54383/62500)), ((503163/1000000),(857979/1000000)), ((128091/200000),(54383/62500)), ((188351/250000),(857979/1000000)), ((73221/200000),(463829/1000000)), ((145793/1000000),(100901/500000)), ((404323/1000000),(328283/500000)), ((275789/500000),(382863/500000)), ((437127/500000),1), ((141979/1000000),(100867/200000)), ((217053/1000000),(95677/200000)), ((921221/1000000),1)]
def cutGroup4 : List Cut := [⟨21,11,true,(141979/1000000)⟩, ⟨22,2,false,(54383/62500)⟩, ⟨22,11,false,(100867/200000)⟩, ⟨23,4,false,(54383/62500)⟩, ⟨24,3,false,(857979/1000000)⟩, ⟨25,5,false,(857979/1000000)⟩, ⟨26,12,true,(217053/1000000)⟩, ⟨27,1,true,(217053/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((215533/500000),(531683/1000000)), ((108921/500000),(170863/500000)), ((149091/200000),(54383/62500)), ((256757/500000),(857979/1000000)), ((26083/40000),(54383/62500)), ((378681/500000),(857979/1000000)), ((73221/200000),(463829/1000000)), ((145793/1000000),(100901/500000)), ((404323/1000000),(328283/500000)), ((275789/500000),(382863/500000)), ((437127/500000),1), ((141979/1000000),(100867/200000)), ((217053/1000000),(95677/200000)), ((921221/1000000),1)]
def cutGroup5 : List Cut := [⟨28,3,true,(256757/500000)⟩, ⟨29,4,true,(26083/40000)⟩, ⟨0,0,true,(215533/500000)⟩, ⟨0,1,false,(170863/500000)⟩, ⟨0,2,true,(149091/200000)⟩, ⟨1,1,true,(108921/500000)⟩, ⟨2,0,false,(531683/1000000)⟩, ⟨2,5,true,(378681/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((215533/500000),(531683/1000000)), ((108921/500000),(170863/500000)), ((149091/200000),(217501/250000)), ((256757/500000),(857979/1000000)), ((26083/40000),(54383/62500)), ((378681/500000),(34297/40000)), ((73221/200000),(463829/1000000)), ((145793/1000000),(100901/500000)), ((404323/1000000),(328283/500000)), ((275789/500000),(382863/500000)), ((224037/250000),1), ((5703/40000),(246311/500000)), ((108921/500000),(476227/1000000)), ((231247/250000),1)]
def cutGroup6 : List Cut := [⟨3,12,true,(108921/500000)⟩, ⟨4,11,true,(5703/40000)⟩, ⟨5,2,false,(217501/250000)⟩, ⟨5,10,true,(224037/250000)⟩, ⟨5,11,false,(246311/500000)⟩, ⟨7,5,false,(34297/40000)⟩, ⟨7,13,true,(231247/250000)⟩, ⟨9,12,false,(476227/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((22197/50000),(531683/1000000)), ((108921/500000),(5122/15625)), ((151481/200000),(217501/250000)), ((256757/500000),(857979/1000000)), ((26083/40000),(54383/62500)), ((378681/500000),(34297/40000)), ((374801/1000000),(114131/250000)), ((145793/1000000),(24467/125000)), ((404323/1000000),(20307/31250)), ((275789/500000),(382393/500000)), ((224037/250000),1), ((5703/40000),(246311/500000)), ((108921/500000),(476227/1000000)), ((231247/250000),1)]
def cutGroup7 : List Cut := [⟨11,1,false,(5122/15625)⟩, ⟨11,6,true,(374801/1000000)⟩, ⟨12,8,false,(20307/31250)⟩, ⟨14,9,false,(382393/500000)⟩, ⟨15,0,true,(22197/50000)⟩, ⟨15,2,true,(151481/200000)⟩, ⟨15,6,false,(114131/250000)⟩, ⟨15,7,false,(24467/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((22197/50000),(531683/1000000)), ((108921/500000),(5122/15625)), ((151481/200000),(434949/500000)), ((131489/250000),(34297/40000)), ((26083/40000),(217501/250000)), ((378681/500000),(34297/40000)), ((374801/1000000),(114131/250000)), ((18439/125000),(24467/125000)), ((51479/125000),(20307/31250)), ((56507/100000),(382393/500000)), ((224037/250000),1), ((71301/500000),(246311/500000)), ((108921/500000),(476227/1000000)), ((231247/250000),1)]
def cutGroup8 : List Cut := [⟨16,9,true,(56507/100000)⟩, ⟨17,7,true,(18439/125000)⟩, ⟨18,8,true,(51479/125000)⟩, ⟨19,3,false,(34297/40000)⟩, ⟨20,4,false,(217501/250000)⟩, ⟨21,11,true,(71301/500000)⟩, ⟨22,2,false,(434949/500000)⟩, ⟨22,3,true,(131489/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((22197/50000),(531683/1000000)), ((14059/62500),(5122/15625)), ((151481/200000),(434949/500000)), ((26397/50000),(6859/8000)), ((10453/15625),(434949/500000)), ((378681/500000),(6859/8000)), ((374801/1000000),(114131/250000)), ((18439/125000),(24467/125000)), ((51479/125000),(20307/31250)), ((56507/100000),(382393/500000)), ((224037/250000),1), ((71301/500000),(474071/1000000)), ((14059/62500),(476227/1000000)), ((231247/250000),1)]
def cutGroup9 : List Cut := [⟨22,11,false,(474071/1000000)⟩, ⟨23,4,false,(434949/500000)⟩, ⟨24,3,false,(6859/8000)⟩, ⟨25,5,false,(6859/8000)⟩, ⟨26,12,true,(14059/62500)⟩, ⟨27,1,true,(14059/62500)⟩, ⟨28,3,true,(26397/50000)⟩, ⟨29,4,true,(10453/15625)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((22197/50000),(531079/1000000)), ((14059/62500),(5122/15625)), ((151481/200000),(434799/500000)), ((26397/50000),(6859/8000)), ((10453/15625),(434949/500000)), ((192559/250000),(213951/250000)), ((374801/1000000),(114131/250000)), ((18439/125000),(24467/125000)), ((51479/125000),(20307/31250)), ((56507/100000),(382393/500000)), ((226669/250000),1), ((36049/250000),(474021/1000000)), ((14059/62500),(93027/200000)), ((231247/250000),1)]
def cutGroup10 : List Cut := [⟨2,0,false,(531079/1000000)⟩, ⟨2,5,true,(192559/250000)⟩, ⟨4,11,true,(36049/250000)⟩, ⟨5,2,false,(434799/500000)⟩, ⟨5,10,true,(226669/250000)⟩, ⟨5,11,false,(474021/1000000)⟩, ⟨7,5,false,(213951/250000)⟩, ⟨7,12,false,(93027/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((454361/1000000),(531079/1000000)), ((14059/62500),(158271/500000)), ((772191/1000000),(434799/500000)), ((26397/50000),(6859/8000)), ((10453/15625),(434949/500000)), ((192559/250000),(213951/250000)), ((382593/1000000),(90589/200000)), ((18439/125000),(24467/125000)), ((51479/125000),(2587/4000)), ((56507/100000),(763821/1000000)), ((226669/250000),1), ((36049/250000),(474021/1000000)), ((14059/62500),(93027/200000)), ((468279/500000),1)]
def cutGroup11 : List Cut := [⟨7,13,true,(468279/500000)⟩, ⟨11,1,false,(158271/500000)⟩, ⟨11,6,true,(382593/1000000)⟩, ⟨12,8,false,(2587/4000)⟩, ⟨14,9,false,(763821/1000000)⟩, ⟨15,0,true,(454361/1000000)⟩, ⟨15,2,true,(772191/1000000)⟩, ⟨15,6,false,(90589/200000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((454361/1000000),(531079/1000000)), ((14059/62500),(158271/500000)), ((772191/1000000),(434649/500000)), ((26397/50000),(213951/250000)), ((10453/15625),(434799/500000)), ((192559/250000),(213951/250000)), ((382593/1000000),(90589/200000)), ((149321/1000000),(190477/1000000)), ((53147/125000),(2587/4000)), ((577663/1000000),(763821/1000000)), ((226669/250000),1), ((144263/1000000),(474021/1000000)), ((14059/62500),(93027/200000)), ((468279/500000),1)]
def cutGroup12 : List Cut := [⟨15,7,false,(190477/1000000)⟩, ⟨16,9,true,(577663/1000000)⟩, ⟨17,7,true,(149321/1000000)⟩, ⟨18,8,true,(53147/125000)⟩, ⟨19,3,false,(213951/250000)⟩, ⟨20,4,false,(434799/500000)⟩, ⟨21,11,true,(144263/1000000)⟩, ⟨22,2,false,(434649/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((454361/1000000),(531079/1000000)), ((231741/1000000),(158271/500000)), ((772191/1000000),(434649/500000)), ((552499/1000000),(85567/100000)), ((10453/15625),(434649/500000)), ((192559/250000),(85567/100000)), ((382593/1000000),(90589/200000)), ((149321/1000000),(190477/1000000)), ((53147/125000),(2587/4000)), ((577663/1000000),(763821/1000000)), ((226669/250000),1), ((144263/1000000),(27973/62500)), ((231741/1000000),(92907/200000)), ((468279/500000),1)]
def cutGroup13 : List Cut := [⟨22,3,true,(552499/1000000)⟩, ⟨22,11,false,(27973/62500)⟩, ⟨23,4,false,(434649/500000)⟩, ⟨24,3,false,(85567/100000)⟩, ⟨25,5,false,(85567/100000)⟩, ⟨25,12,false,(92907/200000)⟩, ⟨26,12,true,(231741/1000000)⟩, ⟨27,1,true,(231741/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def cutGroup14 : List Cut := [⟨29,4,true,(681769/1000000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state39, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck11
  have hbox := refineBox_sound hbox hf cutCheck12
  have hbox := refineBox_sound hbox hf cutCheck13
  have hbox := refineBox_sound hbox hf cutCheck14
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEQ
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
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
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
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  exact coordinate_bounds p hbox hs hstate39

end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (3,9,7) false, Bracket.fact (5,2,7) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,6,8) true, Bracket.fact (0,4,6) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) false, Bracket.fact (0,4,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) false :: Bracket.fact (0,4,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-16360861903/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    apply Bracket.fact_intro (0,4,6) false
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 6 true
            [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((-150715455917/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,6) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,8) true) := by
    apply Bracket.fact_intro (0,6,8) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 8 false
            [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10])] ((-49399975487/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,8) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-234064875129/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-1943586693/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-15315897643/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((74560424541/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,4,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-88684047687/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,4,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((9809076153/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,5,6) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-26652841897/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,1,7) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-1778137263/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,6,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-96554021349/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,7,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-98024550309/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-96227222907/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,1,6) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-80087550917/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,6,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((3335148331/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,7,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-26026507119/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-72463926561/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (5,7,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-242122230599/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (1,6,8) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-65659471311/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb20 := (Bracket.fact (6,8,9) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb20
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht20⟩
    have hl := p.domain.triangle_checked (t := (2,3,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 true
          [(1,[2]), (-1,[1])] ((637557/1000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb21 := (Bracket.fact (5,2,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (3,9,7) false) := by
    apply Bracket.fact_intro (3,9,7) false
    change sarea (W 3) (W 9) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 3 9 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (3,9,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (3,9,7) true) :: tb21
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,9,7) true hp,ht21⟩
    have hl := p.domain.triangle_checked (t := (2,3,9)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 9 true
          [(1,[2, 13]), (-1,[1, 13])] ((637557/1000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb22 := (Bracket.fact (3,9,7) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨245, false, (129904745007/250000000000)⟩, ⟨23, false, (338593134003/1000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨46, true, (150715455917/500000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (109054043027/250000000000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (2,4,5) true (129904745007/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((129904745007/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (338593134003/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((338593134003/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,6) false (150715455917/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 6 true
              [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((-150715455917/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (109054043027/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-109054043027/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,3) 6
def clause : Clause := [[(1,[23]), (-1,[26]), (-1,[236]), (-1,[36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,5,6⟩
def clause : Clause := [[(-1,[24, 256]), (-1,[25, 246]), (1,[26, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

def clauses : List Clause := [C0.clause, C1.clause, C2.clause]
theorem clauses_hold (_p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [1, 6, 4], ⟨26, false, (76297/500000)⟩⟩, ⟨.polynomial 1, [8, 6, 4], ⟨24, true, (48743/100000)⟩⟩, ⟨.polynomial 2, [0, 4, 10, 5, 2], ⟨26, true, (165311/1000000)⟩⟩]
def state0 : List Endpoint := [⟨26, true, (165311/1000000)⟩, ⟨24, true, (48743/100000)⟩, ⟨26, false, (76297/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEQ
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  exact false_of_endpoints (index := areaIndex (0,2,6))
    (l := 0) (u := 2) (low := (165311/1000000)) (high := (76297/500000))
    hstate0 (by decide +kernel) (by decide +kernel) (by norm_num)

end Stage2

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7))) : False := by
  have hbox := Stage0.phaseOne_box p hc hEHQ hAFP hAFQ hACP hAEQ
  have hbox := Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEQ
  exact Stage2.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmmp
