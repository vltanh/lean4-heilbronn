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

/-! The scalar contradiction of the BC/FS route rmmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmmmp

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

def facts : List SFact := [Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (6,8,0) true, Bracket.fact (4,6,1) false, Bracket.fact (4,6,9) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,4) true, Bracket.fact (7,2,1) false, Bracket.fact (6,9,3) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,9) false, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) false, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) false :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,2,4) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (6,0,9) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨2, .central false, .hull 4, .hull 6, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩, ⟨0, .hull 4, .central false, .hull 2, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (6,8,0) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (4,6,9) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 6, .central false, .hull 4, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨0, .hull 3, .central false, .hull 2, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
  let tb19 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: tb16
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht16 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨459, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨237, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨23, true, (279/1000)⟩]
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
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (0,2,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((31657/55000))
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
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,2,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,3) 6
def clause : Clause := [[(1,[23]), (-1,[26]), (-1,[236]), (-1,[36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 0 3 2 4 6 7
def clause : Clause := [[(-1,[246, 37]), (1,[467, 23]), (-1,[267, 34]), (-1,[247, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 3 2 6 8 9
def clause : Clause := [[(-1,[268, 39]), (1,[689, 23]), (-1,[289, 36]), (-1,[269, 38])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (-1,[124, 36]), (1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 8 0 3 4 5
def clause : Clause := [[(1,[34, 258]), (-1,[345, 28]), (-1,[45, 238]), (-1,[35, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 8 0 3 5 6
def clause : Clause := [[(-1,[35, 268]), (1,[356, 28]), (-1,[56, 238]), (-1,[36, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 6 9 3 4 5 1
def clause : Clause := [[(-1,[345, 169]), (-1,[145, 369]), (1,[135, 469]), (-1,[134, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.supportPent (3,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.supportPent (4,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.supportPent (8,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.supportPent (4,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.supportPent (7,4,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def terms : SignedPoly := [(1,[(2,3,4)]),(-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C20

namespace C21
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C21

namespace C22
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 4 0 3 5 6
def clause : Clause := [[(-1,[35, 246]), (1,[356, 24]), (-1,[56, 234]), (-1,[36, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (1,[136, 24]), (-1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 4 0 3 6 7
def clause : Clause := [[(-1,[36, 247]), (1,[367, 24]), (-1,[67, 234]), (-1,[37, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(-1,[234]), (-1,[246]), (1,[236]), (1,[346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.quad (2,4,5,9) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.quad (4,5,9,1) [7] false
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨2,3,4,6,7⟩
def clause : Clause := [[(-1,[234, 267]), (1,[236, 247]), (-1,[237, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 5 7 3 4 1 6
def clause : Clause := [[(-1,[134, 567]), (1,[146, 357]), (-1,[136, 457]), (-1,[346, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,2,3,6)
def clause : Clause := [[(1,[23]), (-1,[36]), (-1,[26]), (-1,[236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def terms : SignedPoly := earSupportTerms (2,0,1,5,4) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def rel : Relation := Relation.six 0 6 2 3 4 5
def clause : Clause := [[(-1,[234, 56]), (-1,[345, 26]), (-1,[245, 36]), (1,[235, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,4,8,3,2) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C20.terms (by simpa [C20.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.1) (by decide +kernel),
    signed_clause hs C21.terms (by
      have h := p.upper_area.1
      norm_num [C21.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C22.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C22.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C23.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C23.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (2,4,5,9) [6, 7] true (by decide +kernel),
    quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 2 0 1 5 4 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,0,1) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,1) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [19, 69, 64], ⟨236, false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [73, 60, 71, 66, 18], ⟨13, true, (11851/125000)⟩⟩, ⟨.polynomial 2, [74, 58, 69, 67, 19], ⟨39, true, (11851/125000)⟩⟩, ⟨.polynomial 3, [54, 38, 51, 39, 5], ⟨234, true, (11851/125000)⟩⟩, ⟨.polynomial 4, [40, 30, 37, 31, 5], ⟨137, true, (137151/1000000)⟩⟩, ⟨.polynomial 5, [51, 68, 47, 71, 50, 69, 24], ⟨467, true, (133729/1000000)⟩⟩, ⟨.polynomial 6, [47, 3, 44, 70, 46, 68, 25], ⟨689, true, (100167/1000000)⟩⟩, ⟨.polynomial 7, [54, 64, 34, 78, 52, 66, 20], ⟨127, true, (7279/62500)⟩⟩]
def state0 : List Endpoint := [⟨127, true, (7279/62500)⟩, ⟨689, true, (100167/1000000)⟩, ⟨467, true, (133729/1000000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨234, true, (11851/125000)⟩, ⟨39, true, (11851/125000)⟩, ⟨13, true, (11851/125000)⟩, ⟨236, false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [4, 63, 44, 77, 55, 72, 19], ⟨46, true, (13297/100000)⟩⟩, ⟨.polynomial 9, [46, 77, 70, 57, 74, 53, 24], ⟨258, true, (23799/200000)⟩⟩, ⟨.polynomial 10, [75, 51, 68, 58, 74, 0, 26], ⟨356, true, (132881/1000000)⟩⟩, ⟨.polynomial 11, [48, 32, 40, 42, 47, 34, 14], ⟨469, true, (35561/200000)⟩⟩, ⟨.polynomial 12, [58, 54, 6], ⟨247, true, (319729/1000000)⟩⟩, ⟨.polynomial 13, [59, 53, 1], ⟨249, true, (72761/200000)⟩⟩, ⟨.polynomial 14, [55, 54, 7], ⟨289, true, (286167/1000000)⟩⟩, ⟨.polynomial 15, [64, 34], ⟨37, true, (80399/500000)⟩⟩]
def state1 : List Endpoint := [⟨37, true, (80399/500000)⟩, ⟨289, true, (286167/1000000)⟩, ⟨249, true, (72761/200000)⟩, ⟨247, true, (319729/1000000)⟩, ⟨469, true, (35561/200000)⟩, ⟨356, true, (132881/1000000)⟩, ⟨258, true, (23799/200000)⟩, ⟨46, true, (13297/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [3, 34], ⟨47, true, (26019/250000)⟩⟩, ⟨.polynomial 17, [2, 33], ⟨89, true, (125157/1000000)⟩⟩, ⟨.polynomial 18, [79, 18], ⟨49, true, (18123/125000)⟩⟩, ⟨.polynomial 19, [6, 29], ⟨347, true, (22691/200000)⟩⟩, ⟨.polynomial 20, [92], ⟨234, true, (279/1000)⟩⟩, ⟨.polynomial 21, [50], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 22, [], ⟨459, false, (249/1000)⟩⟩, ⟨.polynomial 23, [], ⟨159, false, (249/1000)⟩⟩]
def state2 : List Endpoint := [⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨347, true, (22691/200000)⟩, ⟨49, true, (18123/125000)⟩, ⟨89, true, (125157/1000000)⟩, ⟨47, true, (26019/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [43, 74, 88, 93, 90, 3], ⟨346, true, (113773/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [44, 75, 89, 94, 85, 72, 61], ⟨146, true, (23523/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [45, 76, 90, 95, 9, 13, 6], ⟨467, true, (152363/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [46, 77, 91, 96, 8, 13, 61], ⟨469, true, (197921/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [47, 78, 92, 97, 82, 20, 23], ⟨167, true, (26877/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [48, 79, 93, 98, 11, 14, 59], ⟨689, true, (141349/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [48, 76, 21, 99, 47, 43], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,4, true⟩, [45, 63, 88, 15, 49, 10, 40], ⟨247, false, (117437/200000)⟩⟩]
def state3 : List Endpoint := [⟨247, false, (117437/200000)⟩, ⟨56, false, (597/1000)⟩, ⟨689, true, (141349/1000000)⟩, ⟨167, true, (26877/250000)⟩, ⟨469, true, (197921/1000000)⟩, ⟨467, true, (152363/1000000)⟩, ⟨146, true, (23523/100000)⟩, ⟨346, true, (113773/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨247, false, (117437/200000)⟩, ⟨56, false, (597/1000)⟩, ⟨689, true, (141349/1000000)⟩, ⟨167, true, (26877/250000)⟩, ⟨469, true, (197921/1000000)⟩, ⟨467, true, (152363/1000000)⟩, ⟨146, true, (23523/100000)⟩, ⟨346, true, (113773/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨47, true, (26019/250000)⟩, ⟨356, true, (132881/1000000)⟩, ⟨46, true, (13297/100000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨13, true, (11851/125000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 21, 23, 27, 30, 31, 33, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 66, 67, 68, 69, 71, 72, 73, 74, 75, 78, 79, 80, 82, 84, 85, 86, 89, 90, 91, 96, 97, 98, 101, 102, 103] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 3,6, true⟩, [27, 40, 59, 12, 62, 7, 13], ⟨367, true, (20363/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,3, true⟩, [2, 37, 57, 60, 33, 27, 18], ⟨237, false, (312223/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [0, 1, 52, 57, 68, 18, 60], ⟨16, true, (93269/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [26, 9, 54, 55, 14, 48], ⟨346, true, (119909/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [4, 9, 54, 56, 27, 43], ⟨146, false, (292061/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [27, 9, 53, 57, 26, 23, 42], ⟨156, false, (712421/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, true⟩, [28, 10, 54, 58, 26, 15], ⟨569, false, (309809/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [25, 45, 46, 47, 71, 70, 23], ⟨37, true, (173337/1000000)⟩⟩]
def state4 : List Endpoint := [⟨37, true, (173337/1000000)⟩, ⟨569, false, (309809/500000)⟩, ⟨156, false, (712421/1000000)⟩, ⟨146, false, (292061/500000)⟩, ⟨346, true, (119909/1000000)⟩, ⟨16, true, (93269/1000000)⟩, ⟨237, false, (312223/500000)⟩, ⟨367, true, (20363/200000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [26, 46, 47, 48, 22, 68, 5], ⟨67, true, (129693/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [27, 47, 48, 49, 18, 17], ⟨579, false, (3262/15625)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [4, 13, 46, 48, 56, 55, 6], ⟨347, true, (80101/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [4, 44, 45, 47, 72, 8, 68], ⟨17, true, (1163/12500)⟩⟩, ⟨.polynomial 24, [24, 71, 52], ⟨45, true, (72519/250000)⟩⟩, ⟨.polynomial 25, [72, 4, 49], ⟨56, true, (315693/1000000)⟩⟩, ⟨.polynomial 26, [66, 64, 19], ⟨247, true, (338363/1000000)⟩⟩, ⟨.polynomial 27, [64, 63, 17], ⟨289, true, (327349/1000000)⟩⟩]
def state5 : List Endpoint := [⟨289, true, (327349/1000000)⟩, ⟨247, true, (338363/1000000)⟩, ⟨56, true, (315693/1000000)⟩, ⟨45, true, (72519/250000)⟩, ⟨17, true, (1163/12500)⟩, ⟨347, true, (80101/500000)⟩, ⟨579, false, (3262/15625)⟩, ⟨67, true, (129693/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 28, [27, 57, 69, 62, 26], ⟨245, true, (22583/125000)⟩⟩, ⟨.polynomial 5, [69, 9, 67, 81, 2, 79, 49], ⟨467, true, (81853/500000)⟩⟩, ⟨.polynomial 7, [71, 77, 57, 85, 3, 79, 45], ⟨127, true, (24893/200000)⟩⟩, ⟨.polynomial 8, [30, 16, 64, 84, 72, 81, 44], ⟨46, true, (79519/500000)⟩⟩, ⟨.polynomial 29, [83, 72, 6, 31, 82, 3, 51], ⟨356, true, (52301/250000)⟩⟩, ⟨.polynomial 30, [37, 73, 18, 32, 83, 74, 52], ⟨136, true, (21539/200000)⟩⟩, ⟨.polynomial 31, [84, 7, 13, 33, 14, 74, 53], ⟨367, true, (121409/1000000)⟩⟩, ⟨.polynomial 32, [34, 40, 75], ⟨346, true, (124593/1000000)⟩⟩]
def state6 : List Endpoint := [⟨346, true, (124593/1000000)⟩, ⟨367, true, (121409/1000000)⟩, ⟨136, true, (21539/200000)⟩, ⟨356, true, (52301/250000)⟩, ⟨46, true, (79519/500000)⟩, ⟨127, true, (24893/200000)⟩, ⟨467, true, (81853/500000)⟩, ⟨245, true, (22583/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 33, [79, 74, 1], ⟨237, true, (307409/1000000)⟩⟩, ⟨.polynomial 12, [77, 75, 7], ⟨247, true, (174853/500000)⟩⟩, ⟨.polynomial 34, [35], ⟨249, true, (99/200)⟩⟩, ⟨.polynomial 35, [36], ⟨149, true, (1/5)⟩⟩, ⟨.polynomial 15, [3, 60], ⟨37, true, (177171/1000000)⟩⟩, ⟨.polynomial 16, [3, 60], ⟨47, true, (113833/1000000)⟩⟩, ⟨.polynomial 17, [14, 59], ⟨89, true, (143169/1000000)⟩⟩, ⟨.polynomial 18, [18, 40], ⟨49, true, (21947/100000)⟩⟩]
def state7 : List Endpoint := [⟨49, true, (21947/100000)⟩, ⟨89, true, (143169/1000000)⟩, ⟨47, true, (113833/1000000)⟩, ⟨37, true, (177171/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨249, true, (99/200)⟩, ⟨247, true, (174853/500000)⟩, ⟨237, true, (307409/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [64, 87, 94, 97, 2, 6, 21], ⟨467, true, (43599/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [65, 88, 95, 98, 1, 6, 76], ⟨469, true, (251989/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [66, 89, 96, 99, 22, 15, 49], ⟨167, true, (1707/15625)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [67, 90, 97, 100, 4, 19, 77], ⟨689, true, (154051/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [34, 13, 86, 91, 102, 52, 24], ⟨16, true, (3731/40000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [37, 4, 87, 89, 10, 84], ⟨269, true, (93129/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, true⟩, [38, 5, 88, 90, 58, 47, 28], ⟨569, false, (58697/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [61, 5, 1, 91, 60, 57, 76], ⟨156, false, (356191/500000)⟩⟩]
def state8 : List Endpoint := [⟨156, false, (356191/500000)⟩, ⟨569, false, (58697/100000)⟩, ⟨269, true, (93129/1000000)⟩, ⟨16, true, (3731/40000)⟩, ⟨689, true, (154051/1000000)⟩, ⟨167, true, (1707/15625)⟩, ⟨469, true, (251989/1000000)⟩, ⟨467, true, (43599/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨156, false, (356191/500000)⟩, ⟨569, false, (58697/100000)⟩, ⟨269, true, (93129/1000000)⟩, ⟨16, true, (3731/40000)⟩, ⟨689, true, (154051/1000000)⟩, ⟨167, true, (1707/15625)⟩, ⟨467, true, (43599/250000)⟩, ⟨37, true, (177171/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨249, true, (99/200)⟩, ⟨346, true, (124593/1000000)⟩, ⟨136, true, (21539/200000)⟩, ⟨356, true, (52301/250000)⟩, ⟨46, true, (79519/500000)⟩, ⟨56, true, (315693/1000000)⟩, ⟨579, false, (3262/15625)⟩, ⟨146, false, (292061/500000)⟩, ⟨247, false, (117437/200000)⟩, ⟨459, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨13, true, (11851/125000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 11, 12, 13, 16, 18, 19, 20, 26, 30, 35, 40, 49, 50, 51, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 97, 99, 101, 102, 103, 105, 106, 107] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [24, 44, 45, 46, 13, 14, 3], ⟨67, true, (69919/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [25, 45, 46, 47, 11, 13, 12], ⟨367, true, (63413/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 7, 44, 46, 54, 53, 12], ⟨347, true, (162931/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [4, 42, 43, 45, 66, 6, 64], ⟨17, true, (93043/1000000)⟩⟩, ⟨.polynomial 25, [66, 3, 46], ⟨56, true, (162919/500000)⟩⟩, ⟨.polynomial 36, [65, 60, 3], ⟨237, true, (156413/500000)⟩⟩, ⟨.polynomial 26, [63, 61, 12], ⟨247, true, (90099/250000)⟩⟩, ⟨.polynomial 27, [61, 9, 11], ⟨289, true, (17009/50000)⟩⟩]
def state9 : List Endpoint := [⟨289, true, (17009/50000)⟩, ⟨247, true, (90099/250000)⟩, ⟨237, true, (156413/500000)⟩, ⟨56, true, (162919/500000)⟩, ⟨17, true, (93043/1000000)⟩, ⟨347, true, (162931/1000000)⟩, ⟨367, true, (63413/500000)⟩, ⟨67, true, (69919/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 37, [28, 63, 2, 65, 25], ⟨236, true, (18747/200000)⟩⟩, ⟨.polynomial 38, [76, 17, 70, 67, 34], ⟨14, true, (10089/100000)⟩⟩, ⟨.polynomial 8, [30, 13, 61, 76, 68, 74, 41], ⟨46, true, (159041/1000000)⟩⟩, ⟨.polynomial 30, [33, 68, 14, 31, 75, 69, 48], ⟨136, true, (53849/500000)⟩⟩, ⟨.polynomial 31, [76, 5, 11, 32, 19, 69, 49], ⟨367, true, (128997/1000000)⟩⟩, ⟨.polynomial 39, [64, 55, 1, 59, 23, 57, 29], ⟨357, true, (26139/250000)⟩⟩, ⟨.polynomial 40, [80, 78, 5], ⟨23, true, (55947/200000)⟩⟩, ⟨.polynomial 33, [6, 70, 2], ⟨237, true, (78933/250000)⟩⟩]
def state10 : List Endpoint := [⟨237, true, (78933/250000)⟩, ⟨23, true, (55947/200000)⟩, ⟨357, true, (26139/250000)⟩, ⟨367, true, (128997/1000000)⟩, ⟨136, true, (53849/500000)⟩, ⟨46, true, (159041/1000000)⟩, ⟨14, true, (10089/100000)⟩, ⟨236, true, (18747/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 15, [0, 54], ⟨37, true, (11373/62500)⟩⟩, ⟨.polynomial 16, [10, 54], ⟨47, true, (117313/1000000)⟩⟩, ⟨.polynomial 17, [10, 53], ⟨89, true, (7439/50000)⟩⟩, ⟨.polynomial 20, [4], ⟨234, true, (55947/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [58, 11, 84, 86, 10, 78, 71], ⟨146, true, (119867/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [59, 12, 85, 87, 3, 14, 18], ⟨467, true, (89631/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [60, 13, 86, 88, 3, 14, 70], ⟨689, true, (158103/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,4, true⟩, [57, 9, 85, 6, 60, 3, 53], ⟨247, false, (587107/1000000)⟩⟩]
def state11 : List Endpoint := [⟨247, false, (587107/1000000)⟩, ⟨689, true, (158103/1000000)⟩, ⟨467, true, (89631/500000)⟩, ⟨146, true, (119867/500000)⟩, ⟨234, true, (55947/200000)⟩, ⟨89, true, (7439/50000)⟩, ⟨47, true, (117313/1000000)⟩, ⟨37, true, (11373/62500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [0, 2, 79, 81, 91, 14, 20], ⟨16, true, (5891/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,3, false⟩, [1, 3, 80, 82, 5, 9], ⟨236, true, (23581/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [2, 4, 81, 83, 35, 79], ⟨269, true, (93141/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [3, 5, 82, 84, 56, 72], ⟨146, false, (584083/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, true⟩, [4, 6, 83, 85, 54, 46, 43], ⟨569, false, (146737/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [53, 73, 74, 75, 18, 24, 4], ⟨67, true, (142141/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [1, 69, 70, 72, 93, 5, 91], ⟨17, true, (93199/1000000)⟩⟩, ⟨.polynomial 0, [97, 95, 5], ⟨23, true, (70081/250000)⟩⟩]
def state12 : List Endpoint := [⟨23, true, (70081/250000)⟩, ⟨17, true, (93199/1000000)⟩, ⟨67, true, (142141/1000000)⟩, ⟨569, false, (146737/250000)⟩, ⟨146, false, (584083/1000000)⟩, ⟨269, true, (93141/1000000)⟩, ⟨236, true, (23581/250000)⟩, ⟨16, true, (5891/62500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨23, true, (70081/250000)⟩, ⟨17, true, (93199/1000000)⟩, ⟨67, true, (142141/1000000)⟩, ⟨146, false, (584083/1000000)⟩, ⟨269, true, (93141/1000000)⟩, ⟨236, true, (23581/250000)⟩, ⟨16, true, (5891/62500)⟩, ⟨247, false, (587107/1000000)⟩, ⟨689, true, (158103/1000000)⟩, ⟨467, true, (89631/500000)⟩, ⟨146, true, (119867/500000)⟩, ⟨234, true, (55947/200000)⟩, ⟨47, true, (117313/1000000)⟩, ⟨37, true, (11373/62500)⟩, ⟨367, true, (128997/1000000)⟩, ⟨347, true, (162931/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨249, true, (99/200)⟩, ⟨346, true, (124593/1000000)⟩, ⟨579, false, (3262/15625)⟩, ⟨459, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 19, 29, 40, 41, 42, 47, 50, 51, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 93, 94, 95, 96, 97, 98, 99, 100] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 24, [12, 60, 46], ⟨45, true, (303313/1000000)⟩⟩, ⟨.polynomial 25, [61, 3, 43], ⟨56, true, (328141/1000000)⟩⟩, ⟨.polynomial 36, [7, 57, 16], ⟨237, true, (316321/1000000)⟩⟩, ⟨.polynomial 41, [60, 59, 13], ⟨124, true, (212867/500000)⟩⟩, ⟨.polynomial 26, [61, 59, 13], ⟨247, true, (182631/500000)⟩⟩, ⟨.polynomial 27, [59, 9, 13], ⟨289, true, (86061/250000)⟩⟩, ⟨.polynomial 1, [6, 67, 71, 69, 42], ⟨13, true, (47493/500000)⟩⟩, ⟨.polynomial 37, [18, 62, 4, 64, 14], ⟨236, true, (94417/1000000)⟩⟩]
def state13 : List Endpoint := [⟨236, true, (94417/1000000)⟩, ⟨13, true, (47493/500000)⟩, ⟨289, true, (86061/250000)⟩, ⟨247, true, (182631/500000)⟩, ⟨124, true, (212867/500000)⟩, ⟨237, true, (316321/1000000)⟩, ⟨56, true, (328141/1000000)⟩, ⟨45, true, (303313/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 38, [73, 24, 67, 4, 33], ⟨14, true, (101103/1000000)⟩⟩, ⟨.polynomial 7, [5, 69, 54, 75, 4, 70, 42], ⟨127, true, (32067/250000)⟩⟩, ⟨.polynomial 8, [21, 16, 61, 74, 6, 72, 41], ⟨46, true, (79873/500000)⟩⟩, ⟨.polynomial 30, [4, 68, 17, 22, 73, 7, 48], ⟨136, true, (27099/250000)⟩⟩, ⟨.polynomial 31, [74, 7, 14, 23, 25, 69, 49], ⟨367, true, (65691/500000)⟩⟩, ⟨.polynomial 39, [64, 55, 1, 59, 31, 57, 16], ⟨357, true, (52337/500000)⟩⟩, ⟨.polynomial 40, [78, 76, 6], ⟨23, true, (280417/1000000)⟩⟩, ⟨.polynomial 42, [79, 4, 72], ⟨24, true, (172873/500000)⟩⟩]
def state14 : List Endpoint := [⟨24, true, (172873/500000)⟩, ⟨23, true, (280417/1000000)⟩, ⟨357, true, (52337/500000)⟩, ⟨367, true, (65691/500000)⟩, ⟨136, true, (27099/250000)⟩, ⟨46, true, (79873/500000)⟩, ⟨127, true, (32067/250000)⟩, ⟨14, true, (101103/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 32, [27, 39, 73], ⟨346, true, (7833/62500)⟩⟩, ⟨.polynomial 33, [9, 72, 4], ⟨237, true, (318799/1000000)⟩⟩, ⟨.polynomial 15, [0, 56], ⟨37, true, (36747/200000)⟩⟩, ⟨.polynomial 16, [14, 56], ⟨47, true, (118897/1000000)⟩⟩, ⟨.polynomial 17, [14, 55], ⟨89, true, (75279/500000)⟩⟩, ⟨.polynomial 18, [20, 41], ⟨49, true, (114743/500000)⟩⟩, ⟨.polynomial 20, [7], ⟨234, true, (280417/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [61, 15, 85, 87, 14, 19, 74], ⟨146, true, (120069/500000)⟩⟩]
def state15 : List Endpoint := [⟨146, true, (120069/500000)⟩, ⟨234, true, (280417/1000000)⟩, ⟨49, true, (114743/500000)⟩, ⟨89, true, (75279/500000)⟩, ⟨47, true, (118897/1000000)⟩, ⟨37, true, (36747/200000)⟩, ⟨237, true, (318799/1000000)⟩, ⟨346, true, (7833/62500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [62, 16, 86, 88, 4, 19, 39], ⟨467, true, (18121/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [63, 17, 87, 89, 3, 42, 74], ⟨469, true, (254323/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [64, 18, 88, 90, 27, 16, 48], ⟨167, true, (22031/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [65, 19, 89, 91, 6, 21, 75], ⟨689, true, (3189/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,4, true⟩, [62, 14, 88, 9, 65, 5, 58], ⟨247, false, (117407/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [0, 4, 84, 86, 94, 20, 30], ⟨16, true, (18863/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,3, false⟩, [1, 5, 85, 87, 7, 12], ⟨236, true, (94929/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [2, 6, 86, 88, 48, 84], ⟨269, true, (2911/31250)⟩⟩]
def state16 : List Endpoint := [⟨269, true, (2911/31250)⟩, ⟨236, true, (94929/1000000)⟩, ⟨16, true, (18863/200000)⟩, ⟨247, false, (117407/200000)⟩, ⟨689, true, (3189/20000)⟩, ⟨167, true, (22031/200000)⟩, ⟨469, true, (254323/1000000)⟩, ⟨467, true, (18121/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨269, true, (2911/31250)⟩, ⟨236, true, (94929/1000000)⟩, ⟨16, true, (18863/200000)⟩, ⟨247, false, (117407/200000)⟩, ⟨689, true, (3189/20000)⟩, ⟨167, true, (22031/200000)⟩, ⟨469, true, (254323/1000000)⟩, ⟨467, true, (18121/100000)⟩, ⟨146, true, (120069/500000)⟩, ⟨234, true, (280417/1000000)⟩, ⟨47, true, (118897/1000000)⟩, ⟨37, true, (36747/200000)⟩, ⟨346, true, (7833/62500)⟩, ⟨24, true, (172873/500000)⟩, ⟨367, true, (65691/500000)⟩, ⟨46, true, (79873/500000)⟩, ⟨56, true, (328141/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨249, true, (99/200)⟩, ⟨579, false, (3262/15625)⟩, ⟨459, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 15, 16, 19, 21, 30, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [3, 7, 54, 56, 29, 44], ⟨146, false, (584047/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, true⟩, [4, 8, 55, 57, 27, 21, 20], ⟨569, false, (36683/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [30, 8, 2, 58, 29, 26, 44], ⟨156, false, (5699/8000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [27, 46, 47, 48, 18, 19, 5], ⟨67, true, (142667/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [1, 9, 45, 47, 55, 54, 16], ⟨347, true, (163027/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [3, 43, 44, 46, 65, 7, 63], ⟨17, true, (11651/125000)⟩⟩, ⟨.polynomial 43, [19, 36], ⟨25, true, (160883/1000000)⟩⟩, ⟨.polynomial 0, [70, 68, 8], ⟨23, true, (280929/1000000)⟩⟩]
def state17 : List Endpoint := [⟨23, true, (280929/1000000)⟩, ⟨25, true, (160883/1000000)⟩, ⟨17, true, (11651/125000)⟩, ⟨347, true, (163027/1000000)⟩, ⟨67, true, (142667/1000000)⟩, ⟨156, false, (5699/8000)⟩, ⟨569, false, (36683/62500)⟩, ⟨146, false, (584047/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 24, [18, 67, 53], ⟨45, true, (304897/1000000)⟩⟩, ⟨.polynomial 25, [68, 5, 50], ⟨56, true, (328667/1000000)⟩⟩, ⟨.polynomial 36, [11, 64, 24], ⟨237, true, (319311/1000000)⟩⟩, ⟨.polynomial 41, [67, 66, 19], ⟨124, true, (213069/500000)⟩⟩, ⟨.polynomial 26, [68, 66, 19], ⟨247, true, (36721/100000)⟩⟩, ⟨.polynomial 27, [66, 13, 17], ⟨289, true, (172801/500000)⟩⟩, ⟨.polynomial 1, [6, 74, 78, 76, 49], ⟨13, true, (23767/250000)⟩⟩, ⟨.polynomial 37, [24, 69, 4, 71, 18], ⟨236, true, (9501/100000)⟩⟩]
def state18 : List Endpoint := [⟨236, true, (9501/100000)⟩, ⟨13, true, (23767/250000)⟩, ⟨289, true, (172801/500000)⟩, ⟨247, true, (36721/100000)⟩, ⟨124, true, (213069/500000)⟩, ⟨237, true, (319311/1000000)⟩, ⟨56, true, (328667/1000000)⟩, ⟨45, true, (304897/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 28, [25, 62, 4, 67, 37], ⟨245, true, (181507/1000000)⟩⟩, ⟨.polynomial 38, [81, 34, 75, 5, 42], ⟨14, true, (6323/62500)⟩⟩, ⟨.polynomial 7, [6, 77, 62, 11, 5, 78, 50], ⟨127, true, (128613/1000000)⟩⟩, ⟨.polynomial 44, [28, 9, 70, 82, 2, 80, 50], ⟨46, true, (40017/250000)⟩⟩, ⟨.polynomial 30, [5, 76, 22, 29, 81, 8, 56], ⟨136, true, (108579/1000000)⟩⟩, ⟨.polynomial 31, [82, 8, 17, 30, 32, 77, 57], ⟨367, true, (132237/1000000)⟩⟩, ⟨.polynomial 39, [72, 63, 1, 67, 34, 65, 21], ⟨357, true, (104827/1000000)⟩⟩, ⟨.polynomial 40, [86, 84, 7], ⟨23, true, (28101/100000)⟩⟩]
def state19 : List Endpoint := [⟨23, true, (28101/100000)⟩, ⟨357, true, (104827/1000000)⟩, ⟨367, true, (132237/1000000)⟩, ⟨136, true, (108579/1000000)⟩, ⟨46, true, (40017/250000)⟩, ⟨127, true, (128613/1000000)⟩, ⟨14, true, (6323/62500)⟩, ⟨245, true, (181507/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 42, [87, 4, 80], ⟨24, true, (86517/250000)⟩⟩, ⟨.polynomial 32, [34, 48, 81], ⟨346, true, (12601/100000)⟩⟩, ⟨.polynomial 33, [10, 80, 4], ⟨237, true, (320247/1000000)⟩⟩, ⟨.polynomial 15, [0, 64], ⟨37, true, (18457/100000)⟩⟩, ⟨.polynomial 16, [15, 64], ⟨47, true, (119531/1000000)⟩⟩, ⟨.polynomial 17, [15, 63], ⟨89, true, (9447/62500)⟩⟩, ⟨.polynomial 18, [21, 50], ⟨49, true, (57671/250000)⟩⟩, ⟨.polynomial 20, [7], ⟨234, true, (28101/100000)⟩⟩]
def state20 : List Endpoint := [⟨234, true, (28101/100000)⟩, ⟨49, true, (57671/250000)⟩, ⟨89, true, (9447/62500)⟩, ⟨47, true, (119531/1000000)⟩, ⟨37, true, (18457/100000)⟩, ⟨237, true, (320247/1000000)⟩, ⟨346, true, (12601/100000)⟩, ⟨24, true, (86517/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [69, 16, 93, 95, 14, 20, 82], ⟨146, true, (120131/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [70, 17, 94, 96, 4, 20, 28], ⟨467, true, (182011/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [71, 18, 95, 97, 3, 52, 82], ⟨469, true, (254663/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [72, 19, 96, 98, 29, 16, 57], ⟨167, true, (55117/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [73, 20, 97, 99, 6, 22, 83], ⟨689, true, (159951/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,4, true⟩, [70, 14, 96, 9, 73, 5, 67], ⟨247, false, (146743/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [0, 4, 92, 94, 102, 20, 32], ⟨16, true, (94327/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,3, false⟩, [1, 5, 93, 95, 7, 12], ⟨236, true, (95263/1000000)⟩⟩]
def state21 : List Endpoint := [⟨236, true, (95263/1000000)⟩, ⟨16, true, (94327/1000000)⟩, ⟨247, false, (146743/250000)⟩, ⟨689, true, (159951/1000000)⟩, ⟨167, true, (55117/500000)⟩, ⟨469, true, (254663/1000000)⟩, ⟨467, true, (182011/1000000)⟩, ⟨146, true, (120131/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨236, true, (95263/1000000)⟩, ⟨16, true, (94327/1000000)⟩, ⟨247, false, (146743/250000)⟩, ⟨689, true, (159951/1000000)⟩, ⟨167, true, (55117/500000)⟩, ⟨469, true, (254663/1000000)⟩, ⟨467, true, (182011/1000000)⟩, ⟨146, true, (120131/500000)⟩, ⟨234, true, (28101/100000)⟩, ⟨47, true, (119531/1000000)⟩, ⟨37, true, (18457/100000)⟩, ⟨346, true, (12601/100000)⟩, ⟨24, true, (86517/250000)⟩, ⟨367, true, (132237/1000000)⟩, ⟨46, true, (40017/250000)⟩, ⟨56, true, (328667/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨249, true, (99/200)⟩, ⟨579, false, (3262/15625)⟩, ⟨459, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 14, 15, 18, 20, 30, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [2, 6, 53, 55, 17, 51], ⟨269, true, (46581/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [3, 7, 54, 56, 29, 44], ⟨146, false, (36501/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, true⟩, [4, 8, 55, 57, 27, 21, 20], ⟨569, false, (58691/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [30, 8, 2, 58, 29, 26, 44], ⟨156, false, (178093/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [27, 46, 47, 48, 18, 19, 5], ⟨67, true, (35703/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [1, 9, 45, 47, 55, 54, 16], ⟨347, true, (40779/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [3, 43, 44, 46, 65, 7, 63], ⟨17, true, (9321/100000)⟩⟩, ⟨.polynomial 43, [19, 36], ⟨25, true, (161033/1000000)⟩⟩]
def state22 : List Endpoint := [⟨25, true, (161033/1000000)⟩, ⟨17, true, (9321/100000)⟩, ⟨347, true, (40779/250000)⟩, ⟨67, true, (35703/250000)⟩, ⟨156, false, (178093/250000)⟩, ⟨569, false, (58691/100000)⟩, ⟨146, false, (36501/62500)⟩, ⟨269, true, (46581/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 0, [70, 68, 8], ⟨23, true, (281263/1000000)⟩⟩, ⟨.polynomial 24, [18, 67, 53], ⟨45, true, (305531/1000000)⟩⟩, ⟨.polynomial 25, [68, 5, 50], ⟨56, true, (82203/250000)⟩⟩, ⟨.polynomial 36, [11, 64, 24], ⟨237, true, (641/2000)⟩⟩, ⟨.polynomial 41, [67, 66, 19], ⟨124, true, (213131/500000)⟩⟩, ⟨.polynomial 26, [68, 66, 19], ⟨247, true, (368011/1000000)⟩⟩, ⟨.polynomial 27, [66, 13, 17], ⟨289, true, (346113/1000000)⟩⟩, ⟨.polynomial 1, [6, 74, 78, 76, 49], ⟨13, true, (95113/1000000)⟩⟩]
def state23 : List Endpoint := [⟨13, true, (95113/1000000)⟩, ⟨289, true, (346113/1000000)⟩, ⟨247, true, (368011/1000000)⟩, ⟨124, true, (213131/500000)⟩, ⟨237, true, (641/2000)⟩, ⟨56, true, (82203/250000)⟩, ⟨45, true, (305531/1000000)⟩, ⟨23, true, (281263/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 37, [24, 69, 4, 71, 18], ⟨236, true, (95303/1000000)⟩⟩, ⟨.polynomial 28, [25, 62, 4, 67, 37], ⟨245, true, (90879/500000)⟩⟩, ⟨.polynomial 38, [81, 34, 75, 5, 42], ⟨14, true, (25297/250000)⟩⟩, ⟨.polynomial 7, [6, 77, 62, 11, 5, 78, 50], ⟨127, true, (64379/500000)⟩⟩, ⟨.polynomial 44, [28, 9, 70, 82, 2, 80, 50], ⟨46, true, (40103/250000)⟩⟩, ⟨.polynomial 30, [5, 76, 22, 29, 81, 8, 56], ⟨136, true, (108687/1000000)⟩⟩, ⟨.polynomial 31, [82, 8, 17, 30, 32, 77, 57], ⟨367, true, (829/6250)⟩⟩, ⟨.polynomial 39, [72, 63, 1, 67, 34, 65, 21], ⟨357, true, (52479/500000)⟩⟩]
def state24 : List Endpoint := [⟨357, true, (52479/500000)⟩, ⟨367, true, (829/6250)⟩, ⟨136, true, (108687/1000000)⟩, ⟨46, true, (40103/250000)⟩, ⟨127, true, (64379/500000)⟩, ⟨14, true, (25297/250000)⟩, ⟨245, true, (90879/500000)⟩, ⟨236, true, (95303/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 40, [86, 84, 7], ⟨23, true, (281303/1000000)⟩⟩, ⟨.polynomial 42, [87, 4, 80], ⟨24, true, (86603/250000)⟩⟩, ⟨.polynomial 32, [34, 48, 81], ⟨346, true, (126603/1000000)⟩⟩, ⟨.polynomial 33, [10, 80, 4], ⟨237, true, (320943/1000000)⟩⟩, ⟨.polynomial 15, [0, 64], ⟨37, true, (184971/1000000)⟩⟩, ⟨.polynomial 16, [15, 64], ⟨47, true, (7487/62500)⟩⟩, ⟨.polynomial 17, [15, 63], ⟨89, true, (1211/8000)⟩⟩, ⟨.polynomial 18, [21, 50], ⟨49, true, (57791/250000)⟩⟩]
def state25 : List Endpoint := [⟨49, true, (57791/250000)⟩, ⟨89, true, (1211/8000)⟩, ⟨47, true, (7487/62500)⟩, ⟨37, true, (184971/1000000)⟩, ⟨237, true, (320943/1000000)⟩, ⟨346, true, (126603/1000000)⟩, ⟨24, true, (86603/250000)⟩, ⟨23, true, (281303/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 20, [7], ⟨234, true, (281303/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [69, 16, 93, 95, 14, 20, 82], ⟨146, true, (2403/10000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [70, 17, 94, 96, 4, 20, 28], ⟨467, true, (182351/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [71, 18, 95, 97, 3, 52, 82], ⟨469, true, (31851/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [72, 19, 96, 98, 29, 16, 57], ⟨167, true, (55133/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [73, 20, 97, 99, 6, 22, 83], ⟨689, true, (160149/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,4, true⟩, [70, 14, 96, 9, 73, 5, 67], ⟨247, false, (586941/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [0, 4, 92, 94, 102, 20, 32], ⟨16, true, (9433/100000)⟩⟩]
def state26 : List Endpoint := [⟨16, true, (9433/100000)⟩, ⟨247, false, (586941/1000000)⟩, ⟨689, true, (160149/1000000)⟩, ⟨167, true, (55133/500000)⟩, ⟨469, true, (31851/125000)⟩, ⟨467, true, (182351/1000000)⟩, ⟨146, true, (2403/10000)⟩, ⟨234, true, (281303/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨16, true, (9433/100000)⟩, ⟨247, false, (586941/1000000)⟩, ⟨689, true, (160149/1000000)⟩, ⟨167, true, (55133/500000)⟩, ⟨469, true, (31851/125000)⟩, ⟨467, true, (182351/1000000)⟩, ⟨146, true, (2403/10000)⟩, ⟨234, true, (281303/1000000)⟩, ⟨47, true, (7487/62500)⟩, ⟨37, true, (184971/1000000)⟩, ⟨237, true, (320943/1000000)⟩, ⟨346, true, (126603/1000000)⟩, ⟨24, true, (86603/250000)⟩, ⟨367, true, (829/6250)⟩, ⟨46, true, (40103/250000)⟩, ⟨56, true, (82203/250000)⟩, ⟨17, true, (9321/100000)⟩, ⟨149, true, (1/5)⟩, ⟨249, true, (99/200)⟩, ⟨579, false, (3262/15625)⟩, ⟨459, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 17, 19, 29, 33, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,3, false⟩, [1, 5, 54, 56, 7, 10], ⟨236, true, (3817/40000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [2, 6, 55, 57, 19, 53], ⟨269, true, (93167/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [3, 7, 56, 58, 31, 46], ⟨146, false, (73/125)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [31, 7, 1, 59, 30, 27, 45], ⟨156, false, (712371/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [28, 47, 48, 49, 18, 19, 4], ⟨67, true, (142893/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [1, 8, 46, 48, 56, 55, 16], ⟨347, true, (81597/500000)⟩⟩, ⟨.polynomial 43, [18, 36], ⟨25, true, (161193/1000000)⟩⟩, ⟨.polynomial 0, [70, 68, 6], ⟨23, true, (11257/40000)⟩⟩]
def state27 : List Endpoint := [⟨23, true, (11257/40000)⟩, ⟨25, true, (161193/1000000)⟩, ⟨347, true, (81597/500000)⟩, ⟨67, true, (142893/1000000)⟩, ⟨156, false, (712371/1000000)⟩, ⟨146, false, (73/125)⟩, ⟨269, true, (93167/1000000)⟩, ⟨236, true, (3817/40000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 24, [16, 67, 53], ⟨45, true, (4778/15625)⟩⟩, ⟨.polynomial 25, [68, 4, 50], ⟨56, true, (328893/1000000)⟩⟩, ⟨.polynomial 36, [9, 64, 23], ⟨237, true, (64213/200000)⟩⟩, ⟨.polynomial 41, [67, 66, 17], ⟨124, true, (4263/10000)⟩⟩, ⟨.polynomial 26, [68, 66, 17], ⟨247, true, (368351/1000000)⟩⟩, ⟨.polynomial 27, [66, 11, 15], ⟨289, true, (86579/250000)⟩⟩, ⟨.polynomial 1, [6, 74, 78, 76, 49], ⟨13, true, (19027/200000)⟩⟩, ⟨.polynomial 37, [22, 69, 4, 71, 16], ⟨236, true, (23861/250000)⟩⟩]
def state28 : List Endpoint := [⟨236, true, (23861/250000)⟩, ⟨13, true, (19027/200000)⟩, ⟨289, true, (86579/250000)⟩, ⟨247, true, (368351/1000000)⟩, ⟨124, true, (4263/10000)⟩, ⟨237, true, (64213/200000)⟩, ⟨56, true, (328893/1000000)⟩, ⟨45, true, (4778/15625)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 28, [23, 62, 4, 67, 37], ⟨245, true, (90939/500000)⟩⟩, ⟨.polynomial 38, [81, 34, 75, 5, 42], ⟨14, true, (50597/500000)⟩⟩, ⟨.polynomial 7, [6, 77, 62, 11, 5, 78, 50], ⟨127, true, (128831/1000000)⟩⟩, ⟨.polynomial 44, [26, 9, 70, 82, 2, 80, 50], ⟨46, true, (32117/200000)⟩⟩, ⟨.polynomial 30, [5, 76, 20, 27, 81, 8, 56], ⟨136, true, (108737/1000000)⟩⟩, ⟨.polynomial 31, [82, 8, 16, 28, 30, 77, 57], ⟨367, true, (132833/1000000)⟩⟩, ⟨.polynomial 39, [72, 63, 1, 67, 33, 65, 19], ⟨357, true, (13133/125000)⟩⟩, ⟨.polynomial 40, [86, 84, 7], ⟨23, true, (70361/250000)⟩⟩]
def state29 : List Endpoint := [⟨23, true, (70361/250000)⟩, ⟨357, true, (13133/125000)⟩, ⟨367, true, (132833/1000000)⟩, ⟨136, true, (108737/1000000)⟩, ⟨46, true, (32117/200000)⟩, ⟨127, true, (128831/1000000)⟩, ⟨14, true, (50597/500000)⟩, ⟨245, true, (90939/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 42, [87, 4, 80], ⟨24, true, (69317/200000)⟩⟩, ⟨.polynomial 32, [32, 48, 81], ⟨346, true, (7931/62500)⟩⟩, ⟨.polynomial 33, [10, 80, 4], ⟨237, true, (321277/1000000)⟩⟩, ⟨.polynomial 15, [0, 64], ⟨37, true, (46291/250000)⟩⟩, ⟨.polynomial 16, [15, 64], ⟨47, true, (119903/1000000)⟩⟩, ⟨.polynomial 17, [15, 63], ⟨89, true, (18933/125000)⟩⟩, ⟨.polynomial 18, [21, 50], ⟨49, true, (231361/1000000)⟩⟩, ⟨.polynomial 20, [7], ⟨234, true, (70361/250000)⟩⟩]
def state30 : List Endpoint := [⟨234, true, (70361/250000)⟩, ⟨49, true, (231361/1000000)⟩, ⟨89, true, (18933/125000)⟩, ⟨47, true, (119903/1000000)⟩, ⟨37, true, (46291/250000)⟩, ⟨237, true, (321277/1000000)⟩, ⟨346, true, (7931/62500)⟩, ⟨24, true, (69317/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [69, 16, 93, 95, 14, 20, 82], ⟨146, true, (30039/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [70, 17, 94, 96, 4, 20, 27], ⟨467, true, (22813/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [71, 18, 95, 97, 3, 52, 82], ⟨469, true, (25487/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [72, 19, 96, 98, 51, 16, 57], ⟨167, true, (55141/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [73, 20, 97, 99, 6, 22, 83], ⟨689, true, (160231/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,4, true⟩, [70, 14, 96, 9, 73, 5, 67], ⟨247, false, (293463/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [0, 4, 92, 94, 102, 20, 54], ⟨16, true, (94331/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,3, false⟩, [1, 5, 93, 95, 7, 12], ⟨236, true, (47751/500000)⟩⟩]
def state31 : List Endpoint := [⟨236, true, (47751/500000)⟩, ⟨16, true, (94331/1000000)⟩, ⟨247, false, (293463/500000)⟩, ⟨689, true, (160231/1000000)⟩, ⟨167, true, (55141/500000)⟩, ⟨469, true, (25487/100000)⟩, ⟨467, true, (22813/125000)⟩, ⟨146, true, (30039/125000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨236, true, (47751/500000)⟩, ⟨16, true, (94331/1000000)⟩, ⟨247, false, (293463/500000)⟩, ⟨689, true, (160231/1000000)⟩, ⟨167, true, (55141/500000)⟩, ⟨469, true, (25487/100000)⟩, ⟨467, true, (22813/125000)⟩, ⟨146, true, (30039/125000)⟩, ⟨234, true, (70361/250000)⟩, ⟨47, true, (119903/1000000)⟩, ⟨37, true, (46291/250000)⟩, ⟨346, true, (7931/62500)⟩, ⟨24, true, (69317/200000)⟩, ⟨367, true, (132833/1000000)⟩, ⟨46, true, (32117/200000)⟩, ⟨56, true, (328893/1000000)⟩, ⟨17, true, (9321/100000)⟩, ⟨149, true, (1/5)⟩, ⟨249, true, (99/200)⟩, ⟨579, false, (3262/15625)⟩, ⟨459, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 14, 15, 18, 20, 30, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [2, 6, 54, 56, 18, 52], ⟨269, true, (9317/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [3, 7, 55, 57, 30, 45], ⟨146, false, (583993/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [30, 7, 1, 58, 29, 26, 44], ⟨156, false, (71237/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [27, 46, 47, 48, 17, 18, 4], ⟨67, true, (28587/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [1, 8, 45, 47, 55, 54, 15], ⟨347, true, (5101/31250)⟩⟩, ⟨.polynomial 43, [17, 35], ⟨25, true, (161273/1000000)⟩⟩, ⟨.polynomial 0, [69, 67, 6], ⟨23, true, (140751/500000)⟩⟩, ⟨.polynomial 24, [16, 66, 52], ⟨45, true, (305903/1000000)⟩⟩]
def state32 : List Endpoint := [⟨45, true, (305903/1000000)⟩, ⟨23, true, (140751/500000)⟩, ⟨25, true, (161273/1000000)⟩, ⟨347, true, (5101/31250)⟩, ⟨67, true, (28587/200000)⟩, ⟨156, false, (71237/100000)⟩, ⟨146, false, (583993/1000000)⟩, ⟨269, true, (9317/100000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 25, [67, 4, 49], ⟨56, true, (65787/200000)⟩⟩, ⟨.polynomial 36, [9, 63, 22], ⟨237, true, (64267/200000)⟩⟩, ⟨.polynomial 41, [66, 65, 17], ⟨124, true, (53289/125000)⟩⟩, ⟨.polynomial 26, [67, 65, 17], ⟨247, true, (46063/125000)⟩⟩, ⟨.polynomial 27, [65, 11, 15], ⟨289, true, (346401/1000000)⟩⟩, ⟨.polynomial 1, [6, 73, 77, 75, 48], ⟨13, true, (19029/200000)⟩⟩, ⟨.polynomial 37, [22, 68, 4, 70, 16], ⟨236, true, (95511/1000000)⟩⟩, ⟨.polynomial 28, [23, 61, 4, 66, 36], ⟨245, true, (90967/500000)⟩⟩]
def state33 : List Endpoint := [⟨245, true, (90967/500000)⟩, ⟨236, true, (95511/1000000)⟩, ⟨13, true, (19029/200000)⟩, ⟨289, true, (346401/1000000)⟩, ⟨247, true, (46063/125000)⟩, ⟨124, true, (53289/125000)⟩, ⟨237, true, (64267/200000)⟩, ⟨56, true, (65787/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 38, [80, 33, 74, 5, 41], ⟨14, true, (25299/250000)⟩⟩, ⟨.polynomial 7, [6, 76, 61, 11, 5, 77, 49], ⟨127, true, (4027/31250)⟩⟩, ⟨.polynomial 44, [26, 9, 69, 81, 2, 79, 49], ⟨46, true, (16067/100000)⟩⟩, ⟨.polynomial 30, [5, 75, 20, 27, 80, 8, 55], ⟨136, true, (108759/1000000)⟩⟩, ⟨.polynomial 31, [81, 8, 16, 28, 30, 76, 56], ⟨367, true, (66463/500000)⟩⟩, ⟨.polynomial 39, [71, 62, 1, 66, 32, 64, 19], ⟨357, true, (21023/200000)⟩⟩, ⟨.polynomial 40, [85, 83, 7], ⟨23, true, (281511/1000000)⟩⟩, ⟨.polynomial 42, [86, 4, 79], ⟨24, true, (34667/100000)⟩⟩]
def state34 : List Endpoint := [⟨24, true, (34667/100000)⟩, ⟨23, true, (281511/1000000)⟩, ⟨357, true, (21023/200000)⟩, ⟨367, true, (66463/500000)⟩, ⟨136, true, (108759/1000000)⟩, ⟨46, true, (16067/100000)⟩, ⟨127, true, (4027/31250)⟩, ⟨14, true, (25299/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 32, [32, 47, 80], ⟨346, true, (127037/1000000)⟩⟩, ⟨.polynomial 33, [10, 79, 4], ⟨237, true, (321437/1000000)⟩⟩, ⟨.polynomial 15, [0, 63], ⟨37, true, (23157/125000)⟩⟩, ⟨.polynomial 16, [15, 63], ⟨47, true, (7497/62500)⟩⟩, ⟨.polynomial 17, [15, 62], ⟨89, true, (151501/1000000)⟩⟩, ⟨.polynomial 18, [21, 49], ⟨49, true, (46289/200000)⟩⟩, ⟨.polynomial 20, [7], ⟨234, true, (281511/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [68, 16, 92, 94, 14, 20, 81], ⟨146, true, (48063/200000)⟩⟩]
def state35 : List Endpoint := [⟨146, true, (48063/200000)⟩, ⟨234, true, (281511/1000000)⟩, ⟨49, true, (46289/200000)⟩, ⟨89, true, (151501/1000000)⟩, ⟨47, true, (7497/62500)⟩, ⟨37, true, (23157/125000)⟩, ⟨237, true, (321437/1000000)⟩, ⟨346, true, (127037/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [69, 17, 93, 95, 4, 20, 27], ⟨467, true, (182573/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [70, 18, 94, 96, 3, 51, 81], ⟨469, true, (127449/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [71, 19, 95, 97, 50, 16, 56], ⟨167, true, (110289/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [72, 20, 96, 98, 6, 22, 82], ⟨689, true, (80133/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,4, true⟩, [69, 14, 95, 9, 72, 5, 66], ⟨247, false, (586919/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,3, false⟩, [0, 4, 91, 93, 6, 11], ⟨236, true, (95539/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [1, 5, 92, 94, 56, 90], ⟨269, true, (93171/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [2, 6, 93, 95, 68, 83], ⟨146, false, (583989/1000000)⟩⟩]
def state36 : List Endpoint := [⟨146, false, (583989/1000000)⟩, ⟨269, true, (93171/1000000)⟩, ⟨236, true, (95539/1000000)⟩, ⟨247, false, (586919/1000000)⟩, ⟨689, true, (80133/500000)⟩, ⟨167, true, (110289/1000000)⟩, ⟨469, true, (127449/500000)⟩, ⟨467, true, (182573/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨146, false, (583989/1000000)⟩, ⟨269, true, (93171/1000000)⟩, ⟨236, true, (95539/1000000)⟩, ⟨247, false, (586919/1000000)⟩, ⟨689, true, (80133/500000)⟩, ⟨167, true, (110289/1000000)⟩, ⟨469, true, (127449/500000)⟩, ⟨467, true, (182573/1000000)⟩, ⟨146, true, (48063/200000)⟩, ⟨234, true, (281511/1000000)⟩, ⟨37, true, (23157/125000)⟩, ⟨346, true, (127037/1000000)⟩, ⟨24, true, (34667/100000)⟩, ⟨367, true, (66463/500000)⟩, ⟨46, true, (16067/100000)⟩, ⟨56, true, (65787/200000)⟩, ⟨16, true, (94331/1000000)⟩, ⟨17, true, (9321/100000)⟩, ⟨149, true, (1/5)⟩, ⟨249, true, (99/200)⟩, ⟨579, false, (3262/15625)⟩, ⟨459, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 15, 16, 19, 21, 31, 41, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [29, 6, 1, 56, 28, 25, 43], ⟨156, false, (712369/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [26, 45, 46, 47, 15, 16, 17], ⟨67, true, (35739/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [1, 7, 44, 46, 53, 52, 13], ⟨347, true, (163251/1000000)⟩⟩, ⟨.polynomial 43, [15, 34], ⟨25, true, (161313/1000000)⟩⟩, ⟨.polynomial 0, [67, 65, 6], ⟨23, true, (281539/1000000)⟩⟩, ⟨.polynomial 25, [64, 3, 47], ⟨56, true, (82239/250000)⟩⟩, ⟨.polynomial 36, [8, 60, 19], ⟨237, true, (64293/200000)⟩⟩, ⟨.polynomial 41, [63, 62, 15], ⟨124, true, (85263/200000)⟩⟩]
def state37 : List Endpoint := [⟨124, true, (85263/200000)⟩, ⟨237, true, (64293/200000)⟩, ⟨56, true, (82239/250000)⟩, ⟨23, true, (281539/1000000)⟩, ⟨25, true, (161313/1000000)⟩, ⟨347, true, (163251/1000000)⟩, ⟨67, true, (35739/250000)⟩, ⟨156, false, (712369/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 26, [64, 62, 15], ⟨247, true, (368573/1000000)⟩⟩, ⟨.polynomial 27, [62, 10, 13], ⟨289, true, (346437/1000000)⟩⟩, ⟨.polynomial 1, [5, 70, 74, 72, 46], ⟨13, true, (1903/20000)⟩⟩, ⟨.polynomial 37, [20, 65, 4, 67, 14], ⟨236, true, (11943/125000)⟩⟩, ⟨.polynomial 28, [21, 59, 4, 63, 34], ⟨245, true, (181961/1000000)⟩⟩, ⟨.polynomial 38, [77, 31, 71, 5, 39], ⟨14, true, (101197/1000000)⟩⟩, ⟨.polynomial 7, [6, 73, 59, 10, 5, 74, 47], ⟨127, true, (128879/1000000)⟩⟩, ⟨.polynomial 44, [24, 9, 66, 78, 2, 76, 47], ⟨46, true, (16071/100000)⟩⟩]
def state38 : List Endpoint := [⟨46, true, (16071/100000)⟩, ⟨127, true, (128879/1000000)⟩, ⟨14, true, (101197/1000000)⟩, ⟨245, true, (181961/1000000)⟩, ⟨236, true, (11943/125000)⟩, ⟨13, true, (1903/20000)⟩, ⟨289, true, (346437/1000000)⟩, ⟨247, true, (368573/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 30, [5, 72, 32, 25, 77, 8, 53], ⟨136, true, (10877/100000)⟩⟩, ⟨.polynomial 31, [78, 8, 15, 26, 27, 73, 54], ⟨367, true, (13297/100000)⟩⟩, ⟨.polynomial 39, [68, 60, 1, 64, 29, 62, 18], ⟨357, true, (5257/50000)⟩⟩, ⟨.polynomial 40, [82, 80, 7], ⟨23, true, (35193/125000)⟩⟩, ⟨.polynomial 32, [29, 44, 76], ⟨346, true, (1986/15625)⟩⟩, ⟨.polynomial 33, [9, 75, 3], ⟨237, true, (160757/500000)⟩⟩, ⟨.polynomial 15, [0, 60], ⟨37, true, (1853/10000)⟩⟩, ⟨.polynomial 16, [14, 60], ⟨47, true, (4799/40000)⟩⟩]
def state39 : List Endpoint := [⟨47, true, (4799/40000)⟩, ⟨37, true, (1853/10000)⟩, ⟨237, true, (160757/500000)⟩, ⟨346, true, (1986/15625)⟩, ⟨23, true, (35193/125000)⟩, ⟨357, true, (5257/50000)⟩, ⟨367, true, (13297/100000)⟩, ⟨136, true, (10877/100000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 17, [14, 59], ⟨89, true, (151517/1000000)⟩⟩, ⟨.polynomial 20, [5], ⟨234, true, (35193/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [64, 14, 87, 89, 12, 18, 76], ⟨146, true, (240317/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [65, 15, 88, 90, 3, 18, 24], ⟨467, true, (36521/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [66, 16, 89, 91, 45, 13, 51], ⟨167, true, (27573/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [67, 17, 90, 92, 4, 19, 77], ⟨689, true, (80141/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,4, true⟩, [64, 11, 89, 7, 67, 4, 61], ⟨247, false, (117383/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [0, 3, 85, 87, 95, 17, 48], ⟨16, true, (23583/250000)⟩⟩]
def state40 : List Endpoint := [⟨16, true, (23583/250000)⟩, ⟨247, false, (117383/200000)⟩, ⟨689, true, (80141/500000)⟩, ⟨167, true, (27573/250000)⟩, ⟨467, true, (36521/200000)⟩, ⟨146, true, (240317/1000000)⟩, ⟨234, true, (35193/125000)⟩, ⟨89, true, (151517/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨16, true, (23583/250000)⟩, ⟨247, false, (117383/200000)⟩, ⟨689, true, (80141/500000)⟩, ⟨167, true, (27573/250000)⟩, ⟨467, true, (36521/200000)⟩, ⟨146, true, (240317/1000000)⟩, ⟨234, true, (35193/125000)⟩, ⟨47, true, (4799/40000)⟩, ⟨37, true, (1853/10000)⟩, ⟨237, true, (160757/500000)⟩, ⟨346, true, (1986/15625)⟩, ⟨367, true, (13297/100000)⟩, ⟨46, true, (16071/100000)⟩, ⟨56, true, (82239/250000)⟩, ⟨156, false, (712369/1000000)⟩, ⟨269, true, (93171/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨249, true, (99/200)⟩, ⟨579, false, (3262/15625)⟩, ⟨459, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 14, 16, 26, 31, 33, 50, 51, 52, 53, 54, 57, 59, 62, 63, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,3, false⟩, [1, 4, 42, 44, 6, 9], ⟨236, true, (95557/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [2, 5, 43, 45, 24, 36], ⟨146, false, (583987/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, true⟩, [3, 6, 44, 46, 24, 21, 20], ⟨569, false, (293447/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [24, 37, 38, 39, 15, 16, 3], ⟨67, true, (71483/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [18, 7, 36, 38, 43, 42, 14], ⟨347, true, (163259/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [2, 34, 35, 37, 53, 5, 51], ⟨17, true, (93211/1000000)⟩⟩, ⟨.polynomial 0, [57, 55, 5], ⟨23, true, (281557/1000000)⟩⟩, ⟨.polynomial 24, [14, 54, 43], ⟨45, true, (12239/40000)⟩⟩]
def state41 : List Endpoint := [⟨45, true, (12239/40000)⟩, ⟨23, true, (281557/1000000)⟩, ⟨17, true, (93211/1000000)⟩, ⟨347, true, (163259/1000000)⟩, ⟨67, true, (71483/500000)⟩, ⟨569, false, (293447/500000)⟩, ⟨146, false, (583987/1000000)⟩, ⟨236, true, (95557/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 25, [55, 4, 40], ⟨56, true, (164483/500000)⟩⟩, ⟨.polynomial 36, [8, 51, 20], ⟨237, true, (321527/1000000)⟩⟩, ⟨.polynomial 41, [54, 53, 15], ⟨124, true, (426317/1000000)⟩⟩, ⟨.polynomial 26, [55, 53, 15], ⟨247, true, (73721/200000)⟩⟩, ⟨.polynomial 27, [53, 27, 14], ⟨289, true, (346453/1000000)⟩⟩, ⟨.polynomial 1, [6, 61, 65, 63, 39], ⟨13, true, (95153/1000000)⟩⟩, ⟨.polynomial 37, [20, 56, 4, 58, 15], ⟨236, true, (2389/25000)⟩⟩, ⟨.polynomial 30, [1, 59, 15, 21, 64, 4, 42], ⟨136, true, (4351/40000)⟩⟩]
def state42 : List Endpoint := [⟨136, true, (4351/40000)⟩, ⟨236, true, (2389/25000)⟩, ⟨13, true, (95153/1000000)⟩, ⟨289, true, (346453/1000000)⟩, ⟨247, true, (73721/200000)⟩, ⟨124, true, (426317/1000000)⟩, ⟨237, true, (321527/1000000)⟩, ⟨56, true, (164483/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 31, [65, 4, 12, 22, 24, 60, 43], ⟨367, true, (132991/1000000)⟩⟩, ⟨.polynomial 39, [55, 49, 1, 53, 27, 51, 15], ⟨357, true, (1643/15625)⟩⟩, ⟨.polynomial 40, [69, 67, 3], ⟨23, true, (7039/25000)⟩⟩, ⟨.polynomial 33, [4, 61, 2], ⟨237, true, (321551/1000000)⟩⟩, ⟨.polynomial 15, [0, 48], ⟨37, true, (92661/500000)⟩⟩, ⟨.polynomial 16, [9, 48], ⟨47, true, (23997/200000)⟩⟩, ⟨.polynomial 18, [14, 41], ⟨49, true, (463/2000)⟩⟩, ⟨.polynomial 20, [4], ⟨234, true, (7039/25000)⟩⟩]
def state43 : List Endpoint := [⟨234, true, (7039/25000)⟩, ⟨49, true, (463/2000)⟩, ⟨47, true, (23997/200000)⟩, ⟨37, true, (92661/500000)⟩, ⟨237, true, (321551/1000000)⟩, ⟨23, true, (7039/25000)⟩, ⟨357, true, (1643/15625)⟩, ⟨367, true, (132991/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨234, true, (7039/25000)⟩, ⟨49, true, (463/2000)⟩, ⟨47, true, (23997/200000)⟩, ⟨37, true, (92661/500000)⟩, ⟨237, true, (321551/1000000)⟩, ⟨23, true, (7039/25000)⟩, ⟨357, true, (1643/15625)⟩, ⟨136, true, (4351/40000)⟩, ⟨236, true, (2389/25000)⟩, ⟨289, true, (346453/1000000)⟩, ⟨247, true, (73721/200000)⟩, ⟨56, true, (164483/500000)⟩, ⟨17, true, (93211/1000000)⟩, ⟨347, true, (163259/1000000)⟩, ⟨16, true, (23583/250000)⟩, ⟨149, true, (1/5)⟩, ⟨249, true, (99/200)⟩, ⟨134, false, (721/1000)⟩, ⟨245, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 15, 18, 19, 24, 40, 41, 44, 48, 49, 51, 52, 53, 54, 55, 56, 57, 59, 61, 64, 66, 68, 69, 70, 71, 73, 75, 76] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [21, 8, 35, 36, 2, 10, 13], ⟨467, true, (182619/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,4, true⟩, [20, 7, 35, 4, 21, 1, 19], ⟨247, false, (293457/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,3, false⟩, [0, 1, 32, 33, 2, 6], ⟨236, true, (47783/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [1, 2, 33, 34, 19, 32], ⟨269, true, (23293/250000)⟩⟩]
def state44 : List Endpoint := [⟨269, true, (23293/250000)⟩, ⟨236, true, (47783/500000)⟩, ⟨247, false, (293457/500000)⟩, ⟨467, true, (182619/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-7039/25000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-463/2000),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-346453/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor8 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-1/5),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-47783/500000),[])]
def factor11 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-279/1000),[])]
def factor12 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-23583/250000),[])]
def factor13 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-4351/40000),[])]
def factor14 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-23293/250000),[])]
def factor15 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-321551/1000000),[])]
def factor16 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-93211/1000000),[])]
def factor17 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-1643/15625),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-164483/500000),[])]
def factor23 : Polynomial := [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2]),(-1,[4])]
def factor25 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[3]), (-1,[0]), ((-21/250),[])]
def factor32 : Polynomial := [(1,[4]),(-1,[3])]
def factor33 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
def factor34 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-93/1000),[])]
def factor36 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
namespace CoordinateRelation38
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation38
def factor38 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state44, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (7039/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((7039/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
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
  · have he := hb (⟨49, true, (463/2000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((463/2000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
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
  · have he := hb (⟨289, true, (346453/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((346453/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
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
  · have he := hb (⟨134, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (1/5)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((1/5):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (47783/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((47783/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (23583/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((23583/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (4351/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((4351/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (23293/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((23293/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (321551/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((321551/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (93211/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((93211/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (1643/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((1643/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (164483/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((164483/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_bounds.overlap_rational.1
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel)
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

def terminalBox : Box := [((233399/500000),(555253/1000000)), ((2449/10000),(340009/1000000)), ((182877/250000),(836429/1000000)), ((275399/500000),(5581/8000)), ((697671/1000000),(836429/1000000)), ((4627/6250),(52909/62500)), ((36061/100000),(428583/1000000)), ((156761/1000000),(104529/500000)), ((94293/250000),(332877/500000)), ((672613/1000000),(848349/1000000)), ((451787/500000),1), ((2377/15625),(374307/1000000)), ((2449/10000),(501083/1000000)), ((908647/1000000),1)]

def box0 : Box := [((373923/1000000),(31657/55000)), ((23131/125000),(9683/25000)), ((15317/25000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((307017/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((269/2000),(31657/55000)), ((23131/125000),(31657/55000)), ((611659/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(373923/1000000)⟩, ⟨0,1,false,(9683/25000)⟩, ⟨0,2,true,(15317/25000)⟩, ⟨1,1,true,(23131/125000)⟩, ⟨1,5,true,(307017/500000)⟩, ⟨2,13,true,(611659/1000000)⟩, ⟨3,12,true,(23131/125000)⟩, ⟨4,11,true,(269/2000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((373923/1000000),(31657/55000)), ((23131/125000),(9683/25000)), ((15317/25000),(874663/1000000)), ((23343/55000),(394311/500000)), ((426001/1000000),(220/251)), ((307017/500000),(1731/2000)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((778219/1000000),1), ((269/2000),(31657/55000)), ((23131/125000),(31657/55000)), ((100203/125000),1)]
def cutGroup1 : List Cut := [⟨5,10,true,(531501/1000000)⟩, ⟨6,2,false,(874663/1000000)⟩, ⟨6,10,true,(778219/1000000)⟩, ⟨7,3,false,(394311/500000)⟩, ⟨8,13,true,(352447/500000)⟩, ⟨9,4,true,(426001/1000000)⟩, ⟨9,5,false,(1731/2000)⟩, ⟨9,13,true,(100203/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((373923/1000000),(31657/55000)), ((23131/125000),(9683/25000)), ((15317/25000),(874663/1000000)), ((23343/55000),(394311/500000)), ((426001/1000000),(220/251)), ((307017/500000),(1731/2000)), ((13911/50000),(30447/50000)), ((69289/500000),(551253/1000000)), ((31/251),(220/251)), ((116569/250000),(220/251)), ((778219/1000000),1), ((269/2000),(31657/55000)), ((23131/125000),(552611/1000000)), ((100203/125000),1)]
def cutGroup2 : List Cut := [⟨10,7,true,(69289/500000)⟩, ⟨11,7,false,(298249/500000)⟩, ⟨11,12,false,(552611/1000000)⟩, ⟨12,6,true,(23987/125000)⟩, ⟨13,6,false,(30447/50000)⟩, ⟨13,7,false,(551253/1000000)⟩, ⟨14,6,true,(13911/50000)⟩, ⟨15,9,true,(116569/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((376593/1000000),(31657/55000)), ((23131/125000),(9683/25000)), ((15317/25000),(874663/1000000)), ((23343/55000),(394311/500000)), ((426001/1000000),(220/251)), ((307017/500000),(1731/2000)), ((4779/15625),(30447/50000)), ((69289/500000),(1552/3125)), ((8689/31250),(730173/1000000)), ((568581/1000000),(220/251)), ((778219/1000000),1), ((269/2000),(31657/55000)), ((23131/125000),(552611/1000000)), ((100203/125000),1)]
def cutGroup3 : List Cut := [⟨16,8,true,(11851/62500)⟩, ⟨17,8,false,(192779/250000)⟩, ⟨18,8,true,(8689/31250)⟩, ⟨19,6,true,(4779/15625)⟩, ⟨20,8,false,(730173/1000000)⟩, ⟨21,9,true,(568581/1000000)⟩, ⟨22,7,false,(1552/3125)⟩, ⟨23,0,true,(376593/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((376593/1000000),(31657/55000)), ((23131/125000),(9683/25000)), ((307829/500000),(214437/250000)), ((23343/55000),(394311/500000)), ((426001/1000000),(214437/250000)), ((307017/500000),(1731/2000)), ((4779/15625),(502503/1000000)), ((69289/500000),(16749/62500)), ((8689/31250),(730173/1000000)), ((568581/1000000),(220/251)), ((778219/1000000),1), ((134857/1000000),(546651/1000000)), ((23131/125000),(552611/1000000)), ((100203/125000),1)]
def cutGroup4 : List Cut := [⟨23,2,true,(307829/500000)⟩, ⟨23,6,false,(502503/1000000)⟩, ⟨23,7,false,(16749/62500)⟩, ⟨24,4,false,(874663/1000000)⟩, ⟨25,11,true,(134857/1000000)⟩, ⟨26,2,false,(214437/250000)⟩, ⟨26,11,false,(546651/1000000)⟩, ⟨27,4,false,(214437/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((376593/1000000),(566307/1000000)), ((191689/1000000),(9683/25000)), ((307829/500000),(214437/250000)), ((460593/1000000),(394311/500000)), ((7459/12500),(214437/250000)), ((9636/15625),(107719/125000)), ((4779/15625),(502503/1000000)), ((69289/500000),(16749/62500)), ((8689/31250),(730173/1000000)), ((568581/1000000),(220/251)), ((778219/1000000),1), ((134857/1000000),(546651/1000000)), ((191689/1000000),(552611/1000000)), ((100203/125000),1)]
def cutGroup5 : List Cut := [⟨28,5,false,(107719/125000)⟩, ⟨29,12,true,(191689/1000000)⟩, ⟨30,1,true,(191689/1000000)⟩, ⟨30,5,true,(9636/15625)⟩, ⟨31,3,true,(460593/1000000)⟩, ⟨32,4,true,(460593/1000000)⟩, ⟨33,0,false,(566307/1000000)⟩, ⟨33,4,true,(7459/12500)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((16909/40000),(566307/1000000)), ((26479/125000),(180281/500000)), ((5511/8000),(427867/500000)), ((460593/1000000),(394311/500000)), ((7459/12500),(214437/250000)), ((136131/200000),(107719/125000)), ((4779/15625),(502503/1000000)), ((69289/500000),(16749/62500)), ((8689/31250),(730173/1000000)), ((568581/1000000),(220/251)), ((778219/1000000),1), ((143981/1000000),(546651/1000000)), ((26479/125000),(552611/1000000)), ((100203/125000),1)]
def cutGroup6 : List Cut := [⟨0,0,true,(16909/40000)⟩, ⟨0,1,false,(180281/500000)⟩, ⟨0,2,true,(5511/8000)⟩, ⟨1,1,true,(26479/125000)⟩, ⟨1,5,true,(136131/200000)⟩, ⟨3,12,true,(26479/125000)⟩, ⟨4,11,true,(143981/1000000)⟩, ⟨6,2,false,(427867/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((16909/40000),(566307/1000000)), ((26479/125000),(180281/500000)), ((5511/8000),(427867/500000)), ((460593/1000000),(369611/500000)), ((7459/12500),(214437/250000)), ((136131/200000),(856019/1000000)), ((4779/15625),(502503/1000000)), ((2319/15625),(16749/62500)), ((8689/31250),(730173/1000000)), ((568581/1000000),(856019/1000000)), ((172721/200000),1), ((143981/1000000),(489707/1000000)), ((26479/125000),(132531/250000)), ((108493/125000),1)]
def cutGroup7 : List Cut := [⟨6,10,true,(172721/200000)⟩, ⟨6,11,false,(489707/1000000)⟩, ⟨7,3,false,(369611/500000)⟩, ⟨9,5,false,(856019/1000000)⟩, ⟨9,13,true,(108493/125000)⟩, ⟨10,7,true,(2319/15625)⟩, ⟨11,12,false,(132531/250000)⟩, ⟨34,9,false,(856019/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((423789/1000000),(566307/1000000)), ((26479/125000),(180281/500000)), ((5511/8000),(427867/500000)), ((460593/1000000),(369611/500000)), ((7459/12500),(214437/250000)), ((136131/200000),(856019/1000000)), ((168299/500000),(116811/250000)), ((2319/15625),(1879/8000)), ((171067/500000),(688477/1000000)), ((622147/1000000),(856019/1000000)), ((172721/200000),1), ((143981/1000000),(489707/1000000)), ((26479/125000),(132531/250000)), ((108493/125000),1)]
def cutGroup8 : List Cut := [⟨18,8,true,(4763/15625)⟩, ⟨19,6,true,(168299/500000)⟩, ⟨20,8,false,(688477/1000000)⟩, ⟨35,8,true,(171067/500000)⟩, ⟨21,9,true,(622147/1000000)⟩, ⟨23,0,true,(423789/1000000)⟩, ⟨23,6,false,(116811/250000)⟩, ⟨23,7,false,(1879/8000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((423789/1000000),(566307/1000000)), ((8671/40000),(180281/500000)), ((5511/8000),(843643/1000000)), ((460593/1000000),(369611/500000)), ((7459/12500),(843643/1000000)), ((136131/200000),(170561/200000)), ((168299/500000),(116811/250000)), ((2319/15625),(1879/8000)), ((171067/500000),(688477/1000000)), ((622147/1000000),(856019/1000000)), ((172721/200000),1), ((144431/1000000),(440307/1000000)), ((8671/40000),(132531/250000)), ((108493/125000),1)]
def cutGroup9 : List Cut := [⟨24,4,false,(427867/500000)⟩, ⟨25,11,true,(144431/1000000)⟩, ⟨26,2,false,(843643/1000000)⟩, ⟨26,11,false,(440307/1000000)⟩, ⟨27,4,false,(843643/1000000)⟩, ⟨28,5,false,(170561/200000)⟩, ⟨29,12,true,(8671/40000)⟩, ⟨30,1,true,(8671/40000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((449153/1000000),(34941/62500)), ((57599/250000),(340009/1000000)), ((720409/1000000),(843643/1000000)), ((507789/1000000),(369611/500000)), ((161399/250000),(843643/1000000)), ((681719/1000000),(170561/200000)), ((168299/500000),(116811/250000)), ((2319/15625),(1879/8000)), ((171067/500000),(688477/1000000)), ((622147/1000000),(856019/1000000)), ((172721/200000),1), ((144431/1000000),(440307/1000000)), ((8671/40000),(132531/250000)), ((108493/125000),1)]
def cutGroup10 : List Cut := [⟨30,5,true,(681719/1000000)⟩, ⟨31,3,true,(507789/1000000)⟩, ⟨33,0,false,(34941/62500)⟩, ⟨33,4,true,(161399/250000)⟩, ⟨0,0,true,(449153/1000000)⟩, ⟨0,1,false,(340009/1000000)⟩, ⟨0,2,true,(720409/1000000)⟩, ⟨1,1,true,(57599/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((449153/1000000),(34941/62500)), ((57599/250000),(340009/1000000)), ((720409/1000000),(420861/500000)), ((507789/1000000),(360343/500000)), ((161399/250000),(843643/1000000)), ((28907/40000),(848349/1000000)), ((168299/500000),(116811/250000)), ((2319/15625),(1879/8000)), ((171067/500000),(688477/1000000)), ((622147/1000000),(856019/1000000)), ((451787/500000),1), ((151651/1000000),(203297/500000)), ((57599/250000),(132531/250000)), ((108493/125000),1)]
def cutGroup11 : List Cut := [⟨1,5,true,(28907/40000)⟩, ⟨3,12,true,(57599/250000)⟩, ⟨4,11,true,(151651/1000000)⟩, ⟨6,2,false,(420861/500000)⟩, ⟨6,10,true,(451787/500000)⟩, ⟨6,11,false,(203297/500000)⟩, ⟨7,3,false,(360343/500000)⟩, ⟨9,5,false,(848349/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((449153/1000000),(34941/62500)), ((57599/250000),(340009/1000000)), ((720409/1000000),(420861/500000)), ((507789/1000000),(360343/500000)), ((161399/250000),(843643/1000000)), ((28907/40000),(848349/1000000)), ((36061/100000),(116811/250000)), ((6253/40000),(1879/8000)), ((182017/500000),(332877/500000)), ((672613/1000000),(848349/1000000)), ((451787/500000),1), ((151651/1000000),(203297/500000)), ((57599/250000),(508297/1000000)), ((908647/1000000),1)]
def cutGroup12 : List Cut := [⟨9,12,false,(508297/1000000)⟩, ⟨9,13,true,(908647/1000000)⟩, ⟨10,7,true,(6253/40000)⟩, ⟨34,9,false,(848349/1000000)⟩, ⟨19,6,true,(36061/100000)⟩, ⟨20,8,false,(332877/500000)⟩, ⟨35,8,true,(182017/500000)⟩, ⟨21,9,true,(672613/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((233399/500000),(34941/62500)), ((57599/250000),(340009/1000000)), ((182877/250000),(420861/500000)), ((507789/1000000),(360343/500000)), ((161399/250000),(420861/500000)), ((28907/40000),(848349/1000000)), ((36061/100000),(428583/1000000)), ((156761/1000000),(104529/500000)), ((94293/250000),(332877/500000)), ((672613/1000000),(848349/1000000)), ((451787/500000),1), ((151651/1000000),(203297/500000)), ((57599/250000),(508297/1000000)), ((908647/1000000),1)]
def cutGroup13 : List Cut := [⟨36,8,true,(94293/250000)⟩, ⟨23,0,true,(233399/500000)⟩, ⟨23,2,true,(182877/250000)⟩, ⟨23,6,false,(220003/500000)⟩, ⟨23,7,false,(104529/500000)⟩, ⟨37,6,false,(428583/1000000)⟩, ⟨37,7,true,(156761/1000000)⟩, ⟨24,4,false,(420861/500000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def box14 : Box := [((233399/500000),(34941/62500)), ((2449/10000),(340009/1000000)), ((182877/250000),(836429/1000000)), ((507789/1000000),(360343/500000)), ((161399/250000),(836429/1000000)), ((28907/40000),(52909/62500)), ((36061/100000),(428583/1000000)), ((156761/1000000),(104529/500000)), ((94293/250000),(332877/500000)), ((672613/1000000),(848349/1000000)), ((451787/500000),1), ((2377/15625),(374307/1000000)), ((2449/10000),(501083/1000000)), ((908647/1000000),1)]
def cutGroup14 : List Cut := [⟨25,11,true,(2377/15625)⟩, ⟨26,2,false,(836429/1000000)⟩, ⟨26,11,false,(374307/1000000)⟩, ⟨27,4,false,(836429/1000000)⟩, ⟨28,5,false,(52909/62500)⟩, ⟨28,12,false,(501083/1000000)⟩, ⟨29,12,true,(2449/10000)⟩, ⟨30,1,true,(2449/10000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some box14 := by
  decide +kernel

def cutGroup15 : List Cut := [⟨30,5,true,(4627/6250)⟩, ⟨31,3,true,(275399/500000)⟩, ⟨33,0,false,(555253/1000000)⟩, ⟨33,4,true,(697671/1000000)⟩, ⟨38,3,false,(5581/8000)⟩]
theorem cutCheck15 : refineBox coordinateFactors box14 cutGroup15 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state44, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck15
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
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
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  exact coordinate_bounds p hs hstate44

end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (3,9,7) false, Bracket.fact (5,2,7) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,6,8) true, Bracket.fact (0,4,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) false, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) false :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-73818915849/250000000000))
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
            [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((-7200781/25000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,6) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-2821908939/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,8) true) := by
    apply Bracket.fact_intro (0,6,8) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 8 false
            [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10])] ((-1960499003/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,8) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-2652757073/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,6,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-21786401169/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((4907129741/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (0,7,9) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-4285836091/20000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((2079489309/25000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-256206985677/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-34500562233/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-25713251163/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-173522597211/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-225018046337/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-364335940113/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,6,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-77073546967/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,6,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-25597819667/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,7,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-56986359613/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (1,6,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-1045893441/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb19 := (Bracket.fact (1,7,8) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-320317926199/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
          [(1,[2]), (-1,[1])] ((591529/1000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
          [(1,[2, 13]), (-1,[1, 13])] ((591529/1000000))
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

def seeds : List Endpoint := [⟨245, false, (252857319371/500000000000)⟩, ⟨23, false, (328448251837/1000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨25, true, (228126298629/500000000000)⟩, ⟨24, true, (152303/312500)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (2,4,5) true (252857319371/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((252857319371/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (328448251837/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((328448251837/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (228126298629/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-228126298629/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (152303/312500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-152303/312500))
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
def rel : Relation := Relation.plucker ⟨2,0,4,5,6⟩
def clause : Clause := [[(-1,[24, 256]), (-1,[25, 246]), (1,[26, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

def clauses : List Clause := [C0.clause, C1.clause]
theorem clauses_hold (_p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [1, 5, 4], ⟨26, false, (142449/1000000)⟩⟩, ⟨.polynomial 1, [8, 3, 7, 4, 1], ⟨26, true, (17353/100000)⟩⟩]
def state0 : List Endpoint := [⟨26, true, (17353/100000)⟩, ⟨26, false, (142449/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hBEP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  exact false_of_endpoints (index := areaIndex (0,2,6))
    (l := 0) (u := 1) (low := (17353/100000)) (high := (142449/1000000))
    hstate0 (by decide +kernel) (by decide +kernel) (by norm_num)

end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : False := by
  have hbox := Stage0.phaseOne_box p hc hEHQ hAFP hAFQ hACP hBEP
  exact Stage1.excluded p hc hbox hEHQ hAFP hAFQ hACP hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmmmp
