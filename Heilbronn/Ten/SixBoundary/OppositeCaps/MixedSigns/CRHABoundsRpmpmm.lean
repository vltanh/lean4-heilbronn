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

/-! The scalar contradiction of the HA/CR route BoundsRpmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.BoundsRpmpmm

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

namespace Stage0

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (7,9,8) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (7,5,8) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (5,7,2) false, Bracket.fact (5,7,0) false, Bracket.fact (6,4,2) false, Bracket.fact (6,4,0) false, Bracket.fact (6,8,5) true, Bracket.fact (4,6,1) false, Bracket.fact (7,2,1) false, Bracket.fact (1,7,4) true, Bracket.fact (3,6,5) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,7,8) false, Bracket.fact (2,4,7) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (0,7,8) false :: Bracket.fact (2,4,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) false hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (1,7,4) true) :: (Bracket.fact (3,6,5) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨5, .hull 5, .central false, .hull 3, false, false⟩, ⟨4, .central true, .hull 3, .hull 4, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (7,5,8) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (5,7,2) false) :: (Bracket.fact (5,7,0) false) :: (Bracket.fact (6,4,2) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .hull 5, .central true, .hull 4, false, false⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .central true, .hull 2, .hull 4, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩]) ht8 (by rfl)
  let tb21 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,8) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: tb16
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
  exact ht21

def seeds : List Endpoint := [⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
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
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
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
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (105001787101/607420000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-105001787101/607420000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,1,8⟩
def clause : Clause := [[(-1,[23, 18]), (-1,[12, 38]), (1,[28, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,1,6,8,9⟩
def clause : Clause := [[(1,[16, 89]), (-1,[18, 69]), (-1,[19, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(1,[234, 147]), (-1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(1,[13, 156]), (-1,[15, 136]), (-1,[16, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,3,6,8⟩
def clause : Clause := [[(1,[13, 168]), (-1,[16, 138]), (-1,[18, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨6,0,3,1,8⟩
def clause : Clause := [[(1,[36, 168]), (-1,[16, 368]), (-1,[68, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨6,0,1,7,8⟩
def clause : Clause := [[(-1,[16, 678]), (1,[67, 168]), (-1,[68, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,4,5,1⟩
def clause : Clause := [[(-1,[48, 158]), (1,[58, 148]), (-1,[18, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,1,6,7⟩
def clause : Clause := [[(-1,[18, 678]), (1,[68, 178]), (-1,[78, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(1,[68, 789]), (-1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 9 3 4 1 6
def clause : Clause := [[(-1,[134, 69]), (1,[146, 39]), (-1,[136, 49]), (-1,[346, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (1,[469, 13]), (-1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 7 0 2 1 8
def clause : Clause := [[(-1,[12, 478]), (1,[128, 47]), (-1,[18, 247]), (-1,[28, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (-1,[158, 47]), (-1,[18, 457]), (1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 1 8 0 2 4 7
def clause : Clause := [[(-1,[24, 178]), (-1,[247, 18]), (1,[47, 128]), (-1,[27, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (-1,[78]), (1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.supportPent (8,3,2,0,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def terms : SignedPoly := earSupportTerms (8,4,5,1,0) true (1399489/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [[(1,[18]), (-1,[17]), (-1,[178]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,6,8) 7
def clause : Clause := [[(1,[68]), (-1,[67]), (-1,[678]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨0,3,1,6,8⟩
def clause : Clause := [[(-1,[13, 68]), (1,[36, 18]), (-1,[38, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨1,0,6,7,8⟩
def clause : Clause := [[(-1,[16, 178]), (1,[17, 168]), (-1,[18, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨8,0,5,1,7⟩
def clause : Clause := [[(-1,[58, 178]), (1,[18, 578]), (-1,[78, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 5 6 0 4 1 8
def clause : Clause := [[(1,[14, 568]), (-1,[148, 56]), (-1,[18, 456]), (-1,[48, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 1 6 0 5 8 9
def clause : Clause := [[(-1,[58, 169]), (-1,[589, 16]), (1,[89, 156]), (-1,[59, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (1,[68, 578]), (-1,[78, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 3 7 0 2 1 8
def clause : Clause := [[(-1,[12, 378]), (1,[128, 37]), (-1,[18, 237]), (-1,[28, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (8,4,5,6,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C52

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,6) false (by decide +kernel) (by decide +kernel),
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
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    signed_clause hs C51.terms (by simpa [C51.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,6,0) true (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 56, 54], ⟨156, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [7, 55, 19], ⟨68, false, (566989/1000000)⟩⟩, ⟨.polynomial 1, [8, 56, 53], ⟨168, false, (380989/1000000)⟩⟩, ⟨.polynomial 2, [72, 56, 69, 65, 17], ⟨28, true, (110897/1000000)⟩⟩, ⟨.polynomial 3, [57, 54, 56, 55, 9], ⟨16, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [50, 43, 49, 45, 9], ⟨147, true, (11961/100000)⟩⟩, ⟨.polynomial 5, [63, 41, 1, 42, 20], ⟨156, true, (105703/1000000)⟩⟩, ⟨.polynomial 6, [2, 40, 60, 42, 21], ⟨168, true, (28287/200000)⟩⟩]
def state0 : List Endpoint := [⟨168, true, (28287/200000)⟩, ⟨156, true, (105703/1000000)⟩, ⟨147, true, (11961/100000)⟩, ⟨16, true, (103239/1000000)⟩, ⟨28, true, (110897/1000000)⟩, ⟨168, false, (380989/1000000)⟩, ⟨68, false, (566989/1000000)⟩, ⟨156, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [61, 30, 60, 31, 16], ⟨189, true, (122151/1000000)⟩⟩, ⟨.polynomial 8, [45, 26, 44, 31, 8], ⟨139, true, (1269/12500)⟩⟩, ⟨.polynomial 9, [5, 41, 61, 45, 7], ⟨36, true, (71853/500000)⟩⟩, ⟨.polynomial 10, [6, 27, 62, 30, 8], ⟨67, true, (18661/200000)⟩⟩, ⟨.polynomial 11, [71, 35, 65, 39, 19], ⟨148, true, (128661/1000000)⟩⟩, ⟨.polynomial 12, [72, 33, 61, 40, 20], ⟨489, true, (103239/1000000)⟩⟩, ⟨.polynomial 13, [67, 30, 63, 6, 12], ⟨178, true, (137031/1000000)⟩⟩, ⟨.polynomial 14, [66, 6, 63, 7, 21], ⟨689, true, (35123/200000)⟩⟩]
def state1 : List Endpoint := [⟨689, true, (35123/200000)⟩, ⟨178, true, (137031/1000000)⟩, ⟨489, true, (103239/1000000)⟩, ⟨148, true, (128661/1000000)⟩, ⟨67, true, (18661/200000)⟩, ⟨36, true, (71853/500000)⟩, ⟨139, true, (1269/12500)⟩, ⟨189, true, (122151/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [65, 0, 64, 32, 14], ⟨789, true, (71319/500000)⟩⟩, ⟨.polynomial 16, [72, 3, 65, 43, 26], ⟨589, true, (55607/500000)⟩⟩, ⟨.polynomial 17, [58, 68, 53, 76, 57, 70, 30], ⟨146, true, (54427/500000)⟩⟩, ⟨.polynomial 18, [79, 9, 69, 59, 77, 54, 33], ⟨469, true, (7089/62500)⟩⟩, ⟨.polynomial 19, [76, 10, 70, 56, 75, 55, 34], ⟨569, true, (7089/62500)⟩⟩, ⟨.polynomial 20, [87, 45, 74, 65, 17, 15, 23], ⟨47, true, (20601/200000)⟩⟩, ⟨.polynomial 21, [79, 46, 45, 0, 75, 50, 29], ⟨147, true, (61777/500000)⟩⟩, ⟨.polynomial 22, [91, 8, 67, 76, 87, 10, 25], ⟨47, true, (14673/125000)⟩⟩]
def state2 : List Endpoint := [⟨47, true, (14673/125000)⟩, ⟨147, true, (61777/500000)⟩, ⟨47, true, (20601/200000)⟩, ⟨569, true, (7089/62500)⟩, ⟨469, true, (7089/62500)⟩, ⟨146, true, (54427/500000)⟩, ⟨589, true, (55607/500000)⟩, ⟨789, true, (71319/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [13, 19, 59], ⟨13, true, (67989/200000)⟩⟩, ⟨.polynomial 24, [85, 20, 6], ⟨14, true, (305093/1000000)⟩⟩, ⟨.polynomial 25, [86, 76, 6], ⟨49, true, (9357/31250)⟩⟩, ⟨.polynomial 26, [3, 76, 51], ⟨48, true, (37923/125000)⟩⟩, ⟨.polynomial 27, [84, 23, 21], ⟨15, true, (150971/500000)⟩⟩, ⟨.polynomial 28, [85, 79, 8], ⟨59, true, (9357/31250)⟩⟩, ⟨.polynomial 29, [25, 36, 22], ⟨68, false, (101663/200000)⟩⟩, ⟨.polynomial 30, [37, 80, 16], ⟨17, false, (261479/500000)⟩⟩]
def state3 : List Endpoint := [⟨17, false, (261479/500000)⟩, ⟨68, false, (101663/200000)⟩, ⟨59, true, (9357/31250)⟩, ⟨15, true, (150971/500000)⟩, ⟨48, true, (37923/125000)⟩, ⟨49, true, (9357/31250)⟩, ⟨14, true, (305093/1000000)⟩, ⟨13, true, (67989/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [20, 81, 48], ⟨68, true, (55861/200000)⟩⟩, ⟨.polynomial 32, [64, 2], ⟨38, true, (8773/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, true⟩, [48, 69, 29, 23, 49, 35], ⟨346, false, (91769/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,8, true⟩, [49, 70, 30, 24, 48, 35], ⟨368, false, (70743/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [50, 71, 31, 25, 97, 77, 65], ⟨456, true, (64371/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [51, 72, 32, 26, 11, 77], ⟨146, true, (5469/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [52, 73, 33, 27, 9, 74], ⟨156, true, (13617/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [49, 63, 88, 15, 108, 86, 85], ⟨237, true, (28993/250000)⟩⟩]
def state4 : List Endpoint := [⟨237, true, (28993/250000)⟩, ⟨156, true, (13617/125000)⟩, ⟨146, true, (5469/50000)⟩, ⟨456, true, (64371/500000)⟩, ⟨368, false, (70743/125000)⟩, ⟨346, false, (91769/125000)⟩, ⟨38, true, (8773/62500)⟩, ⟨68, true, (55861/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨237, true, (28993/250000)⟩, ⟨156, true, (13617/125000)⟩, ⟨146, true, (5469/50000)⟩, ⟨456, true, (64371/500000)⟩, ⟨368, false, (70743/125000)⟩, ⟨346, false, (91769/125000)⟩, ⟨38, true, (8773/62500)⟩, ⟨68, true, (55861/200000)⟩, ⟨17, false, (261479/500000)⟩, ⟨59, true, (9357/31250)⟩, ⟨48, true, (37923/125000)⟩, ⟨49, true, (9357/31250)⟩, ⟨13, true, (67989/200000)⟩, ⟨47, true, (14673/125000)⟩, ⟨147, true, (61777/500000)⟩, ⟨589, true, (55607/500000)⟩, ⟨789, true, (71319/500000)⟩, ⟨178, true, (137031/1000000)⟩, ⟨489, true, (103239/1000000)⟩, ⟨148, true, (128661/1000000)⟩, ⟨67, true, (18661/200000)⟩, ⟨189, true, (122151/1000000)⟩, ⟨16, true, (103239/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨278, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 15, 16, 17, 22, 23, 25, 26, 27, 28, 31, 35, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 80, 82, 83, 84, 86, 88, 89, 90, 92, 93, 96, 100, 101, 103, 105, 106, 107, 108, 109] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [31, 1, 22, 69, 13, 49, 14], ⟨467, true, (10133/100000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [9, 42, 21, 23, 69, 18], ⟨168, true, (37617/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [10, 43, 22, 24, 66, 23, 18], ⟨689, true, (227889/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,3, false⟩, [32, 1, 10, 25, 15, 9], ⟨36, true, (7267/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [33, 2, 11, 26, 33], ⟨68, false, (249641/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [34, 3, 12, 27, 16, 51, 23], ⟨469, true, (135653/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,9, false⟩, [35, 4, 13, 28, 15, 49, 21], ⟨569, true, (68373/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,5, false⟩, [2, 46, 72, 27, 78, 10, 55], ⟨457, true, (56131/500000)⟩⟩]
def state5 : List Endpoint := [⟨457, true, (56131/500000)⟩, ⟨569, true, (68373/500000)⟩, ⟨469, true, (135653/1000000)⟩, ⟨68, false, (249641/500000)⟩, ⟨36, true, (7267/50000)⟩, ⟨689, true, (227889/1000000)⟩, ⟨168, true, (37617/250000)⟩, ⟨467, true, (10133/100000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,6), 7, 4,9, false⟩, [3, 47, 73, 28, 19, 2, 26], ⟨479, true, (145819/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 5,9, false⟩, [4, 48, 74, 29, 18, 2, 24], ⟨579, true, (151027/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [5, 49, 75, 30, 78, 8], ⟨178, true, (9831/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,1, true⟩, [39, 8, 77, 18, 79, 78], ⟨16, true, (12909/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [39, 70, 74, 12, 87, 84, 83], ⟨57, true, (39567/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [39, 58, 73, 75, 86, 83, 20], ⟨67, true, (29813/250000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [19, 13, 67, 72, 91, 90, 87], ⟨27, true, (25393/250000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 4,1, false⟩, [19, 54, 66, 68, 74, 17, 34], ⟨147, true, (164317/1000000)⟩⟩]
def state6 : List Endpoint := [⟨147, true, (164317/1000000)⟩, ⟨27, true, (25393/250000)⟩, ⟨67, true, (29813/250000)⟩, ⟨57, true, (39567/200000)⟩, ⟨16, true, (12909/125000)⟩, ⟨178, true, (9831/62500)⟩, ⟨579, true, (151027/1000000)⟩, ⟨479, true, (145819/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 33, [26, 45], ⟨148, true, (140149/1000000)⟩⟩, ⟨.polynomial 34, [13, 5, 72], ⟨13, true, (85403/250000)⟩⟩, ⟨.polynomial 35, [88, 84, 12], ⟨49, true, (321653/1000000)⟩⟩, ⟨.polynomial 0, [88, 7, 20], ⟨15, true, (38151/125000)⟩⟩, ⟨.polynomial 36, [7, 85, 62], ⟨58, true, (76767/200000)⟩⟩, ⟨.polynomial 37, [90, 87, 14], ⟨59, true, (161373/500000)⟩⟩, ⟨.polynomial 1, [51, 10, 20], ⟨68, false, (499249/1000000)⟩⟩, ⟨.polynomial 38, [52, 88, 12], ⟨17, false, (502693/1000000)⟩⟩]
def state7 : List Endpoint := [⟨17, false, (502693/1000000)⟩, ⟨68, false, (499249/1000000)⟩, ⟨59, true, (161373/500000)⟩, ⟨58, true, (76767/200000)⟩, ⟨15, true, (38151/125000)⟩, ⟨49, true, (321653/1000000)⟩, ⟨13, true, (85403/250000)⟩, ⟨148, true, (140149/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 39, [10, 89, 63], ⟨68, true, (76313/250000)⟩⟩, ⟨.polynomial 40, [25, 87, 83], ⟨234, true, (75493/250000)⟩⟩, ⟨.polynomial 41, [84, 79, 25], ⟨346, true, (28733/100000)⟩⟩, ⟨.polynomial 42, [9, 2, 33, 15, 56], ⟨36, true, (19717/125000)⟩⟩, ⟨.polynomial 3, [96, 94, 95, 3, 56], ⟨16, true, (4241/40000)⟩⟩, ⟨.polynomial 5, [9, 84, 0, 85, 66], ⟨156, true, (27797/250000)⟩⟩, ⟨.polynomial 43, [1, 19, 98, 71, 6], ⟨168, true, (5049/31250)⟩⟩, ⟨.polynomial 12, [41, 46, 95, 79, 61], ⟨489, true, (112131/1000000)⟩⟩]
def state8 : List Endpoint := [⟨489, true, (112131/1000000)⟩, ⟨168, true, (5049/31250)⟩, ⟨156, true, (27797/250000)⟩, ⟨16, true, (4241/40000)⟩, ⟨36, true, (19717/125000)⟩, ⟨346, true, (28733/100000)⟩, ⟨234, true, (75493/250000)⟩, ⟨68, true, (76313/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨489, true, (112131/1000000)⟩, ⟨168, true, (5049/31250)⟩, ⟨156, true, (27797/250000)⟩, ⟨16, true, (4241/40000)⟩, ⟨36, true, (19717/125000)⟩, ⟨346, true, (28733/100000)⟩, ⟨234, true, (75493/250000)⟩, ⟨68, true, (76313/250000)⟩, ⟨68, false, (499249/1000000)⟩, ⟨59, true, (161373/500000)⟩, ⟨58, true, (76767/200000)⟩, ⟨49, true, (321653/1000000)⟩, ⟨148, true, (140149/1000000)⟩, ⟨147, true, (164317/1000000)⟩, ⟨27, true, (25393/250000)⟩, ⟨67, true, (29813/250000)⟩, ⟨57, true, (39567/200000)⟩, ⟨178, true, (9831/62500)⟩, ⟨579, true, (151027/1000000)⟩, ⟨479, true, (145819/1000000)⟩, ⟨457, true, (56131/500000)⟩, ⟨456, true, (64371/500000)⟩, ⟨48, true, (37923/125000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨278, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 35, 42, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 108, 109] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [10, 17, 62, 42, 28], ⟨578, true, (101531/1000000)⟩⟩, ⟨.polynomial 13, [66, 39, 63, 2, 9], ⟨178, true, (51/320)⟩⟩, ⟨.polynomial 16, [11, 2, 63, 47, 33], ⟨589, true, (60007/500000)⟩⟩, ⟨.polynomial 17, [59, 66, 55, 14, 8, 67, 37], ⟨146, true, (114503/1000000)⟩⟩, ⟨.polynomial 45, [16, 70, 69, 25, 26, 6, 37], ⟨568, true, (45191/250000)⟩⟩, ⟨.polynomial 46, [15, 44, 2, 8, 14, 6, 32], ⟨156, true, (114737/1000000)⟩⟩, ⟨.polynomial 22, [77, 4, 65, 71, 20, 18, 31], ⟨47, true, (62183/500000)⟩⟩, ⟨.polynomial 26, [0, 69, 50], ⟨48, true, (155183/500000)⟩⟩]
def state9 : List Endpoint := [⟨48, true, (155183/500000)⟩, ⟨47, true, (62183/500000)⟩, ⟨156, true, (114737/1000000)⟩, ⟨568, true, (45191/250000)⟩, ⟨146, true, (114503/1000000)⟩, ⟨589, true, (60007/500000)⟩, ⟨178, true, (51/320)⟩, ⟨578, true, (101531/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 47, [24, 70, 7], ⟨58, true, (196183/500000)⟩⟩, ⟨.polynomial 29, [12, 37, 16], ⟨168, false, (21357/62500)⟩⟩, ⟨.polynomial 30, [38, 72, 8], ⟨17, false, (250307/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, true⟩, [47, 63, 14, 15, 48, 35], ⟨346, false, (182613/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,8, true⟩, [48, 64, 15, 16, 47, 35], ⟨368, false, (70379/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [45, 56, 75, 6, 85, 19, 73], ⟨237, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [44, 8, 17, 80, 7, 34, 27], ⟨467, true, (121701/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,9, false⟩, [4, 55, 30, 18, 26, 59, 34], ⟨469, true, (146663/1000000)⟩⟩]
def state10 : List Endpoint := [⟨469, true, (146663/1000000)⟩, ⟨467, true, (121701/1000000)⟩, ⟨237, true, (118809/1000000)⟩, ⟨368, false, (70379/125000)⟩, ⟨346, false, (182613/250000)⟩, ⟨17, false, (250307/500000)⟩, ⟨168, false, (21357/62500)⟩, ⟨58, true, (196183/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [5, 56, 31, 19, 25, 57, 34], ⟨569, true, (147969/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [6, 57, 32, 20, 82, 15], ⟨168, true, (162679/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [46, 0, 25, 21, 46], ⟨68, false, (96857/200000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,5, false⟩, [0, 57, 81, 34, 87, 40, 65], ⟨457, true, (56429/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 5,8, true⟩, [1, 58, 82, 35, 11, 15], ⟨578, true, (110061/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 5,9, false⟩, [2, 59, 83, 36, 30, 4, 18], ⟨579, true, (82157/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [3, 60, 84, 37, 87, 4], ⟨178, true, (5141/31250)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [49, 66, 80, 82, 92, 90, 30], ⟨67, true, (30727/250000)⟩⟩]
def state11 : List Endpoint := [⟨67, true, (30727/250000)⟩, ⟨178, true, (5141/31250)⟩, ⟨579, true, (82157/500000)⟩, ⟨578, true, (110061/1000000)⟩, ⟨457, true, (56429/500000)⟩, ⟨68, false, (96857/200000)⟩, ⟨168, true, (162679/1000000)⟩, ⟨569, true, (147969/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [12, 9, 74, 79, 96, 95, 93], ⟨27, true, (20323/200000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 4,1, false⟩, [12, 63, 73, 75, 81, 21, 37], ⟨147, true, (16993/100000)⟩⟩, ⟨.polynomial 33, [18, 54], ⟨148, true, (1147/8000)⟩⟩, ⟨.polynomial 35, [94, 90, 11], ⟨49, true, (332663/1000000)⟩⟩, ⟨.polynomial 36, [44, 90, 7], ⟨58, true, (6264/15625)⟩⟩, ⟨.polynomial 37, [95, 92, 12], ⟨59, true, (333969/1000000)⟩⟩, ⟨.polynomial 38, [58, 92, 7], ⟨17, false, (495477/1000000)⟩⟩, ⟨.polynomial 39, [7, 93, 69], ⟨68, true, (77227/250000)⟩⟩]
def state12 : List Endpoint := [⟨68, true, (77227/250000)⟩, ⟨17, false, (495477/1000000)⟩, ⟨59, true, (333969/1000000)⟩, ⟨58, true, (6264/15625)⟩, ⟨49, true, (332663/1000000)⟩, ⟨148, true, (1147/8000)⟩, ⟨147, true, (16993/100000)⟩, ⟨27, true, (20323/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨68, true, (77227/250000)⟩, ⟨17, false, (495477/1000000)⟩, ⟨59, true, (333969/1000000)⟩, ⟨58, true, (6264/15625)⟩, ⟨49, true, (332663/1000000)⟩, ⟨148, true, (1147/8000)⟩, ⟨147, true, (16993/100000)⟩, ⟨27, true, (20323/200000)⟩, ⟨67, true, (30727/250000)⟩, ⟨178, true, (5141/31250)⟩, ⟨579, true, (82157/500000)⟩, ⟨457, true, (56429/500000)⟩, ⟨68, false, (96857/200000)⟩, ⟨467, true, (121701/1000000)⟩, ⟨237, true, (118809/1000000)⟩, ⟨168, false, (21357/62500)⟩, ⟨48, true, (155183/500000)⟩, ⟨156, true, (114737/1000000)⟩, ⟨568, true, (45191/250000)⟩, ⟨589, true, (60007/500000)⟩, ⟨57, true, (39567/200000)⟩, ⟨456, true, (64371/500000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨278, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 17, 18, 22, 24, 26, 27, 29, 48, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 40, [14, 56, 52], ⟨234, true, (304809/1000000)⟩⟩, ⟨.polynomial 41, [53, 48, 14], ⟨346, true, (307701/1000000)⟩⟩, ⟨.polynomial 3, [64, 62, 63, 2, 28], ⟨16, true, (106413/1000000)⟩⟩, ⟨.polynomial 43, [0, 12, 65, 42, 4], ⟨168, true, (82797/500000)⟩⟩, ⟨.polynomial 9, [1, 50, 4, 53, 19], ⟨36, true, (34191/200000)⟩⟩, ⟨.polynomial 12, [21, 24, 63, 48, 33], ⟨489, true, (116133/1000000)⟩⟩, ⟨.polynomial 48, [9, 43, 65, 24, 18], ⟨578, true, (111699/1000000)⟩⟩, ⟨.polynomial 13, [69, 44, 66, 3, 19], ⟨178, true, (10317/62500)⟩⟩]
def state13 : List Endpoint := [⟨178, true, (10317/62500)⟩, ⟨578, true, (111699/1000000)⟩, ⟨489, true, (116133/1000000)⟩, ⟨36, true, (34191/200000)⟩, ⟨168, true, (82797/500000)⟩, ⟨16, true, (106413/1000000)⟩, ⟨346, true, (307701/1000000)⟩, ⟨234, true, (304809/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 16, [10, 2, 66, 50, 38], ⟨589, true, (61553/500000)⟩⟩, ⟨.polynomial 17, [62, 69, 58, 13, 7, 70, 42], ⟨146, true, (5899/50000)⟩⟩, ⟨.polynomial 45, [15, 73, 72, 31, 26, 27, 42], ⟨568, true, (22957/125000)⟩⟩, ⟨.polynomial 46, [14, 49, 2, 8, 13, 7, 37], ⟨156, true, (60289/500000)⟩⟩, ⟨.polynomial 22, [80, 4, 68, 74, 19, 17, 36], ⟨47, true, (62927/500000)⟩⟩, ⟨.polynomial 23, [8, 10, 62], ⟨13, true, (5787/15625)⟩⟩, ⟨.polynomial 26, [1, 73, 55], ⟨48, true, (155927/500000)⟩⟩, ⟨.polynomial 47, [35, 74, 8], ⟨58, true, (201267/500000)⟩⟩]
def state14 : List Endpoint := [⟨58, true, (201267/500000)⟩, ⟨48, true, (155927/500000)⟩, ⟨13, true, (5787/15625)⟩, ⟨47, true, (62927/500000)⟩, ⟨156, true, (60289/500000)⟩, ⟨568, true, (22957/125000)⟩, ⟨146, true, (5899/50000)⟩, ⟨589, true, (61553/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 29, [13, 43, 12], ⟨68, false, (240491/500000)⟩⟩, ⟨.polynomial 30, [44, 76, 9], ⟨17, false, (494917/1000000)⟩⟩, ⟨.polynomial 32, [64, 1], ⟨38, true, (147823/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, true⟩, [54, 68, 16, 14, 55, 42], ⟨346, false, (729937/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,8, true⟩, [55, 69, 17, 15, 54, 42], ⟨368, false, (281313/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [52, 62, 80, 8, 90, 20, 78], ⟨237, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [51, 10, 19, 85, 9, 33, 28], ⟨467, true, (61637/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [5, 62, 31, 20, 25, 63, 33], ⟨569, true, (153613/1000000)⟩⟩]
def state15 : List Endpoint := [⟨569, true, (153613/1000000)⟩, ⟨467, true, (61637/500000)⟩, ⟨237, true, (2979/25000)⟩, ⟨368, false, (281313/500000)⟩, ⟨346, false, (729937/1000000)⟩, ⟨38, true, (147823/1000000)⟩, ⟨17, false, (494917/1000000)⟩, ⟨68, false, (240491/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [6, 63, 32, 21, 86, 16], ⟨168, true, (82951/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,3, false⟩, [52, 0, 25, 22, 11, 6], ⟨36, true, (172831/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [53, 1, 26, 23, 53], ⟨68, false, (240337/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,5, false⟩, [0, 64, 86, 35, 92, 48, 70], ⟨457, true, (7063/62500)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 5,8, true⟩, [1, 65, 87, 36, 12, 17], ⟨578, true, (22683/200000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 5,9, false⟩, [2, 66, 88, 37, 31, 5, 20], ⟨579, true, (33961/200000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [3, 67, 89, 38, 92, 5], ⟨178, true, (41593/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [56, 72, 85, 87, 97, 95, 31], ⟨67, true, (123423/1000000)⟩⟩]
def state16 : List Endpoint := [⟨67, true, (123423/1000000)⟩, ⟨178, true, (41593/250000)⟩, ⟨579, true, (33961/200000)⟩, ⟨578, true, (22683/200000)⟩, ⟨457, true, (7063/62500)⟩, ⟨68, false, (240337/500000)⟩, ⟨36, true, (172831/1000000)⟩, ⟨168, true, (82951/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨67, true, (123423/1000000)⟩, ⟨178, true, (41593/250000)⟩, ⟨579, true, (33961/200000)⟩, ⟨578, true, (22683/200000)⟩, ⟨457, true, (7063/62500)⟩, ⟨68, false, (240337/500000)⟩, ⟨36, true, (172831/1000000)⟩, ⟨569, true, (153613/1000000)⟩, ⟨467, true, (61637/500000)⟩, ⟨237, true, (2979/25000)⟩, ⟨368, false, (281313/500000)⟩, ⟨346, false, (729937/1000000)⟩, ⟨38, true, (147823/1000000)⟩, ⟨48, true, (155927/500000)⟩, ⟨156, true, (60289/500000)⟩, ⟨568, true, (22957/125000)⟩, ⟨146, true, (5899/50000)⟩, ⟨589, true, (61553/500000)⟩, ⟨16, true, (106413/1000000)⟩, ⟨148, true, (1147/8000)⟩, ⟨57, true, (39567/200000)⟩, ⟨456, true, (64371/500000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨278, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 17, 20, 21, 22, 23, 29, 37, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [11, 8, 44, 49, 65, 64, 62], ⟨27, true, (101621/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 4,1, false⟩, [11, 35, 43, 45, 51, 17, 20], ⟨147, true, (17283/100000)⟩⟩, ⟨.polynomial 33, [15, 28], ⟨148, true, (72031/500000)⟩⟩, ⟨.polynomial 34, [9, 21, 49], ⟨13, true, (93061/250000)⟩⟩, ⟨.polynomial 36, [24, 60, 7], ⟨58, true, (1617/4000)⟩⟩, ⟨.polynomial 37, [65, 62, 12], ⟨59, true, (339613/1000000)⟩⟩, ⟨.polynomial 38, [32, 62, 7], ⟨17, false, (493617/1000000)⟩⟩, ⟨.polynomial 39, [7, 63, 41], ⟨68, true, (309423/1000000)⟩⟩]
def state17 : List Endpoint := [⟨68, true, (309423/1000000)⟩, ⟨17, false, (493617/1000000)⟩, ⟨59, true, (339613/1000000)⟩, ⟨58, true, (1617/4000)⟩, ⟨13, true, (93061/250000)⟩, ⟨148, true, (72031/500000)⟩, ⟨147, true, (17283/100000)⟩, ⟨27, true, (101621/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 40, [17, 61, 57], ⟨234, true, (7629/25000)⟩⟩, ⟨.polynomial 42, [5, 1, 21, 27, 35], ⟨36, true, (34771/200000)⟩⟩, ⟨.polynomial 3, [69, 67, 68, 2, 35], ⟨16, true, (106467/1000000)⟩⟩, ⟨.polynomial 43, [0, 12, 70, 47, 4], ⟨168, true, (166637/1000000)⟩⟩, ⟨.polynomial 12, [25, 29, 67, 52, 39], ⟨489, true, (117437/1000000)⟩⟩, ⟨.polynomial 48, [8, 47, 69, 28, 18], ⟨578, true, (113747/1000000)⟩⟩, ⟨.polynomial 13, [73, 48, 70, 2, 19], ⟨178, true, (83257/500000)⟩⟩, ⟨.polynomial 16, [9, 2, 70, 54, 44], ⟨589, true, (62207/500000)⟩⟩]
def state18 : List Endpoint := [⟨589, true, (62207/500000)⟩, ⟨178, true, (83257/500000)⟩, ⟨578, true, (113747/1000000)⟩, ⟨489, true, (117437/1000000)⟩, ⟨168, true, (166637/1000000)⟩, ⟨16, true, (106467/1000000)⟩, ⟨36, true, (34771/200000)⟩, ⟨234, true, (7629/25000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 45, [13, 76, 75, 37, 29, 30, 47], ⟨568, true, (186387/1000000)⟩⟩, ⟨.polynomial 46, [12, 52, 1, 6, 11, 5, 42], ⟨156, true, (122571/1000000)⟩⟩, ⟨.polynomial 22, [82, 3, 71, 77, 17, 15, 41], ⟨47, true, (63107/500000)⟩⟩, ⟨.polynomial 23, [9, 8, 65], ⟨13, true, (186661/500000)⟩⟩, ⟨.polynomial 26, [1, 76, 58], ⟨48, true, (156107/500000)⟩⟩, ⟨.polynomial 47, [41, 77, 7], ⟨58, true, (202291/500000)⟩⟩, ⟨.polynomial 29, [11, 48, 10], ⟨68, false, (95977/200000)⟩⟩, ⟨.polynomial 30, [49, 79, 8], ⟨17, false, (19739/40000)⟩⟩]
def state19 : List Endpoint := [⟨17, false, (19739/40000)⟩, ⟨68, false, (95977/200000)⟩, ⟨58, true, (202291/500000)⟩, ⟨48, true, (156107/500000)⟩, ⟨13, true, (186661/500000)⟩, ⟨47, true, (63107/500000)⟩, ⟨156, true, (122571/1000000)⟩, ⟨568, true, (186387/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 32, [67, 1], ⟨38, true, (74061/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, true⟩, [57, 71, 14, 15, 58, 47], ⟨346, false, (145973/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [56, 64, 82, 7, 91, 17, 80], ⟨237, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [55, 9, 16, 87, 8, 31, 25], ⟨467, true, (12389/100000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [4, 64, 28, 17, 22, 65, 30], ⟨569, true, (156047/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [5, 65, 29, 18, 88, 14], ⟨168, true, (41679/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,3, false⟩, [56, 0, 22, 19, 10, 5], ⟨36, true, (174351/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [57, 1, 23, 20, 57], ⟨68, false, (239903/500000)⟩⟩]
def state20 : List Endpoint := [⟨68, false, (239903/500000)⟩, ⟨36, true, (174351/1000000)⟩, ⟨168, true, (41679/250000)⟩, ⟨569, true, (156047/1000000)⟩, ⟨467, true, (12389/100000)⟩, ⟨237, true, (119203/1000000)⟩, ⟨346, false, (145973/200000)⟩, ⟨38, true, (74061/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨68, false, (239903/500000)⟩, ⟨36, true, (174351/1000000)⟩, ⟨168, true, (41679/250000)⟩, ⟨569, true, (156047/1000000)⟩, ⟨467, true, (12389/100000)⟩, ⟨237, true, (119203/1000000)⟩, ⟨346, false, (145973/200000)⟩, ⟨38, true, (74061/500000)⟩, ⟨58, true, (202291/500000)⟩, ⟨48, true, (156107/500000)⟩, ⟨156, true, (122571/1000000)⟩, ⟨568, true, (186387/1000000)⟩, ⟨589, true, (62207/500000)⟩, ⟨16, true, (106467/1000000)⟩, ⟨68, true, (309423/1000000)⟩, ⟨59, true, (339613/1000000)⟩, ⟨67, true, (123423/1000000)⟩, ⟨57, true, (39567/200000)⟩, ⟨456, true, (64371/500000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 14, 15, 16, 21, 24, 26, 32, 52, 53, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,8,6), 7, 5,8, true⟩, [0, 29, 50, 16, 8, 11], ⟨578, true, (57273/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 5,9, false⟩, [1, 30, 51, 17, 16, 4, 13], ⟨579, true, (172257/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [2, 31, 52, 18, 55, 4], ⟨178, true, (166831/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [23, 36, 48, 50, 59, 58, 17], ⟨67, true, (15437/125000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [10, 8, 43, 48, 63, 62, 60], ⟨27, true, (50811/500000)⟩⟩, ⟨.polynomial 33, [14, 27], ⟨148, true, (36057/250000)⟩⟩, ⟨.polynomial 34, [7, 19, 47], ⟨13, true, (186909/500000)⟩⟩, ⟨.polynomial 36, [24, 57, 6], ⟨58, true, (405381/1000000)⟩⟩]
def state21 : List Endpoint := [⟨58, true, (405381/1000000)⟩, ⟨13, true, (186909/500000)⟩, ⟨148, true, (36057/250000)⟩, ⟨27, true, (50811/500000)⟩, ⟨67, true, (15437/125000)⟩, ⟨178, true, (166831/1000000)⟩, ⟨579, true, (172257/1000000)⟩, ⟨578, true, (57273/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 37, [62, 59, 11], ⟨59, true, (342047/1000000)⟩⟩, ⟨.polynomial 38, [31, 59, 6], ⟨17, false, (246579/500000)⟩⟩, ⟨.polynomial 39, [6, 60, 39], ⟨68, true, (38687/125000)⟩⟩, ⟨.polynomial 40, [16, 58, 55], ⟨234, true, (305203/1000000)⟩⟩, ⟨.polynomial 42, [5, 1, 19, 25, 34], ⟨36, true, (174591/1000000)⟩⟩, ⟨.polynomial 3, [66, 64, 65, 2, 34], ⟨16, true, (4259/40000)⟩⟩, ⟨.polynomial 43, [0, 11, 67, 45, 4], ⟨168, true, (83447/500000)⟩⟩, ⟨.polynomial 12, [24, 27, 64, 50, 38], ⟨489, true, (117953/1000000)⟩⟩]
def state22 : List Endpoint := [⟨489, true, (117953/1000000)⟩, ⟨168, true, (83447/500000)⟩, ⟨16, true, (4259/40000)⟩, ⟨36, true, (174591/1000000)⟩, ⟨234, true, (305203/1000000)⟩, ⟨68, true, (38687/125000)⟩, ⟨17, false, (246579/500000)⟩, ⟨59, true, (342047/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 48, [8, 45, 66, 27, 16], ⟨578, true, (114701/1000000)⟩⟩, ⟨.polynomial 13, [70, 46, 67, 2, 17], ⟨178, true, (33373/200000)⟩⟩, ⟨.polynomial 16, [9, 2, 67, 52, 42], ⟨589, true, (24993/200000)⟩⟩, ⟨.polynomial 45, [13, 73, 72, 37, 28, 29, 45], ⟨568, true, (187291/1000000)⟩⟩, ⟨.polynomial 46, [12, 50, 1, 6, 11, 5, 41], ⟨156, true, (61661/500000)⟩⟩, ⟨.polynomial 22, [79, 3, 68, 74, 16, 15, 40], ⟨47, true, (63151/500000)⟩⟩, ⟨.polynomial 23, [9, 8, 63], ⟨13, true, (187033/500000)⟩⟩, ⟨.polynomial 26, [1, 73, 56], ⟨48, true, (156151/500000)⟩⟩]
def state23 : List Endpoint := [⟨48, true, (156151/500000)⟩, ⟨13, true, (187033/500000)⟩, ⟨47, true, (63151/500000)⟩, ⟨156, true, (61661/500000)⟩, ⟨568, true, (187291/1000000)⟩, ⟨589, true, (24993/200000)⟩, ⟨178, true, (33373/200000)⟩, ⟨578, true, (114701/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 47, [41, 74, 7], ⟨58, true, (12673/31250)⟩⟩, ⟨.polynomial 29, [11, 47, 10], ⟨68, false, (23981/50000)⟩⟩, ⟨.polynomial 30, [48, 76, 8], ⟨17, false, (123281/250000)⟩⟩, ⟨.polynomial 32, [65, 1], ⟨38, true, (74097/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [53, 61, 78, 6, 87, 16, 76], ⟨237, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [2, 60, 25, 15, 20, 61, 27], ⟨569, true, (157081/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [3, 61, 26, 16, 83, 12], ⟨168, true, (166913/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,3, false⟩, [53, 0, 20, 17, 8, 3], ⟨36, true, (34941/200000)⟩⟩]
def state24 : List Endpoint := [⟨36, true, (34941/200000)⟩, ⟨168, true, (166913/1000000)⟩, ⟨569, true, (157081/1000000)⟩, ⟨237, true, (14901/125000)⟩, ⟨38, true, (74097/500000)⟩, ⟨17, false, (123281/250000)⟩, ⟨68, false, (23981/50000)⟩, ⟨58, true, (12673/31250)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨36, true, (34941/200000)⟩, ⟨168, true, (166913/1000000)⟩, ⟨569, true, (157081/1000000)⟩, ⟨237, true, (14901/125000)⟩, ⟨38, true, (74097/500000)⟩, ⟨58, true, (12673/31250)⟩, ⟨48, true, (156151/500000)⟩, ⟨156, true, (61661/500000)⟩, ⟨568, true, (187291/1000000)⟩, ⟨589, true, (24993/200000)⟩, ⟨16, true, (4259/40000)⟩, ⟨68, true, (38687/125000)⟩, ⟨59, true, (342047/1000000)⟩, ⟨27, true, (50811/500000)⟩, ⟨67, true, (15437/125000)⟩, ⟨57, true, (39567/200000)⟩, ⟨456, true, (64371/500000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 7, 8, 11, 12, 13, 18, 21, 23, 27, 28, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [20, 1, 11, 10, 20], ⟨68, false, (479601/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 5,8, true⟩, [0, 28, 48, 15, 6, 9], ⟨578, true, (22991/200000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 5,9, false⟩, [1, 29, 49, 16, 14, 4, 11], ⟨579, true, (173287/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [2, 30, 50, 17, 53, 4], ⟨178, true, (8347/50000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [22, 35, 46, 48, 57, 56, 15], ⟨67, true, (61753/500000)⟩⟩, ⟨.polynomial 33, [11, 25], ⟨148, true, (144269/1000000)⟩⟩, ⟨.polynomial 34, [6, 16, 44], ⟨13, true, (18709/50000)⟩⟩, ⟨.polynomial 36, [22, 54, 5], ⟨58, true, (40579/100000)⟩⟩]
def state25 : List Endpoint := [⟨58, true, (40579/100000)⟩, ⟨13, true, (18709/50000)⟩, ⟨148, true, (144269/1000000)⟩, ⟨67, true, (61753/500000)⟩, ⟨178, true, (8347/50000)⟩, ⟨579, true, (173287/1000000)⟩, ⟨578, true, (22991/200000)⟩, ⟨68, false, (479601/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 37, [59, 56, 10], ⟨59, true, (343081/1000000)⟩⟩, ⟨.polynomial 38, [29, 56, 5], ⟨17, false, (493049/1000000)⟩⟩, ⟨.polynomial 39, [5, 57, 37], ⟨68, true, (154753/500000)⟩⟩, ⟨.polynomial 40, [14, 55, 52], ⟨234, true, (38151/125000)⟩⟩, ⟨.polynomial 42, [5, 1, 16, 22, 32], ⟨36, true, (43689/250000)⟩⟩, ⟨.polynomial 3, [63, 61, 62, 2, 32], ⟨16, true, (26619/250000)⟩⟩, ⟨.polynomial 43, [0, 10, 64, 43, 4], ⟨168, true, (33391/200000)⟩⟩, ⟨.polynomial 12, [21, 24, 61, 48, 36], ⟨489, true, (59081/500000)⟩⟩]
def state26 : List Endpoint := [⟨489, true, (59081/500000)⟩, ⟨168, true, (33391/200000)⟩, ⟨16, true, (26619/250000)⟩, ⟨36, true, (43689/250000)⟩, ⟨234, true, (38151/125000)⟩, ⟨68, true, (154753/500000)⟩, ⟨17, false, (493049/1000000)⟩, ⟨59, true, (343081/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 48, [8, 43, 63, 24, 15], ⟨578, true, (23001/200000)⟩⟩, ⟨.polynomial 13, [67, 44, 64, 2, 16], ⟨178, true, (41737/250000)⟩⟩, ⟨.polynomial 16, [9, 2, 64, 50, 40], ⟨589, true, (31299/250000)⟩⟩, ⟨.polynomial 45, [13, 70, 69, 35, 25, 26, 43], ⟨568, true, (93811/500000)⟩⟩, ⟨.polynomial 46, [12, 48, 1, 6, 11, 5, 39], ⟨156, true, (24723/200000)⟩⟩, ⟨.polynomial 22, [76, 3, 65, 71, 34, 15, 38], ⟨47, true, (63161/500000)⟩⟩, ⟨.polynomial 23, [9, 8, 60], ⟨13, true, (46779/125000)⟩⟩, ⟨.polynomial 26, [1, 70, 54], ⟨48, true, (156161/500000)⟩⟩]
def state27 : List Endpoint := [⟨48, true, (156161/500000)⟩, ⟨13, true, (46779/125000)⟩, ⟨47, true, (63161/500000)⟩, ⟨156, true, (24723/200000)⟩, ⟨568, true, (93811/500000)⟩, ⟨589, true, (31299/250000)⟩, ⟨178, true, (41737/250000)⟩, ⟨578, true, (23001/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 47, [39, 71, 7], ⟨58, true, (5073/12500)⟩⟩, ⟨.polynomial 29, [11, 45, 10], ⟨68, false, (239779/500000)⟩⟩, ⟨.polynomial 30, [46, 73, 8], ⟨17, false, (493041/1000000)⟩⟩, ⟨.polynomial 32, [63, 1], ⟨38, true, (148211/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [51, 59, 75, 6, 84, 16, 73], ⟨237, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [2, 58, 24, 15, 20, 59, 26], ⟨569, true, (15751/100000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [3, 59, 25, 16, 80, 12], ⟨168, true, (166959/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,3, false⟩, [51, 0, 20, 17, 8, 3], ⟨36, true, (8739/50000)⟩⟩]
def state28 : List Endpoint := [⟨36, true, (8739/50000)⟩, ⟨168, true, (166959/1000000)⟩, ⟨569, true, (15751/100000)⟩, ⟨237, true, (119209/1000000)⟩, ⟨38, true, (148211/1000000)⟩, ⟨17, false, (493041/1000000)⟩, ⟨68, false, (239779/500000)⟩, ⟨58, true, (5073/12500)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨36, true, (8739/50000)⟩, ⟨168, true, (166959/1000000)⟩, ⟨569, true, (15751/100000)⟩, ⟨237, true, (119209/1000000)⟩, ⟨38, true, (148211/1000000)⟩, ⟨58, true, (5073/12500)⟩, ⟨48, true, (156161/500000)⟩, ⟨156, true, (24723/200000)⟩, ⟨568, true, (93811/500000)⟩, ⟨589, true, (31299/250000)⟩, ⟨16, true, (26619/250000)⟩, ⟨68, true, (154753/500000)⟩, ⟨59, true, (343081/1000000)⟩, ⟨67, true, (61753/500000)⟩, ⟨27, true, (50811/500000)⟩, ⟨57, true, (39567/200000)⟩, ⟨456, true, (64371/500000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 7, 8, 11, 12, 13, 18, 21, 23, 27, 45, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [20, 1, 11, 10, 20], ⟨68, false, (239777/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 5,8, true⟩, [0, 27, 47, 14, 6, 9], ⟨578, true, (11509/100000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 5,9, false⟩, [1, 28, 48, 15, 14, 4, 11], ⟨579, true, (173717/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [2, 29, 49, 16, 51, 4], ⟨178, true, (33393/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [22, 34, 45, 47, 55, 54, 15], ⟨67, true, (30877/250000)⟩⟩, ⟨.polynomial 33, [11, 25], ⟨148, true, (72139/500000)⟩⟩, ⟨.polynomial 34, [6, 16, 43], ⟨13, true, (23391/62500)⟩⟩, ⟨.polynomial 36, [22, 53, 5], ⟨58, true, (16237/40000)⟩⟩]
def state29 : List Endpoint := [⟨58, true, (16237/40000)⟩, ⟨13, true, (23391/62500)⟩, ⟨148, true, (72139/500000)⟩, ⟨67, true, (30877/250000)⟩, ⟨178, true, (33393/200000)⟩, ⟨579, true, (173717/1000000)⟩, ⟨578, true, (11509/100000)⟩, ⟨68, false, (239777/500000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 37, [57, 55, 10], ⟨59, true, (34351/100000)⟩⟩, ⟨.polynomial 49, [19, 4, 37], ⟨17, true, (40373/125000)⟩⟩, ⟨.polynomial 38, [30, 56, 6], ⟨17, false, (15407/31250)⟩⟩, ⟨.polynomial 39, [6, 57, 37], ⟨68, true, (77377/250000)⟩⟩, ⟨.polynomial 40, [15, 55, 52], ⟨234, true, (305209/1000000)⟩⟩, ⟨.polynomial 2, [67, 61, 65, 17, 37], ⟨28, true, (118677/1000000)⟩⟩, ⟨.polynomial 42, [7, 2, 18, 24, 34], ⟨36, true, (174791/1000000)⟩⟩, ⟨.polynomial 43, [25, 11, 63, 43, 4], ⟨168, true, (166969/1000000)⟩⟩]
def state30 : List Endpoint := [⟨168, true, (166969/1000000)⟩, ⟨36, true, (174791/1000000)⟩, ⟨28, true, (118677/1000000)⟩, ⟨234, true, (305209/1000000)⟩, ⟨68, true, (77377/250000)⟩, ⟨17, false, (15407/31250)⟩, ⟨17, true, (40373/125000)⟩, ⟨59, true, (34351/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 12, [22, 25, 61, 48, 37], ⟨489, true, (118247/1000000)⟩⟩, ⟨.polynomial 48, [9, 43, 63, 25, 16], ⟨578, true, (57553/500000)⟩⟩, ⟨.polynomial 13, [66, 44, 64, 2, 17], ⟨178, true, (166967/1000000)⟩⟩, ⟨.polynomial 16, [10, 2, 64, 50, 41], ⟨589, true, (125291/1000000)⟩⟩, ⟨.polynomial 50, [72, 54, 68, 23, 6, 56, 37], ⟨37, true, (61011/500000)⟩⟩, ⟨.polynomial 45, [15, 70, 69, 37, 27, 28, 44], ⟨568, true, (46937/250000)⟩⟩, ⟨.polynomial 46, [14, 49, 2, 32, 13, 6, 41], ⟨156, true, (7733/62500)⟩⟩, ⟨.polynomial 22, [76, 4, 66, 71, 37, 17, 40], ⟨47, true, (126327/1000000)⟩⟩]
def state31 : List Endpoint := [⟨47, true, (126327/1000000)⟩, ⟨156, true, (7733/62500)⟩, ⟨568, true, (46937/250000)⟩, ⟨37, true, (61011/500000)⟩, ⟨589, true, (125291/1000000)⟩, ⟨178, true, (166967/1000000)⟩, ⟨578, true, (57553/500000)⟩, ⟨489, true, (118247/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 23, [9, 34, 61], ⟨13, true, (374267/1000000)⟩⟩, ⟨.polynomial 26, [1, 71, 55], ⟨48, true, (312327/1000000)⟩⟩, ⟨.polynomial 47, [41, 72, 8], ⟨58, true, (405941/1000000)⟩⟩, ⟨.polynomial 29, [37, 47, 11], ⟨68, false, (59943/125000)⟩⟩, ⟨.polynomial 30, [48, 74, 9], ⟨17, false, (246511/500000)⟩⟩, ⟨.polynomial 32, [64, 1], ⟨38, true, (29643/200000)⟩⟩, ⟨.polynomial 51, [17], ⟨123, true, (305209/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [2, 59, 26, 41, 22, 60, 28], ⟨569, true, (78843/500000)⟩⟩]
def state32 : List Endpoint := [⟨569, true, (78843/500000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨38, true, (29643/200000)⟩, ⟨17, false, (246511/500000)⟩, ⟨68, false, (59943/125000)⟩, ⟨58, true, (405941/1000000)⟩, ⟨48, true, (312327/1000000)⟩, ⟨13, true, (374267/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨569, true, (78843/500000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨38, true, (29643/200000)⟩, ⟨17, false, (246511/500000)⟩, ⟨58, true, (405941/1000000)⟩, ⟨48, true, (312327/1000000)⟩, ⟨13, true, (374267/1000000)⟩, ⟨156, true, (7733/62500)⟩, ⟨568, true, (46937/250000)⟩, ⟨37, true, (61011/500000)⟩, ⟨589, true, (125291/1000000)⟩, ⟨178, true, (166967/1000000)⟩, ⟨234, true, (305209/1000000)⟩, ⟨68, true, (77377/250000)⟩, ⟨17, true, (40373/125000)⟩, ⟨59, true, (34351/100000)⟩, ⟨67, true, (30877/250000)⟩, ⟨237, true, (119209/1000000)⟩, ⟨16, true, (26619/250000)⟩, ⟨27, true, (50811/500000)⟩, ⟨57, true, (39567/200000)⟩, ⟨456, true, (64371/500000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 19, 20, 22, 23, 27, 35, 42, 46, 47, 48, 49, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 85, 86] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [3, 31, 16, 18, 48, 11], ⟨168, true, (16697/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,3, false⟩, [25, 0, 14, 19, 7, 3], ⟨36, true, (43699/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [26, 1, 15, 20, 26], ⟨68, false, (479543/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [27, 2, 16, 21, 54, 4, 47], ⟨236, true, (90113/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 5,8, true⟩, [1, 33, 50, 20, 8, 12], ⟨578, true, (1799/15625)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 5,9, false⟩, [2, 34, 51, 21, 20, 5, 15], ⟨579, true, (173893/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [3, 35, 52, 22, 54, 5], ⟨178, true, (166971/1000000)⟩⟩, ⟨.polynomial 33, [12, 31], ⟨148, true, (144281/1000000)⟩⟩]
def state33 : List Endpoint := [⟨148, true, (144281/1000000)⟩, ⟨178, true, (166971/1000000)⟩, ⟨579, true, (173893/1000000)⟩, ⟨578, true, (1799/15625)⟩, ⟨236, true, (90113/500000)⟩, ⟨68, false, (479543/1000000)⟩, ⟨36, true, (43699/250000)⟩, ⟨168, true, (16697/100000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 34, [6, 26, 46], ⟨13, true, (5848/15625)⟩⟩, ⟨.polynomial 36, [29, 55, 4], ⟨58, true, (405971/1000000)⟩⟩, ⟨.polynomial 37, [59, 57, 10], ⟨59, true, (171843/500000)⟩⟩, ⟨.polynomial 38, [35, 57, 4], ⟨17, false, (246509/500000)⟩⟩, ⟨.polynomial 42, [3, 25, 14, 30, 36], ⟨36, true, (87399/500000)⟩⟩, ⟨.polynomial 43, [31, 6, 61, 44, 1], ⟨168, true, (41743/250000)⟩⟩, ⟨.polynomial 12, [19, 24, 59, 49, 39], ⟨489, true, (59141/500000)⟩⟩, ⟨.polynomial 48, [5, 44, 61, 23, 12], ⟨578, true, (57571/500000)⟩⟩]
def state34 : List Endpoint := [⟨578, true, (57571/500000)⟩, ⟨489, true, (59141/500000)⟩, ⟨168, true, (41743/250000)⟩, ⟨36, true, (87399/500000)⟩, ⟨17, false, (246509/500000)⟩, ⟨59, true, (171843/500000)⟩, ⟨58, true, (405971/1000000)⟩, ⟨13, true, (5848/15625)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 13, [64, 45, 62, 2, 13], ⟨178, true, (41743/250000)⟩⟩, ⟨.polynomial 16, [6, 2, 62, 51, 43], ⟨589, true, (12533/100000)⟩⟩, ⟨.polynomial 45, [10, 67, 66, 39, 23, 25, 45], ⟨568, true, (46949/250000)⟩⟩, ⟨.polynomial 46, [9, 49, 1, 37, 8, 5, 42], ⟨156, true, (30943/250000)⟩⟩, ⟨.polynomial 22, [70, 3, 63, 68, 39, 12, 42], ⟨47, true, (15791/125000)⟩⟩, ⟨.polynomial 23, [8, 39, 59], ⟨13, true, (187137/500000)⟩⟩, ⟨.polynomial 26, [1, 68, 55], ⟨48, true, (39041/125000)⟩⟩, ⟨.polynomial 47, [43, 69, 7], ⟨58, true, (405977/1000000)⟩⟩]
def state35 : List Endpoint := [⟨58, true, (405977/1000000)⟩, ⟨48, true, (39041/125000)⟩, ⟨13, true, (187137/500000)⟩, ⟨47, true, (15791/125000)⟩, ⟨156, true, (30943/250000)⟩, ⟨568, true, (46949/250000)⟩, ⟨589, true, (12533/100000)⟩, ⟨178, true, (41743/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 29, [48, 37, 10], ⟨16, false, (276509/1000000)⟩⟩, ⟨.polynomial 29, [43, 49, 11], ⟨68, false, (479541/1000000)⟩⟩, ⟨.polynomial 30, [50, 72, 9], ⟨17, false, (493017/1000000)⟩⟩, ⟨.polynomial 32, [64, 1], ⟨38, true, (18527/125000)⟩⟩, ⟨.polynomial 52, [5, 2], ⟨468, true, (165921/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [2, 60, 45, 47, 18, 61, 23], ⟨569, true, (78879/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,3, false⟩, [54, 16, 43, 48, 8, 2], ⟨36, true, (174799/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 5,8, true⟩, [5, 60, 77, 47, 7, 12], ⟨578, true, (115153/1000000)⟩⟩]
def state36 : List Endpoint := [⟨578, true, (115153/1000000)⟩, ⟨36, true, (174799/1000000)⟩, ⟨569, true, (78879/500000)⟩, ⟨468, true, (165921/1000000)⟩, ⟨38, true, (18527/125000)⟩, ⟨17, false, (493017/1000000)⟩, ⟨68, false, (479541/1000000)⟩, ⟨16, false, (276509/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨578, true, (115153/1000000)⟩, ⟨36, true, (174799/1000000)⟩, ⟨569, true, (78879/500000)⟩, ⟨468, true, (165921/1000000)⟩, ⟨38, true, (18527/125000)⟩, ⟨17, false, (493017/1000000)⟩, ⟨68, false, (479541/1000000)⟩, ⟨16, false, (276509/1000000)⟩, ⟨48, true, (39041/125000)⟩, ⟨47, true, (15791/125000)⟩, ⟨156, true, (30943/250000)⟩, ⟨568, true, (46949/250000)⟩, ⟨589, true, (12533/100000)⟩, ⟨178, true, (41743/250000)⟩, ⟨168, true, (41743/250000)⟩, ⟨59, true, (171843/500000)⟩, ⟨148, true, (144281/1000000)⟩, ⟨236, true, (90113/500000)⟩, ⟨37, true, (61011/500000)⟩, ⟨234, true, (305209/1000000)⟩, ⟨68, true, (77377/250000)⟩, ⟨17, true, (40373/125000)⟩, ⟨67, true, (30877/250000)⟩, ⟨237, true, (119209/1000000)⟩, ⟨16, true, (26619/250000)⟩, ⟨57, true, (39567/200000)⟩, ⟨456, true, (64371/500000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 18, 21, 24, 28, 41, 44, 45, 46, 48, 49, 50, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 83] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,8,6), 7, 5,9, false⟩, [6, 33, 47, 22, 15, 2, 12], ⟨579, true, (34793/200000)⟩⟩, ⟨.polynomial 34, [2, 25, 41], ⟨13, true, (14971/40000)⟩⟩, ⟨.polynomial 36, [27, 49, 2], ⟨58, true, (101497/250000)⟩⟩, ⟨.polynomial 37, [53, 51, 5], ⟨59, true, (171879/500000)⟩⟩, ⟨.polynomial 42, [2, 24, 8, 28, 32], ⟨36, true, (437/2500)⟩⟩, ⟨.polynomial 12, [13, 17, 51, 43, 34], ⟨489, true, (14787/125000)⟩⟩, ⟨.polynomial 48, [3, 39, 53, 17, 12], ⟨578, true, (23031/200000)⟩⟩, ⟨.polynomial 16, [3, 1, 53, 44, 37], ⟨589, true, (62673/500000)⟩⟩]
def state37 : List Endpoint := [⟨589, true, (62673/500000)⟩, ⟨578, true, (23031/200000)⟩, ⟨489, true, (14787/125000)⟩, ⟨36, true, (437/2500)⟩, ⟨59, true, (171879/500000)⟩, ⟨58, true, (101497/250000)⟩, ⟨13, true, (14971/40000)⟩, ⟨579, true, (34793/200000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 45, [24, 58, 57, 34, 16, 18, 39], ⟨568, true, (37563/200000)⟩⟩, ⟨.polynomial 23, [4, 33, 49], ⟨13, true, (93569/250000)⟩⟩, ⟨.polynomial 47, [35, 57, 3], ⟨58, true, (40599/100000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [16, 46, 33, 35, 7, 47, 10], ⟨569, true, (157787/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 5,8, true⟩, [18, 45, 59, 34, 1, 3], ⟨578, true, (115159/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 5,9, false⟩, [19, 46, 60, 35, 9, 1, 5], ⟨579, true, (34799/200000)⟩⟩, ⟨.polynomial 36, [39, 61, 1], ⟨58, true, (202997/500000)⟩⟩, ⟨.polynomial 37, [65, 63, 3], ⟨59, true, (343787/1000000)⟩⟩]
def state38 : List Endpoint := [⟨59, true, (343787/1000000)⟩, ⟨58, true, (202997/500000)⟩, ⟨579, true, (34799/200000)⟩, ⟨578, true, (115159/1000000)⟩, ⟨569, true, (157787/1000000)⟩, ⟨58, true, (40599/100000)⟩, ⟨13, true, (93569/250000)⟩, ⟨568, true, (37563/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 12, [24, 8, 62, 54, 45], ⟨489, true, (59151/500000)⟩⟩, ⟨.polynomial 16, [1, 0, 63, 54, 47], ⟨589, true, (125353/1000000)⟩⟩, ⟨.polynomial 46, [3, 52, 0, 42, 2, 32, 45], ⟨156, true, (123797/1000000)⟩⟩, ⟨.polynomial 27, [69, 43, 0], ⟨15, true, (323273/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [52, 63, 29, 38, 0, 61, 59], ⟨157, true, (190931/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [26, 56, 43, 45, 5, 57, 7], ⟨569, true, (157799/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 5,9, false⟩, [28, 55, 69, 44, 6, 0, 4], ⟨579, true, (174007/1000000)⟩⟩]
def state39 : List Endpoint := [⟨579, true, (174007/1000000)⟩, ⟨569, true, (157799/1000000)⟩, ⟨157, true, (190931/1000000)⟩, ⟨15, true, (323273/1000000)⟩, ⟨156, true, (123797/1000000)⟩, ⟨589, true, (125353/1000000)⟩, ⟨489, true, (59151/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-93569/250000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-39041/125000),[])]
def factor2 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-343787/1000000),[])]
def factor5 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-305209/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-279/1000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-90113/500000),[])]
def factor9 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-165921/1000000),[])]
def factor10 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-157799/1000000),[])]
def factor11 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-26619/250000),[])]
def factor12 : Polynomial := [(-1,[5, 6]), (1,[0, 6]), ((276509/1000000),[])]
def factor13 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-437/2500),[])]
def factor15 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-119209/1000000),[])]
def factor16 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-174007/1000000),[])]
def factor17 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-40373/125000),[])]
def factor18 : Polynomial := [(-1,[5, 8]), (1,[0, 8]), ((493017/1000000),[])]
def factor19 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-190931/1000000),[])]
def factor20 : Polynomial := [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10]), ((-41743/250000),[])]
def factor21 : Polynomial := [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8]), ((-30877/250000),[])]
def factor22 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-77377/250000),[])]
def factor27 : Polynomial := [(1,[2]),(-1,[4])]
def factor28 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation29
def factor29 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
def factor30 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-18527/125000),[])]
def factor31 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[4]),(-1,[3])]
def factor38 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state39, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (93569/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((93569/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (39041/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((39041/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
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
  · have he := hb (⟨59, true, (343787/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((343787/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨248, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨236, true, (90113/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((90113/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (165921/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((165921/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (157799/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((157799/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (26619/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((26619/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, false, (276509/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,1,6)) ≤ (((276509/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (437/2500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((437/2500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (119209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((119209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (174007/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((174007/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (40373/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((40373/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, false, (493017/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,1,7)) ≤ (((493017/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (190931/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((190931/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (41743/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)
    change (((41743/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (30877/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)
    change (((30877/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (77377/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((77377/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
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
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation29.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation29.rel.index facts true).getD [] = (CoordinateRelation29.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.rel.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨38, true, (18527/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((18527/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((30917/250000),(182361/1000000)), ((123561/1000000),(365583/1000000)), ((79191/125000),(21889/25000)), ((530523/1000000),(21889/25000)), ((79191/125000),(21889/25000)), ((817639/1000000),(219083/250000)), ((149839/1000000),(336097/1000000)), ((108463/250000),(620291/1000000)), ((448691/1000000),(155213/200000)), ((7/32),(488821/1000000)), ((921987/1000000),1), ((2567/20000),(139341/250000)), ((123561/1000000),(365583/1000000)), ((949569/1000000),1)]

def box0 : Box := [((31/251),(36499/200000)), ((31/251),(31657/55000)), ((248527/500000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((163501/200000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((79179/100000),1), ((31/251),(564167/1000000)), ((31/251),(31657/55000)), ((163501/200000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(11237/25000)⟩, ⟨0,2,true,(248527/500000)⟩, ⟨0,5,true,(13763/25000)⟩, ⟨1,11,false,(564167/1000000)⟩, ⟨2,10,true,(79179/100000)⟩, ⟨2,13,true,(163501/200000)⟩, ⟨3,0,false,(36499/200000)⟩, ⟨3,5,true,(163501/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(36499/200000)), ((31/251),(528279/1000000)), ((248527/500000),(220/251)), ((441819/1000000),(220/251)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((921661/1000000),1), ((31/251),(558181/1000000)), ((31/251),(91723/250000)), ((163501/200000),1)]
def cutGroup1 : List Cut := [⟨3,10,true,(921661/1000000)⟩, ⟨4,4,true,(103147/200000)⟩, ⟨4,12,false,(96853/200000)⟩, ⟨5,1,false,(528279/1000000)⟩, ⟨6,3,true,(441819/1000000)⟩, ⟨6,11,false,(558181/1000000)⟩, ⟨7,4,true,(158277/250000)⟩, ⟨7,12,false,(91723/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(36499/200000)), ((31/251),(528279/1000000)), ((248527/500000),(220/251)), ((441819/1000000),(220/251)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((35351/250000),(435441/1000000)), ((261579/1000000),(314493/500000)), ((31/251),(220/251)), ((31/251),(220/251)), ((921661/1000000),1), ((31/251),(558181/1000000)), ((31/251),(91723/250000)), ((237331/250000),1)]
def cutGroup2 : List Cut := [⟨7,13,true,(237331/250000)⟩, ⟨8,7,true,(239347/1000000)⟩, ⟨9,6,false,(15593/20000)⟩, ⟨10,7,false,(790437/1000000)⟩, ⟨11,6,true,(35351/250000)⟩, ⟨12,6,false,(435441/1000000)⟩, ⟨13,7,false,(314493/500000)⟩, ⟨14,7,true,(261579/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(36499/200000)), ((31/251),(528279/1000000)), ((248527/500000),(220/251)), ((441819/1000000),(220/251)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((35351/250000),(435441/1000000)), ((72231/250000),(314493/500000)), ((53617/125000),(776393/1000000)), ((79157/500000),(496959/1000000)), ((921661/1000000),1), ((31/251),(558181/1000000)), ((31/251),(91723/250000)), ((237331/250000),1)]
def cutGroup3 : List Cut := [⟨15,9,true,(79157/500000)⟩, ⟨16,9,false,(48057/62500)⟩, ⟨17,8,true,(53617/125000)⟩, ⟨18,8,false,(776393/1000000)⟩, ⟨19,9,false,(38403/50000)⟩, ⟨20,9,false,(572987/1000000)⟩, ⟨21,7,true,(72231/250000)⟩, ⟨22,9,false,(496959/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(36499/200000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((529671/1000000),(220/251)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((35351/250000),(24961/62500)), ((433013/1000000),(314493/500000)), ((89223/200000),(776393/1000000)), ((43301/200000),(496959/1000000)), ((921661/1000000),1), ((31/251),(558181/1000000)), ((31/251),(91723/250000)), ((237331/250000),1)]
def cutGroup4 : List Cut := [⟨23,6,false,(24961/62500)⟩, ⟨23,7,true,(185507/500000)⟩, ⟨24,9,true,(43301/200000)⟩, ⟨25,8,true,(89223/200000)⟩, ⟨26,7,true,(433013/1000000)⟩, ⟨27,2,true,(158277/250000)⟩, ⟨28,1,false,(91723/250000)⟩, ⟨29,3,true,(529671/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(36499/200000)), ((31/251),(91723/250000)), ((158277/250000),(875693/1000000)), ((529671/1000000),(220/251)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((37429/250000),(84243/250000)), ((433013/1000000),(15719/25000)), ((112069/250000),(776393/1000000)), ((109333/500000),(123849/250000)), ((921661/1000000),1), ((2567/20000),(558181/1000000)), ((31/251),(91723/250000)), ((237331/250000),1)]
def cutGroup5 : List Cut := [⟨30,11,true,(2567/20000)⟩, ⟨31,2,false,(875693/1000000)⟩, ⟨13,6,false,(84243/250000)⟩, ⟨13,7,false,(15719/25000)⟩, ⟨22,9,false,(123849/250000)⟩, ⟨32,6,true,(37429/250000)⟩, ⟨24,9,true,(109333/500000)⟩, ⟨25,8,true,(112069/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((123639/1000000),(36499/200000)), ((31/251),(36609/100000)), ((158277/250000),(875693/1000000)), ((529671/1000000),(876361/1000000)), ((158277/250000),(875693/1000000)), ((163501/200000),(876361/1000000)), ((37429/250000),(84243/250000)), ((433739/1000000),(15719/25000)), ((112069/250000),(776393/1000000)), ((109333/500000),(123849/250000)), ((921661/1000000),1), ((2567/20000),(558181/1000000)), ((123551/1000000),(36609/100000)), ((237331/250000),1)]
def cutGroup6 : List Cut := [⟨26,7,true,(433739/1000000)⟩, ⟨27,4,false,(875693/1000000)⟩, ⟨28,0,true,(123639/1000000)⟩, ⟨28,1,false,(36609/100000)⟩, ⟨33,3,false,(876361/1000000)⟩, ⟨34,5,false,(876361/1000000)⟩, ⟨34,12,false,(36609/100000)⟩, ⟨35,12,true,(123551/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((123639/1000000),(182361/1000000)), ((123551/1000000),(36609/100000)), ((316577/500000),(875693/1000000)), ((265249/500000),(875693/1000000)), ((158277/250000),(875693/1000000)), ((817639/1000000),(876361/1000000)), ((37429/250000),(84243/250000)), ((433739/1000000),(15719/25000)), ((112069/250000),(776393/1000000)), ((109333/500000),(123849/250000)), ((921987/1000000),1), ((2567/20000),(139341/250000)), ((123551/1000000),(36609/100000)), ((237331/250000),1)]
def cutGroup7 : List Cut := [⟨36,1,true,(123551/1000000)⟩, ⟨37,3,false,(875693/1000000)⟩, ⟨29,3,true,(265249/500000)⟩, ⟨38,2,true,(316577/500000)⟩, ⟨3,0,false,(182361/1000000)⟩, ⟨3,5,true,(817639/1000000)⟩, ⟨3,10,true,(921987/1000000)⟩, ⟨6,11,false,(139341/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((123639/1000000),(182361/1000000)), ((123551/1000000),(36609/100000)), ((316577/500000),(21889/25000)), ((265249/500000),(875693/1000000)), ((79191/125000),(875693/1000000)), ((817639/1000000),(876361/1000000)), ((37429/250000),(336097/1000000)), ((433739/1000000),(620291/1000000)), ((112069/250000),(155213/200000)), ((109333/500000),(488821/1000000)), ((921987/1000000),1), ((2567/20000),(139341/250000)), ((123551/1000000),(91429/250000)), ((949569/1000000),1)]
def cutGroup8 : List Cut := [⟨31,2,false,(21889/25000)⟩, ⟨7,4,true,(79191/125000)⟩, ⟨7,12,false,(91429/250000)⟩, ⟨7,13,true,(949569/1000000)⟩, ⟨13,6,false,(336097/1000000)⟩, ⟨13,7,false,(620291/1000000)⟩, ⟨18,8,false,(155213/200000)⟩, ⟨22,9,false,(488821/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((30917/250000),(182361/1000000)), ((123551/1000000),(365583/1000000)), ((79191/125000),(21889/25000)), ((265249/500000),(875693/1000000)), ((79191/125000),(21889/25000)), ((817639/1000000),(876361/1000000)), ((149839/1000000),(336097/1000000)), ((108463/250000),(620291/1000000)), ((448691/1000000),(155213/200000)), ((7/32),(488821/1000000)), ((921987/1000000),1), ((2567/20000),(139341/250000)), ((123551/1000000),(91429/250000)), ((949569/1000000),1)]
def cutGroup9 : List Cut := [⟨32,6,true,(149839/1000000)⟩, ⟨24,9,true,(7/32)⟩, ⟨25,8,true,(448691/1000000)⟩, ⟨26,7,true,(108463/250000)⟩, ⟨27,2,true,(79191/125000)⟩, ⟨27,4,false,(21889/25000)⟩, ⟨28,0,true,(30917/250000)⟩, ⟨28,1,false,(365583/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨34,5,false,(219083/250000)⟩, ⟨34,12,false,(365583/1000000)⟩, ⟨35,12,true,(123561/1000000)⟩, ⟨36,1,true,(123561/1000000)⟩, ⟨37,3,false,(21889/25000)⟩, ⟨29,3,true,(530523/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state39, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hAFP hAEQ hAPS hAQR hBEQ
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
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  exact coordinate_bounds p hs hstate39


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,9,8) false, Bracket.fact (5,7,2) false, Bracket.fact (2,7,8) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,7) true, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,8) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,7,8) false, Bracket.fact (2,4,7) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (0,7,8) false :: Bracket.fact (2,4,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) false hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,4,6) true) := by
    apply Bracket.fact_intro (0,4,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 6 false
            [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6])] ((-18508895697/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,4,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-18372230183/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,8) false) := by
    apply Bracket.fact_intro (0,6,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 8 true
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((-52917024663/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-58050689637/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-48539198217/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((-2178550721/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((7613613823/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-73961811631/500000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-28492350231/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-19729195113/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-297431/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,6) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((16948341579/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-25212293437/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,1,6) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,1,7) true) := by
    apply Bracket.fact_intro (4,1,7) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 7 false
            [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8])] ((-5299866073/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,1,7) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-99764860193/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-3759235117/31250000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-241184146547/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-23211807111/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (5,7,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-22091378761/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (6,8,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  let tb22 := (Bracket.fact (7,9,8) false) :: (Bracket.fact (5,7,2) false) :: (Bracket.fact (2,7,8) false) :: tb19
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩, ⟨3, .central true, .hull 3, .hull 4, false, false⟩]) ht19 (by rfl)
  exact ht22

def seeds : List Endpoint := [⟨148, false, (186817556509/250000000000)⟩, ⟨138, false, (10535263139/15625000000)⟩, ⟨349, false, (20324467663/25000000000)⟩, ⟨134, false, (27370091137/31250000000)⟩, ⟨268, false, (540274442449/1000000000000)⟩, ⟨128, false, (104614999369/125000000000)⟩, ⟨258, false, (16219694711/20000000000)⟩, ⟨248, false, (65488398519/100000000000)⟩, ⟨123, false, (164750196917/250000000000)⟩, ⟨234, false, (16460506111/25000000000)⟩, ⟨89, false, (437876743699/500000000000)⟩, ⟨68, false, (247960726901/500000000000)⟩, ⟨18, false, (94083/125000)⟩, ⟨15, false, (2059382787/3125000000)⟩, ⟨14, false, (94083/125000)⟩, ⟨13, false, (2059382787/3125000000)⟩, ⟨34, false, (19732457911/25000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (15804772371/50000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (3879908863/31250000000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (79191/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (3539073219/6250000000)⟩, ⟨345, true, (3111/25000)⟩, ⟨268, true, (279/1000)⟩, ⟨128, true, (347/500)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (540529907913/1000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (178168567843/250000000000)⟩, ⟨245, true, (4697538447/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (5812423707/50000000000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨17, true, (142521760549/500000000000)⟩, ⟨58, true, (425514902013/1000000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨14, true, (317639/500000)⟩, ⟨45, true, (5267542089/25000000000)⟩, ⟨36, true, (186651380127/1000000000000)⟩, ⟨13, true, (25154150049/62500000000)⟩, ⟨35, true, (79191/125000)⟩, ⟨28, true, (57299400459/500000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (46656899739/250000000000)⟩, ⟨24, true, (34787882131/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (186817556509/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((186817556509/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (10535263139/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((10535263139/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (20324467663/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((20324467663/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (27370091137/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((27370091137/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,6,8) false (540274442449/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 false
              [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7])] ((540274442449/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (104614999369/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((104614999369/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (16219694711/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((16219694711/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (65488398519/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((65488398519/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (164750196917/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((164750196917/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (16460506111/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((16460506111/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (437876743699/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((437876743699/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,8) false (247960726901/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 8 false
              [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10])] ((247960726901/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (94083/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((94083/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (2059382787/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((2059382787/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (94083/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((94083/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (2059382787/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((2059382787/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (19732457911/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((19732457911/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (15804772371/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-15804772371/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (3879908863/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-3879908863/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (79191/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-79191/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (3539073219/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-3539073219/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (3111/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-3111/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (540529907913/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-540529907913/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (178168567843/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-178168567843/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (4697538447/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-4697538447/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,6) true (5812423707/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-5812423707/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,7) false (142521760549/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 7 true
              [(-1,[5, 8]), (1,[0, 8])] ((-142521760549/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,5,8) false (425514902013/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-425514902013/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (317639/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-317639/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (5267542089/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-5267542089/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (186651380127/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-186651380127/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,1) true (25154150049/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 false
              [(-1,[2, 5]), (1,[0, 2])] ((-25154150049/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (79191/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-79191/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (57299400459/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-57299400459/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (46656899739/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-46656899739/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (34787882131/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-34787882131/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,6,8) 7
def clause : Clause := [[(1,[68]), (-1,[67]), (-1,[678]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,1,6,8,9⟩
def clause : Clause := [[(1,[16, 89]), (-1,[18, 69]), (-1,[19, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,0,3,6,8⟩
def clause : Clause := [[(1,[13, 168]), (-1,[16, 138]), (-1,[18, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨7,0,1,6,8⟩
def clause : Clause := [[(-1,[17, 678]), (1,[67, 178]), (-1,[78, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨8,0,2,1,7⟩
def clause : Clause := [[(-1,[28, 178]), (1,[18, 278]), (-1,[78, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨8,0,1,6,7⟩
def clause : Clause := [[(-1,[18, 678]), (1,[68, 178]), (-1,[78, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(1,[68, 789]), (-1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,2,4,5,1⟩
def clause : Clause := [[(-1,[248, 158]), (1,[258, 148]), (-1,[128, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 6 7 8
def clause : Clause := [[(1,[67, 138]), (-1,[678, 13]), (-1,[78, 136]), (-1,[68, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 2 6 7 8
def clause : Clause := [[(1,[267, 138]), (-1,[678, 123]), (-1,[278, 136]), (-1,[268, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 1 8 0 2 4 7
def clause : Clause := [[(-1,[24, 178]), (-1,[247, 18]), (1,[47, 128]), (-1,[27, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 6 7 0 4 1 8
def clause : Clause := [[(-1,[14, 678]), (-1,[148, 67]), (1,[18, 467]), (-1,[48, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (-1,[78]), (1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.supportPent (8,3,2,0,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [[(1,[18]), (-1,[17]), (-1,[178]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (2,4,8) 7
def clause : Clause := [[(1,[248]), (-1,[247]), (-1,[478]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨0,2,3,1,8⟩
def clause : Clause := [[(-1,[23, 18]), (-1,[12, 38]), (1,[28, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨1,0,3,4,6⟩
def clause : Clause := [[(1,[13, 146]), (-1,[14, 136]), (-1,[16, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨1,0,6,7,8⟩
def clause : Clause := [[(-1,[16, 178]), (1,[17, 168]), (-1,[18, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨7,0,4,1,8⟩
def clause : Clause := [[(-1,[47, 178]), (1,[17, 478]), (-1,[78, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨8,0,5,1,7⟩
def clause : Clause := [[(-1,[58, 178]), (1,[18, 578]), (-1,[78, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 2 4 0 1 7 8
def clause : Clause := [[(1,[17, 248]), (-1,[178, 24]), (-1,[78, 124]), (-1,[18, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (1,[257, 134]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,1,8)
def clause : Clause := [[(-1,[14]), (1,[18]), (-1,[48]), (1,[148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.supportPent (8,4,5,6,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(-1,[14]), (1,[17]), (-1,[47]), (1,[147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,6,0) true (by decide +kernel) (by decide +kernel),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [11, 47, 17], ⟨67, false, (154961/500000)⟩⟩, ⟨.polynomial 1, [46, 38, 29], ⟨123, true, (37781/125000)⟩⟩, ⟨.polynomial 2, [53, 50, 52, 51, 12], ⟨16, true, (103327/1000000)⟩⟩, ⟨.polynomial 3, [0, 29, 54, 31, 18], ⟨168, true, (35421/250000)⟩⟩, ⟨.polynomial 4, [55, 23, 54, 24, 17], ⟨189, true, (142547/1000000)⟩⟩, ⟨.polynomial 5, [46, 33, 42, 37, 13], ⟨146, true, (36097/200000)⟩⟩, ⟨.polynomial 6, [44, 34, 43, 35, 14], ⟨156, true, (82843/500000)⟩⟩, ⟨.polynomial 7, [59, 24, 54, 25, 6], ⟨178, true, (113441/1000000)⟩⟩]
def state0 : List Endpoint := [⟨178, true, (113441/1000000)⟩, ⟨156, true, (82843/500000)⟩, ⟨146, true, (36097/200000)⟩, ⟨189, true, (142547/1000000)⟩, ⟨168, true, (35421/250000)⟩, ⟨16, true, (103327/1000000)⟩, ⟨123, true, (37781/125000)⟩, ⟨67, false, (154961/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [69, 0, 55, 43, 20], ⟨278, true, (103023/1000000)⟩⟩, ⟨.polynomial 9, [60, 26, 56, 5, 20], ⟨178, true, (31343/200000)⟩⟩, ⟨.polynomial 10, [59, 5, 56, 6, 22], ⟨689, true, (4587/25000)⟩⟩, ⟨.polynomial 11, [58, 0, 57, 28, 22], ⟨789, true, (164553/1000000)⟩⟩, ⟨.polynomial 12, [51, 32, 47, 34, 18], ⟨148, true, (188329/1000000)⟩⟩, ⟨.polynomial 13, [11, 67, 41, 78, 50, 73, 26], ⟨236, true, (39599/250000)⟩⟩, ⟨.polynomial 14, [47, 50, 37, 58, 43, 54, 17], ⟨257, true, (120093/1000000)⟩⟩, ⟨.polynomial 15, [32, 74, 62, 43, 64, 42, 16], ⟨67, true, (106821/1000000)⟩⟩]
def state1 : List Endpoint := [⟨67, true, (106821/1000000)⟩, ⟨257, true, (120093/1000000)⟩, ⟨236, true, (39599/250000)⟩, ⟨148, true, (188329/1000000)⟩, ⟨789, true, (164553/1000000)⟩, ⟨689, true, (4587/25000)⟩, ⟨178, true, (31343/200000)⟩, ⟨278, true, (103023/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [33, 14, 7, 44, 50, 43, 17], ⟨267, true, (94381/1000000)⟩⟩, ⟨.polynomial 17, [83, 7, 57, 68, 79, 4, 22], ⟨47, true, (16327/125000)⟩⟩, ⟨.polynomial 18, [74, 35, 5, 2, 73, 36, 30], ⟨467, true, (139697/1000000)⟩⟩, ⟨.polynomial 19, [1, 66, 40], ⟨48, true, (39577/125000)⟩⟩, ⟨.polynomial 20, [17, 4, 38], ⟨17, true, (75787/250000)⟩⟩, ⟨.polynomial 21, [33, 68, 11], ⟨17, false, (502949/1000000)⟩⟩, ⟨.polynomial 22, [6, 69, 39], ⟨68, true, (292821/1000000)⟩⟩, ⟨.polynomial 23, [9, 60, 51], ⟨123, true, (86099/250000)⟩⟩]
def state2 : List Endpoint := [⟨123, true, (86099/250000)⟩, ⟨68, true, (292821/1000000)⟩, ⟨17, false, (502949/1000000)⟩, ⟨17, true, (75787/250000)⟩, ⟨48, true, (39577/125000)⟩, ⟨467, true, (139697/1000000)⟩, ⟨47, true, (16327/125000)⟩, ⟨267, true, (94381/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [61, 7, 42], ⟨127, true, (280381/1000000)⟩⟩, ⟨.polynomial 25, [49, 36], ⟨38, true, (35937/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [41, 54, 23, 84, 83, 59, 49], ⟨456, true, (68207/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,4, false⟩, [40, 20, 24, 81, 84, 83], ⟨46, true, (1917/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [41, 21, 25, 82, 90, 13, 3], ⟨267, true, (123691/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [7, 47, 13, 26, 80, 19], ⟨168, true, (160523/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [8, 48, 14, 27, 76, 25, 18], ⟨689, true, (62259/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [43, 1, 8, 28, 43], ⟨68, false, (244407/500000)⟩⟩]
def state3 : List Endpoint := [⟨68, false, (244407/500000)⟩, ⟨689, true, (62259/250000)⟩, ⟨168, true, (160523/1000000)⟩, ⟨267, true, (123691/1000000)⟩, ⟨46, true, (1917/15625)⟩, ⟨456, true, (68207/500000)⟩, ⟨38, true, (35937/250000)⟩, ⟨127, true, (280381/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [44, 2, 9, 29, 99, 8, 75], ⟨236, true, (47701/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,3, false⟩, [45, 23, 80, 12, 100, 9, 76], ⟨237, true, (62031/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,8, false⟩, [46, 24, 81, 13, 95, 69], ⟨278, true, (27403/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 5,8, true⟩, [47, 25, 82, 14, 88, 55], ⟨578, true, (25531/200000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,5, false⟩, [4, 53, 83, 20, 93, 9, 58], ⟨457, true, (123653/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [5, 54, 84, 21, 88, 7], ⟨178, true, (81289/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,1, true⟩, [48, 7, 86, 15, 89, 88], ⟨16, true, (52397/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 3,4, true⟩, [49, 8, 87, 16, 55, 69, 41], ⟨346, false, (177509/250000)⟩⟩]
def state4 : List Endpoint := [⟨346, false, (177509/250000)⟩, ⟨16, true, (52397/500000)⟩, ⟨178, true, (81289/500000)⟩, ⟨457, true, (123653/1000000)⟩, ⟨578, true, (25531/200000)⟩, ⟨278, true, (27403/250000)⟩, ⟨237, true, (62031/500000)⟩, ⟨236, true, (47701/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨346, false, (177509/250000)⟩, ⟨16, true, (52397/500000)⟩, ⟨178, true, (81289/500000)⟩, ⟨457, true, (123653/1000000)⟩, ⟨578, true, (25531/200000)⟩, ⟨278, true, (27403/250000)⟩, ⟨237, true, (62031/500000)⟩, ⟨236, true, (47701/250000)⟩, ⟨689, true, (62259/250000)⟩, ⟨168, true, (160523/1000000)⟩, ⟨267, true, (123691/1000000)⟩, ⟨46, true, (1917/15625)⟩, ⟨38, true, (35937/250000)⟩, ⟨68, true, (292821/1000000)⟩, ⟨48, true, (39577/125000)⟩, ⟨467, true, (139697/1000000)⟩, ⟨47, true, (16327/125000)⟩, ⟨148, true, (188329/1000000)⟩, ⟨156, true, (82843/500000)⟩, ⟨146, true, (36097/200000)⟩, ⟨189, true, (142547/1000000)⟩, ⟨148, false, (186817556509/250000000000)⟩, ⟨349, false, (20324467663/25000000000)⟩, ⟨134, false, (27370091137/31250000000)⟩, ⟨268, false, (540274442449/1000000000000)⟩, ⟨128, false, (104614999369/125000000000)⟩, ⟨258, false, (16219694711/20000000000)⟩, ⟨248, false, (65488398519/100000000000)⟩, ⟨234, false, (16460506111/25000000000)⟩, ⟨89, false, (437876743699/500000000000)⟩, ⟨18, false, (94083/125000)⟩, ⟨15, false, (2059382787/3125000000)⟩, ⟨14, false, (94083/125000)⟩, ⟨13, false, (2059382787/3125000000)⟩, ⟨34, false, (19732457911/25000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (15804772371/50000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (3879908863/31250000000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (79191/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (3539073219/6250000000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (178168567843/250000000000)⟩, ⟨245, true, (4697538447/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (317639/500000)⟩, ⟨45, true, (5267542089/25000000000)⟩, ⟨35, true, (79191/125000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (46656899739/250000000000)⟩, ⟨24, true, (34787882131/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 17, 20, 21, 22, 27, 33, 34, 35, 40, 42, 43, 44, 45, 46, 47, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 75, 77, 80, 81, 82, 83, 86, 87, 88, 90, 91, 94, 96, 97, 100, 103, 104, 105, 106, 107] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [28, 48, 52, 6, 67, 64, 63], ⟨57, true, (254287/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [28, 40, 6, 53, 66, 12, 14], ⟨67, true, (25269/200000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 4,1, false⟩, [26, 37, 7, 12, 55, 21, 19], ⟨147, true, (273889/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [3, 18, 46, 51, 72, 71, 68], ⟨27, true, (103601/1000000)⟩⟩, ⟨.polynomial 26, [3, 61, 8], ⟨58, true, (237471/500000)⟩⟩, ⟨.polynomial 27, [35, 6, 14], ⟨68, false, (487347/1000000)⟩⟩, ⟨.polynomial 28, [36, 63, 8], ⟨17, false, (248543/500000)⟩⟩, ⟨.polynomial 0, [5, 64, 42], ⟨68, true, (62469/200000)⟩⟩]
def state5 : List Endpoint := [⟨68, true, (62469/200000)⟩, ⟨17, false, (248543/500000)⟩, ⟨68, false, (487347/1000000)⟩, ⟨58, true, (237471/500000)⟩, ⟨27, true, (103601/1000000)⟩, ⟨147, true, (273889/1000000)⟩, ⟨67, true, (25269/200000)⟩, ⟨57, true, (254287/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 1, [15, 59, 53], ⟨123, true, (94201/250000)⟩⟩, ⟨.polynomial 29, [61, 14, 48], ⟨248, true, (73903/250000)⟩⟩, ⟨.polynomial 30, [61, 20, 46], ⟨127, true, (309691/1000000)⟩⟩, ⟨.polynomial 31, [80, 71, 77, 23, 44], ⟨28, true, (7389/62500)⟩⟩, ⟨.polynomial 2, [72, 70, 71, 4, 41], ⟨16, true, (26717/250000)⟩⟩, ⟨.polynomial 32, [75, 58, 0, 62, 46], ⟨146, true, (90739/500000)⟩⟩, ⟨.polynomial 33, [1, 16, 74, 50, 7], ⟨168, true, (164793/1000000)⟩⟩, ⟨.polynomial 34, [31, 17, 72, 12, 8], ⟨478, true, (93961/1000000)⟩⟩]
def state6 : List Endpoint := [⟨478, true, (93961/1000000)⟩, ⟨168, true, (164793/1000000)⟩, ⟨146, true, (90739/500000)⟩, ⟨16, true, (26717/250000)⟩, ⟨28, true, (7389/62500)⟩, ⟨127, true, (309691/1000000)⟩, ⟨248, true, (73903/250000)⟩, ⟨123, true, (94201/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 35, [11, 18, 73, 54, 46], ⟨578, true, (70823/500000)⟩⟩, ⟨.polynomial 9, [77, 52, 74, 2, 11], ⟨178, true, (81941/500000)⟩⟩, ⟨.polynomial 11, [75, 26, 74, 53, 12], ⟨789, true, (89979/500000)⟩⟩, ⟨.polynomial 12, [9, 57, 69, 59, 45], ⟨148, true, (48701/250000)⟩⟩, ⟨.polynomial 36, [2, 88, 77, 73, 80, 72, 13], ⟨248, true, (8013/25000)⟩⟩, ⟨.polynomial 37, [75, 65, 24, 12, 73, 67, 44], ⟨257, true, (7021/50000)⟩⟩, ⟨.polynomial 17, [90, 4, 74, 82, 18, 2, 47], ⟨47, true, (135293/1000000)⟩⟩, ⟨.polynomial 18, [85, 58, 3, 21, 37, 59, 53], ⟨467, true, (150317/1000000)⟩⟩]
def state7 : List Endpoint := [⟨467, true, (150317/1000000)⟩, ⟨47, true, (135293/1000000)⟩, ⟨257, true, (7021/50000)⟩, ⟨248, true, (8013/25000)⟩, ⟨148, true, (48701/250000)⟩, ⟨789, true, (89979/500000)⟩, ⟨178, true, (81941/500000)⟩, ⟨578, true, (70823/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 38, [86, 38, 54], ⟨148, true, (19923/100000)⟩⟩, ⟨.polynomial 19, [2, 82, 9], ⟨48, true, (161127/500000)⟩⟩, ⟨.polynomial 39, [25, 83, 9], ⟨58, true, (488933/1000000)⟩⟩, ⟨.polynomial 20, [14, 25, 63], ⟨17, true, (326213/1000000)⟩⟩, ⟨.polynomial 40, [15, 58, 13], ⟨68, false, (481003/1000000)⟩⟩, ⟨.polynomial 21, [59, 86, 11], ⟨17, false, (247891/500000)⟩⟩, ⟨.polynomial 25, [72, 1], ⟨38, true, (147817/1000000)⟩⟩, ⟨.polynomial 41, [5, 2], ⟨468, true, (170733/1000000)⟩⟩]
def state8 : List Endpoint := [⟨468, true, (170733/1000000)⟩, ⟨38, true, (147817/1000000)⟩, ⟨17, false, (247891/500000)⟩, ⟨68, false, (481003/1000000)⟩, ⟨17, true, (326213/1000000)⟩, ⟨58, true, (488933/1000000)⟩, ⟨48, true, (161127/500000)⟩, ⟨148, true, (19923/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [63, 50, 19, 93, 28, 10, 21], ⟨267, true, (27731/200000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,5, false⟩, [3, 69, 31, 20, 96, 74, 36], ⟨456, true, (14011/100000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [4, 70, 32, 21, 94, 16], ⟨168, true, (165507/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [5, 71, 33, 22, 91, 55, 16], ⟨689, true, (127027/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [66, 1, 28, 23, 66], ⟨68, false, (480289/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [67, 2, 29, 24, 106, 28, 92], ⟨236, true, (105387/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,3, false⟩, [68, 20, 95, 10, 107, 29, 93], ⟨237, true, (128067/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,8, false⟩, [69, 21, 96, 11, 27, 89], ⟨278, true, (111493/1000000)⟩⟩]
def state9 : List Endpoint := [⟨278, true, (111493/1000000)⟩, ⟨237, true, (128067/1000000)⟩, ⟨236, true, (105387/500000)⟩, ⟨68, false, (480289/1000000)⟩, ⟨689, true, (127027/500000)⟩, ⟨168, true, (165507/1000000)⟩, ⟨456, true, (14011/100000)⟩, ⟨267, true, (27731/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨278, true, (111493/1000000)⟩, ⟨237, true, (128067/1000000)⟩, ⟨236, true, (105387/500000)⟩, ⟨68, false, (480289/1000000)⟩, ⟨689, true, (127027/500000)⟩, ⟨168, true, (165507/1000000)⟩, ⟨456, true, (14011/100000)⟩, ⟨267, true, (27731/200000)⟩, ⟨468, true, (170733/1000000)⟩, ⟨38, true, (147817/1000000)⟩, ⟨17, true, (326213/1000000)⟩, ⟨58, true, (488933/1000000)⟩, ⟨48, true, (161127/500000)⟩, ⟨148, true, (19923/100000)⟩, ⟨467, true, (150317/1000000)⟩, ⟨47, true, (135293/1000000)⟩, ⟨257, true, (7021/50000)⟩, ⟨248, true, (8013/25000)⟩, ⟨178, true, (81941/500000)⟩, ⟨146, true, (90739/500000)⟩, ⟨68, true, (62469/200000)⟩, ⟨67, true, (25269/200000)⟩, ⟨156, true, (82843/500000)⟩, ⟨189, true, (142547/1000000)⟩, ⟨148, false, (186817556509/250000000000)⟩, ⟨349, false, (20324467663/25000000000)⟩, ⟨134, false, (27370091137/31250000000)⟩, ⟨268, false, (540274442449/1000000000000)⟩, ⟨128, false, (104614999369/125000000000)⟩, ⟨258, false, (16219694711/20000000000)⟩, ⟨234, false, (16460506111/25000000000)⟩, ⟨89, false, (437876743699/500000000000)⟩, ⟨18, false, (94083/125000)⟩, ⟨15, false, (2059382787/3125000000)⟩, ⟨14, false, (94083/125000)⟩, ⟨13, false, (2059382787/3125000000)⟩, ⟨34, false, (19732457911/25000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (15804772371/50000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (3879908863/31250000000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (79191/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (3539073219/6250000000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (178168567843/250000000000)⟩, ⟨245, true, (4697538447/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (317639/500000)⟩, ⟨45, true, (5267542089/25000000000)⟩, ⟨35, true, (79191/125000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (46656899739/250000000000)⟩, ⟨24, true, (34787882131/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 22, 26, 32, 38, 58, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,8,1), 7, 5,8, true⟩, [32, 18, 58, 10, 11, 40], ⟨578, true, (29103/200000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,5, false⟩, [4, 38, 59, 22, 65, 7, 42], ⟨457, true, (124913/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,8, true⟩, [5, 39, 60, 23, 14, 10], ⟨478, true, (47729/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [6, 40, 61, 24, 64, 8], ⟨178, true, (166429/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 8,9, false⟩, [7, 41, 62, 25, 61, 8], ⟨789, true, (91787/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 3,4, true⟩, [36, 9, 64, 25, 41, 53, 30], ⟨346, false, (7099/10000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [36, 55, 59, 7, 74, 71, 70], ⟨57, true, (254433/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [36, 6, 7, 23, 73, 69, 27], ⟨67, true, (130979/1000000)⟩⟩]
def state10 : List Endpoint := [⟨67, true, (130979/1000000)⟩, ⟨57, true, (254433/1000000)⟩, ⟨346, false, (7099/10000)⟩, ⟨789, true, (91787/500000)⟩, ⟨178, true, (166429/1000000)⟩, ⟨478, true, (47729/500000)⟩, ⟨457, true, (124913/1000000)⟩, ⟨578, true, (29103/200000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,8,6), 7, 4,1, false⟩, [35, 45, 8, 15, 62, 27, 21], ⟨147, true, (277471/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [3, 23, 53, 58, 79, 78, 75], ⟨27, true, (103603/1000000)⟩⟩, ⟨.polynomial 42, [25, 68, 7], ⟨48, true, (323751/1000000)⟩⟩, ⟨.polynomial 26, [4, 69, 10], ⟨58, true, (123237/250000)⟩⟩, ⟨.polynomial 28, [44, 70, 8], ⟨17, false, (98647/200000)⟩⟩, ⟨.polynomial 0, [5, 71, 50], ⟨68, true, (316979/1000000)⟩⟩, ⟨.polynomial 1, [16, 66, 60], ⟨123, true, (198387/500000)⟩⟩, ⟨.polynomial 30, [67, 22, 53], ⟨127, true, (64931/200000)⟩⟩]
def state11 : List Endpoint := [⟨127, true, (64931/200000)⟩, ⟨123, true, (198387/500000)⟩, ⟨68, true, (316979/1000000)⟩, ⟨17, false, (98647/200000)⟩, ⟨58, true, (123237/250000)⟩, ⟨48, true, (323751/1000000)⟩, ⟨27, true, (103603/1000000)⟩, ⟨147, true, (277471/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 31, [86, 77, 83, 25, 51], ⟨28, true, (118799/1000000)⟩⟩, ⟨.polynomial 2, [78, 76, 77, 3, 48], ⟨16, true, (671/6250)⟩⟩, ⟨.polynomial 32, [81, 64, 0, 68, 53], ⟨146, true, (181901/1000000)⟩⟩, ⟨.polynomial 33, [1, 15, 80, 57, 6], ⟨168, true, (4177/25000)⟩⟩, ⟨.polynomial 34, [35, 16, 78, 11, 7], ⟨478, true, (6123/62500)⟩⟩, ⟨.polynomial 35, [9, 17, 79, 61, 53], ⟨578, true, (148057/1000000)⟩⟩, ⟨.polynomial 9, [83, 59, 80, 2, 25], ⟨178, true, (166733/1000000)⟩⟩, ⟨.polynomial 12, [40, 63, 74, 64, 52], ⟨148, true, (6391/31250)⟩⟩]
def state12 : List Endpoint := [⟨148, true, (6391/31250)⟩, ⟨178, true, (166733/1000000)⟩, ⟨578, true, (148057/1000000)⟩, ⟨478, true, (6123/62500)⟩, ⟨168, true, (4177/25000)⟩, ⟨146, true, (181901/1000000)⟩, ⟨16, true, (671/6250)⟩, ⟨28, true, (118799/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 37, [79, 69, 22, 9, 77, 71, 50], ⟨257, true, (14381/100000)⟩⟩, ⟨.polynomial 17, [94, 2, 78, 86, 15, 1, 53], ⟨47, true, (137087/1000000)⟩⟩, ⟨.polynomial 18, [89, 63, 2, 18, 15, 64, 58], ⟨467, true, (154087/1000000)⟩⟩, ⟨.polynomial 38, [90, 16, 59], ⟨148, true, (41273/200000)⟩⟩, ⟨.polynomial 19, [2, 86, 7], ⟨48, true, (65611/200000)⟩⟩, ⟨.polynomial 39, [22, 87, 7], ⟨58, true, (49549/100000)⟩⟩, ⟨.polynomial 20, [12, 22, 68], ⟨17, true, (331339/1000000)⟩⟩, ⟨.polynomial 40, [13, 63, 11], ⟨68, false, (29889/62500)⟩⟩]
def state13 : List Endpoint := [⟨68, false, (29889/62500)⟩, ⟨17, true, (331339/1000000)⟩, ⟨58, true, (49549/100000)⟩, ⟨48, true, (65611/200000)⟩, ⟨148, true, (41273/200000)⟩, ⟨467, true, (154087/1000000)⟩, ⟨47, true, (137087/1000000)⟩, ⟨257, true, (14381/100000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨68, false, (29889/62500)⟩, ⟨17, true, (331339/1000000)⟩, ⟨58, true, (49549/100000)⟩, ⟨48, true, (65611/200000)⟩, ⟨148, true, (41273/200000)⟩, ⟨467, true, (154087/1000000)⟩, ⟨47, true, (137087/1000000)⟩, ⟨257, true, (14381/100000)⟩, ⟨178, true, (166733/1000000)⟩, ⟨146, true, (181901/1000000)⟩, ⟨16, true, (671/6250)⟩, ⟨28, true, (118799/1000000)⟩, ⟨127, true, (64931/200000)⟩, ⟨123, true, (198387/500000)⟩, ⟨68, true, (316979/1000000)⟩, ⟨27, true, (103603/1000000)⟩, ⟨67, true, (130979/1000000)⟩, ⟨789, true, (91787/500000)⟩, ⟨457, true, (124913/1000000)⟩, ⟨156, true, (82843/500000)⟩, ⟨189, true, (142547/1000000)⟩, ⟨148, false, (186817556509/250000000000)⟩, ⟨349, false, (20324467663/25000000000)⟩, ⟨134, false, (27370091137/31250000000)⟩, ⟨268, false, (540274442449/1000000000000)⟩, ⟨128, false, (104614999369/125000000000)⟩, ⟨258, false, (16219694711/20000000000)⟩, ⟨234, false, (16460506111/25000000000)⟩, ⟨89, false, (437876743699/500000000000)⟩, ⟨18, false, (94083/125000)⟩, ⟨15, false, (2059382787/3125000000)⟩, ⟨14, false, (94083/125000)⟩, ⟨13, false, (2059382787/3125000000)⟩, ⟨34, false, (19732457911/25000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (15804772371/50000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (3879908863/31250000000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (79191/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (3539073219/6250000000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (178168567843/250000000000)⟩, ⟨245, true, (4697538447/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (317639/500000)⟩, ⟨45, true, (5267542089/25000000000)⟩, ⟨35, true, (79191/125000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (46656899739/250000000000)⟩, ⟨24, true, (34787882131/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 13, 14, 15, 16, 17, 18, 22, 24, 27, 30, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 21, [29, 55, 8], ⟨17, false, (492931/1000000)⟩⟩, ⟨.polynomial 25, [41, 1], ⟨38, true, (5943/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [32, 21, 12, 61, 17, 9, 14], ⟨267, true, (35337/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,5, false⟩, [2, 38, 19, 13, 64, 42, 21], ⟨456, true, (140649/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [3, 39, 20, 14, 62, 12], ⟨168, true, (167249/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [4, 40, 21, 15, 59, 25, 22], ⟨689, true, (255523/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [35, 1, 20, 16, 35], ⟨68, false, (95611/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [36, 2, 21, 17, 74, 20, 60], ⟨236, true, (55233/250000)⟩⟩]
def state14 : List Endpoint := [⟨236, true, (55233/250000)⟩, ⟨68, false, (95611/200000)⟩, ⟨689, true, (255523/1000000)⟩, ⟨168, true, (167249/1000000)⟩, ⟨456, true, (140649/1000000)⟩, ⟨267, true, (35337/250000)⟩, ⟨38, true, (5943/40000)⟩, ⟨17, false, (492931/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,8,1), 7, 2,3, false⟩, [37, 16, 63, 9, 75, 21, 61], ⟨237, true, (65267/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,8, false⟩, [38, 17, 64, 10, 20, 57], ⟨278, true, (28017/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 4,8, true⟩, [39, 18, 65, 11, 13, 14], ⟨478, true, (9817/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 5,8, true⟩, [40, 19, 66, 12, 13, 48], ⟨578, true, (148819/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,5, false⟩, [5, 46, 67, 28, 73, 8, 50], ⟨457, true, (125167/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [6, 47, 68, 29, 71, 8], ⟨178, true, (33509/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 3,4, true⟩, [42, 8, 70, 28, 47, 59, 36], ⟨346, false, (35493/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [42, 61, 65, 6, 80, 77, 76], ⟨57, true, (254523/1000000)⟩⟩]
def state15 : List Endpoint := [⟨57, true, (254523/1000000)⟩, ⟨346, false, (35493/50000)⟩, ⟨178, true, (33509/200000)⟩, ⟨457, true, (125167/1000000)⟩, ⟨578, true, (148819/1000000)⟩, ⟨478, true, (9817/100000)⟩, ⟨278, true, (28017/250000)⟩, ⟨237, true, (65267/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [42, 4, 6, 23, 79, 75, 30], ⟨67, true, (132717/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 4,1, false⟩, [41, 51, 7, 14, 68, 26, 21], ⟨147, true, (55933/200000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [3, 23, 59, 64, 85, 84, 81], ⟨27, true, (25901/250000)⟩⟩, ⟨.polynomial 42, [25, 74, 8], ⟨48, true, (328257/1000000)⟩⟩, ⟨.polynomial 26, [4, 75, 8], ⟨58, true, (248171/500000)⟩⟩, ⟨.polynomial 28, [50, 76, 7], ⟨17, false, (492119/1000000)⟩⟩, ⟨.polynomial 0, [5, 77, 56], ⟨68, true, (318717/1000000)⟩⟩, ⟨.polynomial 1, [15, 72, 66], ⟨123, true, (101733/250000)⟩⟩]
def state16 : List Endpoint := [⟨123, true, (101733/250000)⟩, ⟨68, true, (318717/1000000)⟩, ⟨17, false, (492119/1000000)⟩, ⟨58, true, (248171/500000)⟩, ⟨48, true, (328257/1000000)⟩, ⟨27, true, (25901/250000)⟩, ⟨147, true, (55933/200000)⟩, ⟨67, true, (132717/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨123, true, (101733/250000)⟩, ⟨68, true, (318717/1000000)⟩, ⟨17, false, (492119/1000000)⟩, ⟨58, true, (248171/500000)⟩, ⟨48, true, (328257/1000000)⟩, ⟨27, true, (25901/250000)⟩, ⟨147, true, (55933/200000)⟩, ⟨67, true, (132717/1000000)⟩, ⟨57, true, (254523/1000000)⟩, ⟨178, true, (33509/200000)⟩, ⟨457, true, (125167/1000000)⟩, ⟨68, false, (95611/200000)⟩, ⟨267, true, (35337/250000)⟩, ⟨38, true, (5943/40000)⟩, ⟨148, true, (41273/200000)⟩, ⟨47, true, (137087/1000000)⟩, ⟨156, true, (82843/500000)⟩, ⟨148, false, (186817556509/250000000000)⟩, ⟨134, false, (27370091137/31250000000)⟩, ⟨268, false, (540274442449/1000000000000)⟩, ⟨128, false, (104614999369/125000000000)⟩, ⟨258, false, (16219694711/20000000000)⟩, ⟨234, false, (16460506111/25000000000)⟩, ⟨89, false, (437876743699/500000000000)⟩, ⟨18, false, (94083/125000)⟩, ⟨15, false, (2059382787/3125000000)⟩, ⟨14, false, (94083/125000)⟩, ⟨13, false, (2059382787/3125000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (15804772371/50000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (3879908863/31250000000)⟩, ⟨368, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (79191/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (3539073219/6250000000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (178168567843/250000000000)⟩, ⟨245, true, (4697538447/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (317639/500000)⟩, ⟨45, true, (5267542089/25000000000)⟩, ⟨35, true, (79191/125000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (46656899739/250000000000)⟩, ⟨24, true, (34787882131/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 17, 21, 22, 28, 30, 43, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 30, [42, 12, 29], ⟨127, true, (81837/250000)⟩⟩, ⟨.polynomial 31, [60, 51, 57, 14, 28], ⟨28, true, (59453/500000)⟩⟩, ⟨.polynomial 2, [52, 50, 51, 3, 25], ⟨16, true, (13443/125000)⟩⟩, ⟨.polynomial 32, [55, 39, 0, 43, 30], ⟨146, true, (182059/1000000)⟩⟩, ⟨.polynomial 33, [1, 13, 54, 33, 6], ⟨168, true, (33553/200000)⟩⟩, ⟨.polynomial 34, [20, 14, 52, 11, 7], ⟨478, true, (49761/500000)⟩⟩, ⟨.polynomial 35, [9, 15, 53, 37, 30], ⟨578, true, (18693/125000)⟩⟩, ⟨.polynomial 9, [57, 35, 54, 2, 18], ⟨178, true, (83823/500000)⟩⟩]
def state17 : List Endpoint := [⟨178, true, (83823/500000)⟩, ⟨578, true, (18693/125000)⟩, ⟨478, true, (49761/500000)⟩, ⟨168, true, (33553/200000)⟩, ⟨146, true, (182059/1000000)⟩, ⟨16, true, (13443/125000)⟩, ⟨28, true, (59453/500000)⟩, ⟨127, true, (81837/250000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 37, [53, 43, 18, 8, 51, 45, 26], ⟨257, true, (4543/31250)⟩⟩, ⟨.polynomial 17, [67, 1, 52, 59, 14, 23, 29], ⟨47, true, (137507/1000000)⟩⟩, ⟨.polynomial 38, [62, 14, 34], ⟨148, true, (210871/1000000)⟩⟩, ⟨.polynomial 19, [1, 58, 5], ⟨48, true, (330029/1000000)⟩⟩, ⟨.polynomial 39, [20, 59, 5], ⟨58, true, (497067/1000000)⟩⟩, ⟨.polynomial 20, [10, 20, 42], ⟨17, true, (333261/1000000)⟩⟩, ⟨.polynomial 40, [11, 38, 9], ⟨68, false, (95471/200000)⟩⟩, ⟨.polynomial 21, [39, 62, 7], ⟨17, false, (246009/500000)⟩⟩]
def state18 : List Endpoint := [⟨17, false, (246009/500000)⟩, ⟨68, false, (95471/200000)⟩, ⟨17, true, (333261/1000000)⟩, ⟨58, true, (497067/1000000)⟩, ⟨48, true, (330029/1000000)⟩, ⟨148, true, (210871/1000000)⟩, ⟨47, true, (137507/1000000)⟩, ⟨257, true, (4543/31250)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 25, [50, 1], ⟨38, true, (37203/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [42, 33, 14, 68, 22, 8, 16], ⟨267, true, (35499/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,5, false⟩, [2, 47, 25, 15, 71, 51, 28], ⟨456, true, (2199/15625)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [3, 48, 26, 16, 69, 11], ⟨168, true, (167821/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [44, 0, 21, 17, 44], ⟨68, false, (477299/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [45, 1, 22, 18, 80, 21, 67], ⟨236, true, (45187/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,3, false⟩, [46, 14, 69, 8, 81, 22, 68], ⟨237, true, (131789/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,8, false⟩, [47, 15, 70, 9, 21, 64], ⟨278, true, (28059/250000)⟩⟩]
def state19 : List Endpoint := [⟨278, true, (28059/250000)⟩, ⟨237, true, (131789/1000000)⟩, ⟨236, true, (45187/200000)⟩, ⟨68, false, (477299/1000000)⟩, ⟨168, true, (167821/1000000)⟩, ⟨456, true, (2199/15625)⟩, ⟨267, true, (35499/250000)⟩, ⟨38, true, (37203/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,8,1), 7, 4,8, true⟩, [48, 16, 71, 10, 12, 13], ⟨478, true, (19913/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 5,8, true⟩, [49, 17, 72, 11, 12, 56], ⟨578, true, (37443/250000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,5, false⟩, [5, 54, 73, 33, 79, 7, 58], ⟨457, true, (62617/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [6, 55, 74, 34, 77, 7], ⟨178, true, (83961/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [50, 67, 71, 5, 85, 82, 81], ⟨57, true, (254569/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [50, 3, 5, 20, 84, 80, 30], ⟨67, true, (133461/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 4,1, false⟩, [49, 58, 6, 12, 74, 26, 19], ⟨147, true, (35121/125000)⟩⟩, ⟨.polynomial 42, [21, 78, 6], ⟨48, true, (41259/125000)⟩⟩]
def state20 : List Endpoint := [⟨48, true, (41259/125000)⟩, ⟨147, true, (35121/125000)⟩, ⟨67, true, (133461/1000000)⟩, ⟨57, true, (254569/1000000)⟩, ⟨178, true, (83961/500000)⟩, ⟨457, true, (62617/500000)⟩, ⟨578, true, (37443/250000)⟩, ⟨478, true, (19913/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨48, true, (41259/125000)⟩, ⟨147, true, (35121/125000)⟩, ⟨67, true, (133461/1000000)⟩, ⟨57, true, (254569/1000000)⟩, ⟨178, true, (83961/500000)⟩, ⟨457, true, (62617/500000)⟩, ⟨578, true, (37443/250000)⟩, ⟨236, true, (45187/200000)⟩, ⟨68, false, (477299/1000000)⟩, ⟨38, true, (37203/250000)⟩, ⟨148, true, (210871/1000000)⟩, ⟨47, true, (137507/1000000)⟩, ⟨27, true, (25901/250000)⟩, ⟨148, false, (186817556509/250000000000)⟩, ⟨134, false, (27370091137/31250000000)⟩, ⟨128, false, (104614999369/125000000000)⟩, ⟨258, false, (16219694711/20000000000)⟩, ⟨234, false, (16460506111/25000000000)⟩, ⟨89, false, (437876743699/500000000000)⟩, ⟨18, false, (94083/125000)⟩, ⟨14, false, (94083/125000)⟩, ⟨13, false, (2059382787/3125000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (15804772371/50000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (3879908863/31250000000)⟩, ⟨368, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (79191/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (178168567843/250000000000)⟩, ⟨245, true, (4697538447/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (317639/500000)⟩, ⟨45, true, (5267542089/25000000000)⟩, ⟨35, true, (79191/125000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (46656899739/250000000000)⟩, ⟨24, true, (34787882131/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 10, 11, 15, 21, 22, 37, 49, 50, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 26, [3, 40, 6], ⟨58, true, (497341/1000000)⟩⟩, ⟨.polynomial 28, [20, 41, 5], ⟨17, false, (245871/500000)⟩⟩, ⟨.polynomial 0, [4, 42, 24], ⟨68, true, (319461/1000000)⟩⟩, ⟨.polynomial 1, [10, 38, 33], ⟨123, true, (82387/200000)⟩⟩, ⟨.polynomial 31, [56, 47, 53, 13, 25], ⟨28, true, (118939/1000000)⟩⟩, ⟨.polynomial 2, [48, 46, 47, 2, 23], ⟨16, true, (107623/1000000)⟩⟩, ⟨.polynomial 33, [0, 10, 49, 29, 4], ⟨168, true, (168003/1000000)⟩⟩, ⟨.polynomial 34, [18, 11, 47, 8, 5], ⟨478, true, (50047/500000)⟩⟩]
def state21 : List Endpoint := [⟨478, true, (50047/500000)⟩, ⟨168, true, (168003/1000000)⟩, ⟨16, true, (107623/1000000)⟩, ⟨28, true, (118939/1000000)⟩, ⟨123, true, (82387/200000)⟩, ⟨68, true, (319461/1000000)⟩, ⟨17, false, (245871/500000)⟩, ⟨58, true, (497341/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 35, [7, 12, 48, 33, 27], ⟨578, true, (30003/200000)⟩⟩, ⟨.polynomial 9, [52, 31, 49, 2, 17], ⟨178, true, (83979/500000)⟩⟩, ⟨.polynomial 37, [48, 39, 15, 6, 46, 41, 24], ⟨257, true, (146123/1000000)⟩⟩, ⟨.polynomial 17, [62, 1, 47, 54, 23, 21, 26], ⟨47, true, (138129/1000000)⟩⟩, ⟨.polynomial 43, [57, 0, 10], ⟨147, true, (56333/200000)⟩⟩, ⟨.polynomial 38, [58, 13, 32], ⟨148, true, (106343/500000)⟩⟩, ⟨.polynomial 19, [2, 54, 6], ⟨48, true, (331223/1000000)⟩⟩, ⟨.polynomial 39, [18, 55, 6], ⟨58, true, (31099/62500)⟩⟩]
def state22 : List Endpoint := [⟨58, true, (31099/62500)⟩, ⟨48, true, (331223/1000000)⟩, ⟨148, true, (106343/500000)⟩, ⟨147, true, (56333/200000)⟩, ⟨47, true, (138129/1000000)⟩, ⟨257, true, (146123/1000000)⟩, ⟨178, true, (83979/500000)⟩, ⟨578, true, (30003/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 20, [10, 18, 39], ⟨17, true, (83521/250000)⟩⟩, ⟨.polynomial 40, [11, 36, 10], ⟨68, false, (238519/500000)⟩⟩, ⟨.polynomial 21, [37, 58, 8], ⟨17, false, (245853/500000)⟩⟩, ⟨.polynomial 25, [47, 1], ⟨38, true, (74449/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,5, false⟩, [1, 43, 22, 14, 66, 47, 25], ⟨456, true, (140761/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [2, 44, 23, 15, 64, 11], ⟨168, true, (168023/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [41, 0, 19, 16, 41], ⟨68, false, (238509/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [42, 1, 20, 17, 75, 19, 62], ⟨236, true, (14273/62500)⟩⟩]
def state23 : List Endpoint := [⟨236, true, (14273/62500)⟩, ⟨68, false, (238509/500000)⟩, ⟨168, true, (168023/1000000)⟩, ⟨456, true, (140761/1000000)⟩, ⟨38, true, (74449/500000)⟩, ⟨17, false, (245853/500000)⟩, ⟨68, false, (238519/500000)⟩, ⟨17, true, (83521/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,8,1), 7, 2,3, false⟩, [43, 14, 64, 7, 76, 20, 63], ⟨237, true, (132407/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,8, false⟩, [44, 15, 65, 8, 20, 59], ⟨278, true, (28073/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 4,8, true⟩, [45, 16, 66, 9, 11, 12], ⟨478, true, (3131/31250)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 5,8, true⟩, [46, 17, 67, 10, 11, 52], ⟨578, true, (150093/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,5, false⟩, [5, 50, 68, 30, 74, 7, 54], ⟨457, true, (62629/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [6, 51, 69, 31, 72, 7], ⟨178, true, (168061/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [47, 63, 66, 5, 80, 77, 76], ⟨57, true, (3978/15625)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [47, 3, 5, 20, 79, 75, 28], ⟨67, true, (133803/1000000)⟩⟩]
def state24 : List Endpoint := [⟨67, true, (133803/1000000)⟩, ⟨57, true, (3978/15625)⟩, ⟨178, true, (168061/1000000)⟩, ⟨457, true, (62629/500000)⟩, ⟨578, true, (150093/1000000)⟩, ⟨478, true, (3131/31250)⟩, ⟨278, true, (28073/250000)⟩, ⟨237, true, (132407/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨67, true, (133803/1000000)⟩, ⟨57, true, (3978/15625)⟩, ⟨178, true, (168061/1000000)⟩, ⟨457, true, (62629/500000)⟩, ⟨578, true, (150093/1000000)⟩, ⟨478, true, (3131/31250)⟩, ⟨236, true, (14273/62500)⟩, ⟨68, false, (238509/500000)⟩, ⟨38, true, (74449/500000)⟩, ⟨148, true, (106343/500000)⟩, ⟨147, true, (56333/200000)⟩, ⟨47, true, (138129/1000000)⟩, ⟨27, true, (25901/250000)⟩, ⟨148, false, (186817556509/250000000000)⟩, ⟨134, false, (27370091137/31250000000)⟩, ⟨128, false, (104614999369/125000000000)⟩, ⟨258, false, (16219694711/20000000000)⟩, ⟨234, false, (16460506111/25000000000)⟩, ⟨89, false, (437876743699/500000000000)⟩, ⟨18, false, (94083/125000)⟩, ⟨14, false, (94083/125000)⟩, ⟨13, false, (2059382787/3125000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (15804772371/50000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (3879908863/31250000000)⟩, ⟨368, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (79191/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (178168567843/250000000000)⟩, ⟨245, true, (4697538447/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (317639/500000)⟩, ⟨45, true, (5267542089/25000000000)⟩, ⟨35, true, (79191/125000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (46656899739/250000000000)⟩, ⟨24, true, (34787882131/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 8, 9, 12, 18, 19, 20, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 42, [11, 40, 5], ⟨48, true, (331321/1000000)⟩⟩, ⟨.polynomial 26, [2, 41, 5], ⟨58, true, (99537/200000)⟩⟩, ⟨.polynomial 28, [21, 42, 4], ⟨17, false, (491603/1000000)⟩⟩, ⟨.polynomial 0, [3, 43, 25], ⟨68, true, (319803/1000000)⟩⟩, ⟨.polynomial 1, [10, 39, 34], ⟨123, true, (12949/31250)⟩⟩, ⟨.polynomial 31, [57, 48, 54, 13, 26], ⟨28, true, (118951/1000000)⟩⟩, ⟨.polynomial 2, [49, 47, 48, 2, 24], ⟨16, true, (5383/50000)⟩⟩, ⟨.polynomial 33, [0, 9, 50, 30, 4], ⟨168, true, (168093/1000000)⟩⟩]
def state25 : List Endpoint := [⟨168, true, (168093/1000000)⟩, ⟨16, true, (5383/50000)⟩, ⟨28, true, (118951/1000000)⟩, ⟨123, true, (12949/31250)⟩, ⟨68, true, (319803/1000000)⟩, ⟨17, false, (491603/1000000)⟩, ⟨58, true, (99537/200000)⟩, ⟨48, true, (331321/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 34, [19, 10, 48, 18, 5], ⟨478, true, (20101/200000)⟩⟩, ⟨.polynomial 35, [7, 11, 49, 34, 28], ⟨578, true, (18773/125000)⟩⟩, ⟨.polynomial 9, [53, 32, 50, 2, 17], ⟨178, true, (84037/500000)⟩⟩, ⟨.polynomial 37, [49, 40, 14, 6, 47, 42, 25], ⟨257, true, (73241/500000)⟩⟩, ⟨.polynomial 17, [63, 1, 48, 55, 24, 21, 27], ⟨47, true, (69189/500000)⟩⟩, ⟨.polynomial 43, [58, 0, 10], ⟨147, true, (282053/1000000)⟩⟩, ⟨.polynomial 38, [59, 13, 33], ⟨148, true, (42787/200000)⟩⟩, ⟨.polynomial 19, [2, 55, 6], ⟨48, true, (331883/1000000)⟩⟩]
def state26 : List Endpoint := [⟨48, true, (331883/1000000)⟩, ⟨148, true, (42787/200000)⟩, ⟨147, true, (282053/1000000)⟩, ⟨47, true, (69189/500000)⟩, ⟨257, true, (73241/500000)⟩, ⟨178, true, (84037/500000)⟩, ⟨578, true, (18773/125000)⟩, ⟨478, true, (20101/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 39, [17, 56, 6], ⟨58, true, (31111/62500)⟩⟩, ⟨.polynomial 20, [10, 17, 40], ⟨17, true, (334463/1000000)⟩⟩, ⟨.polynomial 40, [11, 37, 10], ⟨68, false, (476911/1000000)⟩⟩, ⟨.polynomial 21, [38, 59, 8], ⟨17, false, (49159/100000)⟩⟩, ⟨.polynomial 25, [48, 1], ⟨38, true, (148933/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,5, false⟩, [1, 44, 21, 14, 67, 48, 24], ⟨456, true, (14077/100000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [2, 45, 22, 15, 65, 11], ⟨168, true, (168101/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [42, 0, 19, 16, 42], ⟨68, false, (476903/1000000)⟩⟩]
def state27 : List Endpoint := [⟨68, false, (476903/1000000)⟩, ⟨168, true, (168101/1000000)⟩, ⟨456, true, (14077/100000)⟩, ⟨38, true, (148933/1000000)⟩, ⟨17, false, (49159/100000)⟩, ⟨68, false, (476911/1000000)⟩, ⟨17, true, (334463/1000000)⟩, ⟨58, true, (31111/62500)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [43, 1, 20, 17, 76, 19, 63], ⟨236, true, (229547/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,3, false⟩, [44, 14, 65, 7, 77, 20, 64], ⟨237, true, (33177/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,8, false⟩, [45, 15, 66, 8, 20, 60], ⟨278, true, (112313/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 4,8, true⟩, [46, 16, 67, 9, 11, 12], ⟨478, true, (20109/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 5,8, true⟩, [47, 17, 68, 10, 11, 53], ⟨578, true, (150213/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,5, false⟩, [5, 51, 69, 29, 75, 7, 55], ⟨457, true, (31317/250000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [6, 52, 70, 30, 73, 7], ⟨178, true, (42029/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [48, 64, 67, 5, 81, 78, 77], ⟨57, true, (254603/1000000)⟩⟩]
def state28 : List Endpoint := [⟨57, true, (254603/1000000)⟩, ⟨178, true, (42029/250000)⟩, ⟨457, true, (31317/250000)⟩, ⟨578, true, (150213/1000000)⟩, ⟨478, true, (20109/200000)⟩, ⟨278, true, (112313/1000000)⟩, ⟨237, true, (33177/250000)⟩, ⟨236, true, (229547/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [48, 3, 5, 20, 80, 76, 28], ⟨67, true, (26793/200000)⟩⟩, ⟨.polynomial 42, [20, 73, 5], ⟨48, true, (331923/1000000)⟩⟩, ⟨.polynomial 26, [2, 74, 5], ⟨58, true, (62227/125000)⟩⟩, ⟨.polynomial 28, [54, 75, 4], ⟨17, false, (122887/250000)⟩⟩, ⟨.polynomial 0, [3, 76, 58], ⟨68, true, (63993/200000)⟩⟩, ⟨.polynomial 1, [12, 72, 67], ⟨123, true, (415547/1000000)⟩⟩, ⟨.polynomial 31, [90, 81, 87, 17, 59], ⟨28, true, (29739/250000)⟩⟩, ⟨.polynomial 2, [82, 80, 81, 2, 57], ⟨16, true, (107677/1000000)⟩⟩]
def state29 : List Endpoint := [⟨16, true, (107677/1000000)⟩, ⟨28, true, (29739/250000)⟩, ⟨123, true, (415547/1000000)⟩, ⟨68, true, (63993/200000)⟩, ⟨17, false, (122887/250000)⟩, ⟨58, true, (62227/125000)⟩, ⟨48, true, (331923/1000000)⟩, ⟨67, true, (26793/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨16, true, (107677/1000000)⟩, ⟨28, true, (29739/250000)⟩, ⟨123, true, (415547/1000000)⟩, ⟨68, true, (63993/200000)⟩, ⟨17, false, (122887/250000)⟩, ⟨58, true, (62227/125000)⟩, ⟨48, true, (331923/1000000)⟩, ⟨67, true, (26793/200000)⟩, ⟨57, true, (254603/1000000)⟩, ⟨178, true, (42029/250000)⟩, ⟨457, true, (31317/250000)⟩, ⟨68, false, (476903/1000000)⟩, ⟨148, true, (42787/200000)⟩, ⟨147, true, (282053/1000000)⟩, ⟨47, true, (69189/500000)⟩, ⟨27, true, (25901/250000)⟩, ⟨148, false, (186817556509/250000000000)⟩, ⟨134, false, (27370091137/31250000000)⟩, ⟨128, false, (104614999369/125000000000)⟩, ⟨258, false, (16219694711/20000000000)⟩, ⟨234, false, (16460506111/25000000000)⟩, ⟨89, false, (437876743699/500000000000)⟩, ⟨18, false, (94083/125000)⟩, ⟨14, false, (94083/125000)⟩, ⟨13, false, (2059382787/3125000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (15804772371/50000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (3879908863/31250000000)⟩, ⟨368, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (79191/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (178168567843/250000000000)⟩, ⟨245, true, (4697538447/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (317639/500000)⟩, ⟨45, true, (5267542089/25000000000)⟩, ⟨35, true, (79191/125000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (46656899739/250000000000)⟩, ⟨24, true, (34787882131/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 25, 26, 27, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 33, [0, 9, 46, 26, 4], ⟨168, true, (16813/100000)⟩⟩, ⟨.polynomial 34, [15, 10, 44, 14, 5], ⟨478, true, (100691/1000000)⟩⟩, ⟨.polynomial 35, [7, 11, 45, 30, 24], ⟨578, true, (150249/1000000)⟩⟩, ⟨.polynomial 9, [49, 28, 46, 2, 14], ⟨178, true, (84061/500000)⟩⟩, ⟨.polynomial 37, [45, 36, 14, 6, 43, 38, 21], ⟨257, true, (4583/31250)⟩⟩, ⟨.polynomial 17, [59, 1, 44, 51, 20, 17, 23], ⟨47, true, (138543/1000000)⟩⟩, ⟨.polynomial 43, [54, 0, 10], ⟨147, true, (282273/1000000)⟩⟩, ⟨.polynomial 38, [55, 13, 29], ⟨148, true, (214537/1000000)⟩⟩]
def state30 : List Endpoint := [⟨148, true, (214537/1000000)⟩, ⟨147, true, (282273/1000000)⟩, ⟨47, true, (138543/1000000)⟩, ⟨257, true, (4583/31250)⟩, ⟨178, true, (84061/500000)⟩, ⟨578, true, (150249/1000000)⟩, ⟨478, true, (100691/1000000)⟩, ⟨168, true, (16813/100000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 19, [2, 51, 6], ⟨48, true, (166117/500000)⟩⟩, ⟨.polynomial 39, [17, 52, 6], ⟨58, true, (124463/250000)⟩⟩, ⟨.polynomial 20, [10, 17, 36], ⟨17, true, (167321/500000)⟩⟩, ⟨.polynomial 40, [11, 33, 10], ⟨68, false, (476857/1000000)⟩⟩, ⟨.polynomial 21, [34, 55, 8], ⟨17, false, (245771/500000)⟩⟩, ⟨.polynomial 25, [44, 1], ⟨38, true, (37237/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,5, false⟩, [1, 40, 21, 14, 63, 44, 24], ⟨456, true, (70387/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [2, 41, 22, 15, 61, 11], ⟨168, true, (168133/1000000)⟩⟩]
def state31 : List Endpoint := [⟨168, true, (168133/1000000)⟩, ⟨456, true, (70387/500000)⟩, ⟨38, true, (37237/250000)⟩, ⟨17, false, (245771/500000)⟩, ⟨68, false, (476857/1000000)⟩, ⟨17, true, (167321/500000)⟩, ⟨58, true, (124463/250000)⟩, ⟨48, true, (166117/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [38, 0, 19, 16, 38], ⟨68, false, (238427/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [39, 1, 20, 17, 72, 19, 59], ⟨236, true, (230117/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,3, false⟩, [40, 14, 61, 7, 73, 20, 60], ⟨237, true, (66427/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,8, false⟩, [41, 15, 62, 8, 20, 56], ⟨278, true, (56161/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 4,8, true⟩, [42, 16, 63, 9, 11, 12], ⟨478, true, (100719/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 5,8, true⟩, [43, 17, 64, 10, 11, 49], ⟨578, true, (150261/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,5, false⟩, [5, 47, 65, 29, 71, 7, 51], ⟨457, true, (15659/125000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [6, 48, 66, 30, 69, 7], ⟨178, true, (8407/50000)⟩⟩]
def state32 : List Endpoint := [⟨178, true, (8407/50000)⟩, ⟨457, true, (15659/125000)⟩, ⟨578, true, (150261/1000000)⟩, ⟨478, true, (100719/1000000)⟩, ⟨278, true, (56161/500000)⟩, ⟨237, true, (66427/500000)⟩, ⟨236, true, (230117/1000000)⟩, ⟨68, false, (238427/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [44, 60, 63, 5, 77, 74, 73], ⟨57, true, (15913/62500)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [44, 3, 5, 20, 76, 72, 28], ⟨67, true, (134043/1000000)⟩⟩, ⟨.polynomial 42, [20, 69, 5], ⟨48, true, (166131/500000)⟩⟩, ⟨.polynomial 26, [2, 70, 5], ⟨58, true, (497869/1000000)⟩⟩, ⟨.polynomial 28, [50, 71, 4], ⟨17, false, (122881/250000)⟩⟩, ⟨.polynomial 0, [3, 72, 54], ⟨68, true, (320043/1000000)⟩⟩, ⟨.polynomial 1, [12, 68, 63], ⟨123, true, (416117/1000000)⟩⟩, ⟨.polynomial 31, [86, 77, 83, 17, 55], ⟨28, true, (59479/500000)⟩⟩]
def state33 : List Endpoint := [⟨28, true, (59479/500000)⟩, ⟨123, true, (416117/1000000)⟩, ⟨68, true, (320043/1000000)⟩, ⟨17, false, (122881/250000)⟩, ⟨58, true, (497869/1000000)⟩, ⟨48, true, (166131/500000)⟩, ⟨67, true, (134043/1000000)⟩, ⟨57, true, (15913/62500)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨28, true, (59479/500000)⟩, ⟨123, true, (416117/1000000)⟩, ⟨68, true, (320043/1000000)⟩, ⟨17, false, (122881/250000)⟩, ⟨58, true, (497869/1000000)⟩, ⟨48, true, (166131/500000)⟩, ⟨67, true, (134043/1000000)⟩, ⟨57, true, (15913/62500)⟩, ⟨178, true, (8407/50000)⟩, ⟨457, true, (15659/125000)⟩, ⟨68, false, (238427/500000)⟩, ⟨148, true, (214537/1000000)⟩, ⟨147, true, (282273/1000000)⟩, ⟨47, true, (138543/1000000)⟩, ⟨27, true, (25901/250000)⟩, ⟨148, false, (186817556509/250000000000)⟩, ⟨134, false, (27370091137/31250000000)⟩, ⟨128, false, (104614999369/125000000000)⟩, ⟨258, false, (16219694711/20000000000)⟩, ⟨234, false, (16460506111/25000000000)⟩, ⟨89, false, (437876743699/500000000000)⟩, ⟨18, false, (94083/125000)⟩, ⟨14, false, (94083/125000)⟩, ⟨13, false, (2059382787/3125000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (15804772371/50000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (3879908863/31250000000)⟩, ⟨368, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (79191/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (178168567843/250000000000)⟩, ⟨245, true, (4697538447/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (317639/500000)⟩, ⟨45, true, (5267542089/25000000000)⟩, ⟨35, true, (79191/125000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (46656899739/250000000000)⟩, ⟨24, true, (34787882131/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 24, 25, 26, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 2, [45, 43, 44, 2, 20], ⟨16, true, (21537/200000)⟩⟩, ⟨.polynomial 33, [0, 9, 46, 26, 4], ⟨168, true, (84073/500000)⟩⟩, ⟨.polynomial 34, [15, 10, 44, 14, 5], ⟨478, true, (63/625)⟩⟩, ⟨.polynomial 35, [7, 11, 45, 30, 24], ⟨578, true, (150277/1000000)⟩⟩, ⟨.polynomial 9, [49, 28, 46, 2, 14], ⟨178, true, (84071/500000)⟩⟩, ⟨.polynomial 37, [45, 36, 14, 6, 43, 38, 21], ⟨257, true, (146739/1000000)⟩⟩, ⟨.polynomial 17, [59, 1, 44, 51, 20, 17, 23], ⟨47, true, (138621/1000000)⟩⟩, ⟨.polynomial 38, [54, 12, 28], ⟨148, true, (53719/250000)⟩⟩]
def state34 : List Endpoint := [⟨148, true, (53719/250000)⟩, ⟨47, true, (138621/1000000)⟩, ⟨257, true, (146739/1000000)⟩, ⟨178, true, (84071/500000)⟩, ⟨578, true, (150277/1000000)⟩, ⟨478, true, (63/625)⟩, ⟨168, true, (84073/500000)⟩, ⟨16, true, (21537/200000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 19, [1, 50, 5], ⟨48, true, (332421/1000000)⟩⟩, ⟨.polynomial 39, [16, 51, 5], ⟨58, true, (99577/200000)⟩⟩, ⟨.polynomial 20, [9, 16, 35], ⟨17, true, (41841/125000)⟩⟩, ⟨.polynomial 40, [10, 32, 9], ⟨68, false, (476833/1000000)⟩⟩, ⟨.polynomial 21, [33, 54, 7], ⟨17, false, (245761/500000)⟩⟩, ⟨.polynomial 25, [43, 1], ⟨38, true, (74477/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,5, false⟩, [1, 39, 20, 13, 62, 43, 23], ⟨456, true, (17597/125000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [2, 40, 21, 14, 60, 10], ⟨168, true, (168147/1000000)⟩⟩]
def state35 : List Endpoint := [⟨168, true, (168147/1000000)⟩, ⟨456, true, (17597/125000)⟩, ⟨38, true, (74477/500000)⟩, ⟨17, false, (245761/500000)⟩, ⟨68, false, (476833/1000000)⟩, ⟨17, true, (41841/125000)⟩, ⟨58, true, (99577/200000)⟩, ⟨48, true, (332421/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [37, 0, 18, 15, 37], ⟨68, false, (14901/31250)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [38, 1, 19, 16, 71, 18, 58], ⟨236, true, (230393/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,3, false⟩, [39, 13, 60, 7, 72, 19, 59], ⟨237, true, (33231/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,8, false⟩, [40, 14, 61, 8, 19, 55], ⟨278, true, (56163/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 4,8, true⟩, [41, 15, 62, 9, 11, 12], ⟨478, true, (100811/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 5,8, true⟩, [42, 16, 63, 10, 11, 48], ⟨578, true, (75141/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,5, false⟩, [5, 46, 64, 28, 70, 7, 50], ⟨457, true, (62637/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [6, 47, 65, 29, 68, 7], ⟨178, true, (3363/20000)⟩⟩]
def state36 : List Endpoint := [⟨178, true, (3363/20000)⟩, ⟨457, true, (62637/500000)⟩, ⟨578, true, (75141/500000)⟩, ⟨478, true, (100811/1000000)⟩, ⟨278, true, (56163/500000)⟩, ⟨237, true, (33231/250000)⟩, ⟨236, true, (230393/1000000)⟩, ⟨68, false, (14901/31250)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [43, 59, 62, 5, 76, 73, 72], ⟨57, true, (254611/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [43, 3, 5, 19, 75, 71, 27], ⟨67, true, (419/3125)⟩⟩, ⟨.polynomial 42, [19, 68, 5], ⟨48, true, (20777/62500)⟩⟩, ⟨.polynomial 26, [2, 69, 5], ⟨58, true, (497893/1000000)⟩⟩, ⟨.polynomial 28, [49, 70, 4], ⟨17, false, (245757/500000)⟩⟩, ⟨.polynomial 0, [3, 71, 53], ⟨68, true, (4001/12500)⟩⟩, ⟨.polynomial 1, [12, 67, 62], ⟨123, true, (416393/1000000)⟩⟩, ⟨.polynomial 31, [85, 76, 82, 17, 54], ⟨28, true, (118959/1000000)⟩⟩]
def state37 : List Endpoint := [⟨28, true, (118959/1000000)⟩, ⟨123, true, (416393/1000000)⟩, ⟨68, true, (4001/12500)⟩, ⟨17, false, (245757/500000)⟩, ⟨58, true, (497893/1000000)⟩, ⟨48, true, (20777/62500)⟩, ⟨67, true, (419/3125)⟩, ⟨57, true, (254611/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨28, true, (118959/1000000)⟩, ⟨123, true, (416393/1000000)⟩, ⟨68, true, (4001/12500)⟩, ⟨17, false, (245757/500000)⟩, ⟨58, true, (497893/1000000)⟩, ⟨48, true, (20777/62500)⟩, ⟨67, true, (419/3125)⟩, ⟨57, true, (254611/1000000)⟩, ⟨178, true, (3363/20000)⟩, ⟨457, true, (62637/500000)⟩, ⟨68, false, (14901/31250)⟩, ⟨148, true, (53719/250000)⟩, ⟨27, true, (25901/250000)⟩, ⟨148, false, (186817556509/250000000000)⟩, ⟨134, false, (27370091137/31250000000)⟩, ⟨128, false, (104614999369/125000000000)⟩, ⟨258, false, (16219694711/20000000000)⟩, ⟨89, false, (437876743699/500000000000)⟩, ⟨18, false, (94083/125000)⟩, ⟨14, false, (94083/125000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (15804772371/50000000000)⟩, ⟨368, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (79191/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (178168567843/250000000000)⟩, ⟨245, true, (4697538447/25000000000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (317639/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (34787882131/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 24, 46, 47, 48, 49, 50, 52, 53, 54, 56, 57, 58, 59, 62, 63, 64, 65, 66, 68, 70, 71, 72, 74, 75, 76, 77, 78, 79, 82, 85, 86] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 2, [36, 34, 35, 2, 17], ⟨16, true, (107689/1000000)⟩⟩, ⟨.polynomial 33, [0, 9, 37, 22, 4], ⟨168, true, (168153/1000000)⟩⟩, ⟨.polynomial 8, [2, 10, 35, 31, 20], ⟨278, true, (112327/1000000)⟩⟩, ⟨.polynomial 35, [7, 11, 36, 26, 21], ⟨578, true, (150289/1000000)⟩⟩, ⟨.polynomial 9, [40, 24, 37, 2, 14], ⟨178, true, (168151/1000000)⟩⟩, ⟨.polynomial 37, [37, 30, 14, 6, 35, 32, 19], ⟨257, true, (146779/1000000)⟩⟩, ⟨.polynomial 17, [46, 1, 36, 42, 18, 17, 21], ⟨47, true, (27733/200000)⟩⟩, ⟨.polynomial 43, [45, 0, 10], ⟨147, true, (282429/1000000)⟩⟩]
def state38 : List Endpoint := [⟨147, true, (282429/1000000)⟩, ⟨47, true, (27733/200000)⟩, ⟨257, true, (146779/1000000)⟩, ⟨178, true, (168151/1000000)⟩, ⟨578, true, (150289/1000000)⟩, ⟨278, true, (112327/1000000)⟩, ⟨168, true, (168153/1000000)⟩, ⟨16, true, (107689/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 38, [46, 13, 26], ⟨148, true, (107523/500000)⟩⟩, ⟨.polynomial 39, [16, 42, 5], ⟨58, true, (4979/10000)⟩⟩, ⟨.polynomial 20, [9, 16, 31], ⟨17, true, (334769/1000000)⟩⟩, ⟨.polynomial 21, [29, 44, 6], ⟨17, false, (491513/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [0, 33, 18, 11, 48, 7], ⟨168, true, (84077/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [31, 0, 15, 12, 31], ⟨68, false, (476821/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 5,8, true⟩, [32, 9, 47, 3, 4, 37], ⟨578, true, (150291/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [1, 35, 48, 21, 51, 2], ⟨178, true, (42039/250000)⟩⟩]
def state39 : List Endpoint := [⟨178, true, (42039/250000)⟩, ⟨578, true, (150291/1000000)⟩, ⟨68, false, (476821/1000000)⟩, ⟨168, true, (84077/500000)⟩, ⟨17, false, (491513/1000000)⟩, ⟨17, true, (334769/1000000)⟩, ⟨58, true, (4979/10000)⟩, ⟨148, true, (107523/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [32, 1, 13, 10, 55, 53, 18], ⟨67, true, (67049/500000)⟩⟩, ⟨.polynomial 28, [35, 50, 1], ⟨17, false, (122877/250000)⟩⟩, ⟨.polynomial 0, [1, 51, 38], ⟨68, true, (160049/500000)⟩⟩, ⟨.polynomial 2, [55, 53, 54, 0, 36], ⟨16, true, (107691/1000000)⟩⟩, ⟨.polynomial 33, [0, 4, 56, 41, 2], ⟨168, true, (168157/1000000)⟩⟩, ⟨.polynomial 34, [14, 5, 54, 13, 3], ⟨478, true, (100879/1000000)⟩⟩, ⟨.polynomial 36, [6, 62, 55, 53, 58, 52, 4], ⟨248, true, (32567/100000)⟩⟩, ⟨.polynomial 17, [63, 7, 53, 59, 35, 14, 38], ⟨47, true, (138687/1000000)⟩⟩]
def state40 : List Endpoint := [⟨47, true, (138687/1000000)⟩, ⟨248, true, (32567/100000)⟩, ⟨478, true, (100879/1000000)⟩, ⟨168, true, (168157/1000000)⟩, ⟨16, true, (107691/1000000)⟩, ⟨68, true, (160049/500000)⟩, ⟨17, false, (122877/250000)⟩, ⟨67, true, (67049/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨47, true, (138687/1000000)⟩, ⟨248, true, (32567/100000)⟩, ⟨478, true, (100879/1000000)⟩, ⟨168, true, (168157/1000000)⟩, ⟨16, true, (107691/1000000)⟩, ⟨68, true, (160049/500000)⟩, ⟨17, false, (122877/250000)⟩, ⟨148, false, (186817556509/250000000000)⟩, ⟨18, false, (94083/125000)⟩, ⟨14, false, (94083/125000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 37, 42, 43, 44, 46, 48, 50, 52, 54, 57, 58, 60, 65] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 19, [0, 16, 2], ⟨48, true, (166283/500000)⟩⟩, ⟨.polynomial 40, [5, 9, 4], ⟨68, false, (29801/62500)⟩⟩, ⟨.polynomial 25, [14, 0], ⟨38, true, (148959/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,1, true⟩, [11, 6, 8, 7, 12, 10], ⟨146, false, (86359/200000)⟩⟩]
def state41 : List Endpoint := [⟨146, false, (86359/200000)⟩, ⟨38, true, (148959/1000000)⟩, ⟨68, false, (29801/62500)⟩, ⟨48, true, (166283/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-148959/1000000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-166283/500000),[])]
def factor3 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-347/500),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-32567/100000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[5, 8]), (1,[0, 8]), ((122877/250000),[])]
def factor9 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-160049/500000),[])]
def factor14 : Polynomial := [(1,[2]),(-1,[4])]
def factor15 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation20
def factor20 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation21
def terms : SignedPoly := earSupportTerms (1,6,3,8,4) true (323761/250000)
end CoordinateRelation21
def factor21 : Polynomial := [((-86359/200000),[11]), ((863249/1000000),[5, 10]), ((-863249/1000000),[5]), ((86359/200000),[3, 10]), ((323761/250000),[7]), ((-323761/250000),[3, 6]), ((323761/250000),[6, 11]), ((-323761/250000),[7, 10])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state41, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (148959/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((148959/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (166283/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((166283/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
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
  · have he := hb (⟨248, true, (32567/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((32567/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, false, (122877/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,1,7)) ≤ (((122877/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (160049/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((160049/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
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
  · have he := p.contact_order
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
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
  · have hr := ear_support_clause hs 1 6 3 8 4 true (3049/10000) (2641/5000) (3049/10000) (323761/250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (1,6,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨136, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (6,3,8) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨368, true, (279/1000)⟩) (by decide +kernel)))
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.terms) hs (by decide +kernel) hr
    have hU := hb (⟨146, false, (86359/200000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,6)) ≤ (((86359/200000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (4,1,8)) :=
      Bracket.read_sound (b := (4,1,8)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (4,1,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor21
    norm_num [CoordinateRelation21.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]

def terminalBox : Box := [((3093/25000),(182291/1000000)), ((61787/500000),(365093/1000000)), ((633747/1000000),(437633/500000)), ((530759/1000000),(437633/500000)), ((633747/1000000),(437633/500000)), ((817709/1000000),(21907/25000)), ((151389/1000000),(6499/20000)), ((111177/250000),(77309/125000)), ((56189/125000),(9669/12500)), ((219399/1000000),(468563/1000000)), ((461079/500000),1), ((25939/200000),(503691/1000000)), ((61787/500000),(365093/1000000)), ((94969/100000),1)]

def box0 : Box := [((30917/250000),(45583/250000)), ((123561/1000000),(365583/1000000)), ((316769/500000),(875323/1000000)), ((530523/1000000),(21889/25000)), ((79191/125000),(21889/25000)), ((204417/250000),(219083/250000)), ((149839/1000000),(336097/1000000)), ((108463/250000),(620291/1000000)), ((448691/1000000),(155213/200000)), ((7/32),(488821/1000000)), ((461029/500000),1), ((64819/500000),(503977/1000000)), ((123561/1000000),(365583/1000000)), ((949569/1000000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(316769/500000)⟩, ⟨1,11,true,(64819/500000)⟩, ⟨2,11,false,(271497/500000)⟩, ⟨3,0,false,(45583/250000)⟩, ⟨3,5,true,(204417/250000)⟩, ⟨3,10,true,(461029/500000)⟩, ⟨4,11,false,(503977/1000000)⟩, ⟨5,2,false,(875323/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((30917/250000),(45583/250000)), ((123561/1000000),(365583/1000000)), ((316769/500000),(875323/1000000)), ((530523/1000000),(21889/25000)), ((633619/1000000),(21889/25000)), ((204417/250000),(219083/250000)), ((149859/1000000),(335847/1000000)), ((108463/250000),(310037/500000)), ((448691/1000000),(773619/1000000)), ((7/32),(469873/1000000)), ((461029/500000),1), ((64819/500000),(503977/1000000)), ((123561/1000000),(182751/500000)), ((59351/62500),1)]
def cutGroup1 : List Cut := [⟨6,4,true,(633619/1000000)⟩, ⟨6,12,false,(182751/500000)⟩, ⟨6,13,true,(59351/62500)⟩, ⟨7,6,false,(335847/1000000)⟩, ⟨7,7,false,(310037/500000)⟩, ⟨8,8,false,(773619/1000000)⟩, ⟨9,9,false,(469873/1000000)⟩, ⟨10,6,true,(149859/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((123709/1000000),(45583/250000)), ((123561/1000000),(73053/200000)), ((633619/1000000),(875323/1000000)), ((530523/1000000),(21889/25000)), ((633619/1000000),(875323/1000000)), ((204417/250000),(876291/1000000)), ((149859/1000000),(335847/1000000)), ((22233/50000),(310037/500000)), ((7021/15625),(773619/1000000)), ((109673/500000),(469873/1000000)), ((461029/500000),1), ((64819/500000),(503977/1000000)), ((123561/1000000),(182751/500000)), ((59351/62500),1)]
def cutGroup2 : List Cut := [⟨11,9,true,(109673/500000)⟩, ⟨12,8,true,(7021/15625)⟩, ⟨13,7,true,(22233/50000)⟩, ⟨14,2,true,(633619/1000000)⟩, ⟨14,4,false,(875323/1000000)⟩, ⟨15,0,true,(123709/1000000)⟩, ⟨15,1,false,(73053/200000)⟩, ⟨16,5,false,(876291/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((123709/1000000),(45583/250000)), ((61787/500000),(73053/200000)), ((19801/31250),(875323/1000000)), ((530749/1000000),(875323/1000000)), ((633619/1000000),(875323/1000000)), ((204417/250000),(876291/1000000)), ((149859/1000000),(166711/500000)), ((22233/50000),(310037/500000)), ((7021/15625),(773619/1000000)), ((109673/500000),(469873/1000000)), ((461029/500000),1), ((64831/500000),(503977/1000000)), ((61787/500000),(73053/200000)), ((59351/62500),1)]
def cutGroup3 : List Cut := [⟨16,12,false,(73053/200000)⟩, ⟨17,12,true,(61787/500000)⟩, ⟨18,1,true,(61787/500000)⟩, ⟨19,3,false,(875323/1000000)⟩, ⟨20,3,true,(530749/1000000)⟩, ⟨21,6,false,(166711/500000)⟩, ⟨0,2,true,(19801/31250)⟩, ⟨1,11,true,(64831/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((123709/1000000),(182291/1000000)), ((61787/500000),(73053/200000)), ((19801/31250),(875279/1000000)), ((530749/1000000),(875323/1000000)), ((633747/1000000),(875323/1000000)), ((817709/1000000),(876291/1000000)), ((149859/1000000),(166711/500000)), ((22233/50000),(310037/500000)), ((7021/15625),(773619/1000000)), ((109673/500000),(469873/1000000)), ((461079/500000),1), ((64831/500000),(100747/200000)), ((61787/500000),(7303/20000)), ((94969/100000),1)]
def cutGroup4 : List Cut := [⟨3,0,false,(182291/1000000)⟩, ⟨3,5,true,(817709/1000000)⟩, ⟨3,10,true,(461079/500000)⟩, ⟨4,11,false,(100747/200000)⟩, ⟨5,2,false,(875279/1000000)⟩, ⟨6,4,true,(633747/1000000)⟩, ⟨6,12,false,(7303/20000)⟩, ⟨6,13,true,(94969/100000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((123709/1000000),(182291/1000000)), ((61787/500000),(73053/200000)), ((19801/31250),(875279/1000000)), ((530749/1000000),(875323/1000000)), ((633747/1000000),(875323/1000000)), ((817709/1000000),(876291/1000000)), ((151389/1000000),(81251/250000)), ((111177/250000),(620007/1000000)), ((449479/1000000),(9669/12500)), ((219383/1000000),(234827/500000)), ((461079/500000),1), ((64831/500000),(100747/200000)), ((61787/500000),(7303/20000)), ((94969/100000),1)]
def cutGroup5 : List Cut := [⟨7,6,false,(81251/250000)⟩, ⟨7,7,false,(620007/1000000)⟩, ⟨8,8,false,(9669/12500)⟩, ⟨9,9,false,(234827/500000)⟩, ⟨10,6,true,(151389/1000000)⟩, ⟨11,9,true,(219383/1000000)⟩, ⟨12,8,true,(449479/1000000)⟩, ⟨13,7,true,(111177/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((123709/1000000),(182291/1000000)), ((61787/500000),(182553/500000)), ((633747/1000000),(875279/1000000)), ((530759/1000000),(875279/1000000)), ((633747/1000000),(875279/1000000)), ((817709/1000000),(876291/1000000)), ((151389/1000000),(81251/250000)), ((111177/250000),(620007/1000000)), ((449479/1000000),(9669/12500)), ((219383/1000000),(234827/500000)), ((461079/500000),1), ((25939/200000),(503691/1000000)), ((61787/500000),(182553/500000)), ((94969/100000),1)]
def cutGroup6 : List Cut := [⟨14,2,true,(633747/1000000)⟩, ⟨14,4,false,(875279/1000000)⟩, ⟨15,1,false,(182553/500000)⟩, ⟨16,12,false,(182553/500000)⟩, ⟨19,3,false,(875279/1000000)⟩, ⟨20,3,true,(530759/1000000)⟩, ⟨1,11,true,(25939/200000)⟩, ⟨4,11,false,(503691/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((3093/25000),(182291/1000000)), ((61787/500000),(182553/500000)), ((633747/1000000),(437633/500000)), ((530759/1000000),(875279/1000000)), ((633747/1000000),(437633/500000)), ((817709/1000000),(876291/1000000)), ((151389/1000000),(6499/20000)), ((111177/250000),(77309/125000)), ((56189/125000),(9669/12500)), ((219399/1000000),(468563/1000000)), ((461079/500000),1), ((25939/200000),(503691/1000000)), ((61787/500000),(182553/500000)), ((94969/100000),1)]
def cutGroup7 : List Cut := [⟨5,2,false,(437633/500000)⟩, ⟨7,6,false,(6499/20000)⟩, ⟨7,7,false,(77309/125000)⟩, ⟨9,9,false,(468563/1000000)⟩, ⟨11,9,true,(219399/1000000)⟩, ⟨12,8,true,(56189/125000)⟩, ⟨14,4,false,(437633/500000)⟩, ⟨15,0,true,(3093/25000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨15,1,false,(365093/1000000)⟩, ⟨16,5,false,(21907/25000)⟩, ⟨16,12,false,(365093/1000000)⟩, ⟨19,3,false,(437633/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state41, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hAQR hBEQ
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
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
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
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
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  exact coordinate_bounds p hbox hs hstate41


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hAFP hAEQ hAPS hAQR hBEQ
  exact Stage1.phaseOne_box p hc hbox hAFP hAEQ hAPS hAQR hBEQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.BoundsRpmpmm
