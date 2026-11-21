module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFRegion

/-! The scalar contradiction of the AB/EF route rmpmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rmpmpm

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

open MixedSigns.AB_EF (base)

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (6,5,8) false, Bracket.fact (6,5,3) false, Bracket.fact (6,5,2) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,2,8) true, Bracket.fact (4,6,1) false, Bracket.fact (7,2,1) false, Bracket.fact (7,2,5) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (2,6,8) false, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) true, Bracket.fact (3,5,7) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) true :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (2,6,8) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨2, .hull 6, .central true, .hull 3, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 5, .central false, .hull 2, false, false⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨7, .hull 4, .central false, .hull 2, false, true⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,5,8) false) :: (Bracket.fact (6,5,3) false) :: (Bracket.fact (6,5,2) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,0) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 4, .hull 6, false, false⟩, ⟨2, .central false, .hull 3, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .hull 4, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩]) ht8 (by rfl)
  let tb21 := (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,2) false) :: (Bracket.fact (7,9,3) true) :: tb16
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨1, .central false, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
  have hf21 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb22 := (Bracket.fact (0,4,6) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨27, false, (514555822101/759275000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,8) true (27134527/55220000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((27134527/55220000))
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
    cap_seed hs (0,2,7) true (514555822101/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((514555822101/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((5983173/13805000))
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
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (105001787101/607420000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-105001787101/607420000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,4,5,1⟩
def clause : Clause := [[(-1,[24, 15]), (1,[25, 14]), (-1,[12, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,6⟩
def clause : Clause := [[(-1,[24, 126]), (1,[12, 246]), (-1,[26, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,5,1,7⟩
def clause : Clause := [[(1,[25, 127]), (-1,[12, 257]), (-1,[27, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,3,4,1,6⟩
def clause : Clause := [[(-1,[234, 126]), (1,[123, 246]), (-1,[236, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,5,1,8⟩
def clause : Clause := [[(1,[45, 148]), (-1,[14, 458]), (-1,[48, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [[(-1,[345, 147]), (-1,[134, 457]), (1,[347, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (-1,[45, 357]), (1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 8 3 5 1 7
def clause : Clause := [[(-1,[135, 78]), (-1,[157, 38]), (1,[137, 58]), (-1,[357, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 1 0 3 4 6
def clause : Clause := [[(-1,[34, 126]), (1,[346, 12]), (-1,[46, 123]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 1 0 3 4 8
def clause : Clause := [[(1,[34, 128]), (-1,[348, 12]), (-1,[48, 123]), (-1,[38, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(-1,[46, 128]), (1,[468, 12]), (-1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 1 0 6 7 8
def clause : Clause := [[(-1,[67, 128]), (1,[678, 12]), (-1,[78, 126]), (-1,[68, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 5 4 1 7 8
def clause : Clause := [[(-1,[147, 358]), (1,[178, 345]), (-1,[478, 135]), (-1,[148, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 7 0 2 1 6
def clause : Clause := [[(1,[12, 367]), (-1,[126, 37]), (-1,[16, 237]), (-1,[26, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.supportPent (1,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.supportPent (7,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.supportPent (5,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[(0,5,1)]),(-1,[(0,2,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := earSupportTerms (1,0,2,7,5) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := earSupportTerms (5,1,0,8,4) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(-1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 2 8 3 4 5 1
def clause : Clause := [[(-1,[345, 128]), (-1,[145, 238]), (-1,[135, 248]), (1,[134, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 7 0 4 5 1
def clause : Clause := [[(1,[45, 137]), (-1,[145, 37]), (-1,[15, 347]), (-1,[14, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (1,[134, 57]), (-1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [[(-1,[23, 156]), (-1,[235, 16]), (-1,[35, 126]), (1,[25, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 1 6 0 2 5 8
def clause : Clause := [[(1,[25, 168]), (-1,[258, 16]), (-1,[58, 126]), (-1,[28, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,4,5,8)
def clause : Clause := [[(-1,[45]), (1,[58]), (-1,[48]), (1,[458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.quad (0,8,4,5) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.quad (3,8,4,5) [7] true
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.quad (4,5,9,1) [7] false
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨4,0,3,5,7⟩
def clause : Clause := [[(-1,[34, 457]), (1,[45, 347]), (-1,[47, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨5,0,4,1,8⟩
def clause : Clause := [[(1,[45, 158]), (-1,[15, 458]), (-1,[58, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (1,[136, 25]), (-1,[126, 35]), (-1,[236, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 1 7 0 3 4 5
def clause : Clause := [[(-1,[34, 157]), (-1,[345, 17]), (1,[45, 137]), (-1,[35, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,2,1) 6
def clause : Clause := [[(1,[12]), (-1,[26]), (-1,[126]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨0,2,5,1,6⟩
def clause : Clause := [[(1,[25, 16]), (-1,[12, 56]), (-1,[26, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 0 5 2 1 6 8
def clause : Clause := [[(-1,[126, 58]), (1,[168, 25]), (-1,[268, 15]), (-1,[128, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [[(1,[12]), (-1,[16]), (-1,[26]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨4,0,2,5,7⟩
def clause : Clause := [[(-1,[24, 457]), (1,[45, 247]), (-1,[47, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,5,1,9)
def clause : Clause := [[(-1,[15]), (1,[19]), (1,[59]), (-1,[159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨5,0,3,7,9⟩
def clause : Clause := [[(-1,[35, 579]), (1,[57, 359]), (-1,[59, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 6 0 3 1 7
def clause : Clause := [[(1,[13, 267]), (-1,[137, 26]), (-1,[17, 236]), (-1,[37, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [[(-1,[26]), (-1,[67]), (1,[27]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C33.terms (by simpa [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.1) (by decide +kernel),
    signed_clause hs C34.terms (by
      have h := p.upper_area.1
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C35.terms (by
      have h := p.upper_area.2
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C36.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C37.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 1 0 2 7 5 true (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,2,7) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,7,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,7,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 5 1 0 8 4 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,8,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,8,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (0,8,4,5) [6, 7] true (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,5) [7] true (by decide +kernel),
    quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 60, 50], ⟨246, false, (63/125)⟩⟩, ⟨.polynomial 1, [2, 23, 21], ⟨157, false, (194791/500000)⟩⟩, ⟨.polynomial 2, [64, 49, 63, 53, 15], ⟨14, true, (150417/1000000)⟩⟩, ⟨.polynomial 3, [65, 34, 63, 37, 15], ⟨246, true, (75469/500000)⟩⟩, ⟨.polynomial 4, [65, 36, 63, 37, 17], ⟨127, true, (8699/62500)⟩⟩, ⟨.polynomial 5, [45, 36, 43, 39, 4], ⟨123, true, (3819/40000)⟩⟩, ⟨.polynomial 6, [3, 27, 54, 29, 12], ⟨148, true, (66543/500000)⟩⟩, ⟨.polynomial 7, [42, 27, 41, 29, 8], ⟨247, true, (22731/200000)⟩⟩]
def state0 : List Endpoint := [⟨247, true, (22731/200000)⟩, ⟨148, true, (66543/500000)⟩, ⟨123, true, (3819/40000)⟩, ⟨127, true, (8699/62500)⟩, ⟨246, true, (75469/500000)⟩, ⟨14, true, (150417/1000000)⟩, ⟨157, false, (194791/500000)⟩, ⟨246, false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [38, 28, 37, 30, 9], ⟨347, true, (22731/200000)⟩⟩, ⟨.polynomial 9, [65, 31, 60, 35, 12], ⟨57, true, (22731/200000)⟩⟩, ⟨.polynomial 10, [37, 32, 36, 33, 13], ⟨157, true, (22731/200000)⟩⟩, ⟨.polynomial 11, [41, 57, 34, 65, 38, 61, 13], ⟨56, true, (104239/1000000)⟩⟩, ⟨.polynomial 12, [39, 53, 1, 64, 38, 57, 17], ⟨137, true, (4419/25000)⟩⟩, ⟨.polynomial 13, [70, 44, 63, 7, 67, 47, 25], ⟨346, true, (6857/40000)⟩⟩, ⟨.polynomial 14, [42, 75, 62, 8, 66, 48, 24], ⟨128, true, (109677/1000000)⟩⟩, ⟨.polynomial 15, [65, 0, 57, 49, 63, 46, 27], ⟨468, true, (174473/1000000)⟩⟩]
def state1 : List Endpoint := [⟨468, true, (174473/1000000)⟩, ⟨128, true, (109677/1000000)⟩, ⟨346, true, (6857/40000)⟩, ⟨137, true, (4419/25000)⟩, ⟨56, true, (104239/1000000)⟩, ⟨157, true, (22731/200000)⟩, ⟨57, true, (22731/200000)⟩, ⟨347, true, (22731/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [59, 1, 57, 47, 58, 11, 28], ⟨678, true, (28317/250000)⟩⟩, ⟨.polynomial 17, [37, 42, 36, 44, 10, 43, 20], ⟨178, true, (21021/200000)⟩⟩, ⟨.polynomial 18, [49, 71, 64, 55, 78, 5, 30], ⟨367, true, (14719/125000)⟩⟩, ⟨.polynomial 19, [49, 34, 42, 43, 46, 3, 21], ⟨568, true, (14369/100000)⟩⟩, ⟨.polynomial 20, [80, 70, 16], ⟨24, true, (168469/500000)⟩⟩, ⟨.polynomial 21, [75, 71, 7], ⟨34, true, (14297/40000)⟩⟩, ⟨.polynomial 22, [76, 65, 3], ⟨37, true, (37969/125000)⟩⟩, ⟨.polynomial 23, [73, 65, 7], ⟨48, true, (360473/1000000)⟩⟩]
def state2 : List Endpoint := [⟨48, true, (360473/1000000)⟩, ⟨37, true, (37969/125000)⟩, ⟨34, true, (14297/40000)⟩, ⟨24, true, (168469/500000)⟩, ⟨568, true, (14369/100000)⟩, ⟨367, true, (14719/125000)⟩, ⟨178, true, (21021/200000)⟩, ⟨678, true, (28317/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [12, 66, 4], ⟨58, true, (340929/1000000)⟩⟩, ⟨.polynomial 25, [68, 67, 8], ⟨78, true, (74817/250000)⟩⟩, ⟨.polynomial 26, [18, 58, 48], ⟨245, true, (59931/200000)⟩⟩, ⟨.polynomial 27, [18, 53, 49], ⟨345, true, (59931/200000)⟩⟩, ⟨.polynomial 28, [50, 48, 17], ⟨145, true, (59931/200000)⟩⟩, ⟨.polynomial 29, [5, 43], ⟨248, true, (58669/500000)⟩⟩, ⟨.polynomial 30, [75, 42], ⟨128, true, (80399/500000)⟩⟩, ⟨.polynomial 31, [5, 42], ⟨278, true, (20203/200000)⟩⟩]
def state3 : List Endpoint := [⟨278, true, (20203/200000)⟩, ⟨128, true, (80399/500000)⟩, ⟨248, true, (58669/500000)⟩, ⟨145, true, (59931/200000)⟩, ⟨345, true, (59931/200000)⟩, ⟨245, true, (59931/200000)⟩, ⟨78, true, (74817/250000)⟩, ⟨58, true, (340929/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [5, 32], ⟨258, true, (77859/500000)⟩⟩, ⟨.polynomial 33, [94], ⟨15, true, (279/1000)⟩⟩, ⟨.polynomial 34, [5], ⟨134, false, (140069/200000)⟩⟩, ⟨.polynomial 35, [7], ⟨135, false, (140069/200000)⟩⟩, ⟨.polynomial 36, [], ⟨458, false, (249/1000)⟩⟩, ⟨.polynomial 37, [], ⟨459, false, (249/1000)⟩⟩, ⟨.polynomial 38, [], ⟨19, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [51, 70, 85, 99, 18, 73], ⟨246, true, (163371/1000000)⟩⟩]
def state4 : List Endpoint := [⟨246, true, (163371/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨135, false, (140069/200000)⟩, ⟨134, false, (140069/200000)⟩, ⟨15, true, (279/1000)⟩, ⟨258, true, (77859/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨246, true, (163371/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨135, false, (140069/200000)⟩, ⟨134, false, (140069/200000)⟩, ⟨15, true, (279/1000)⟩, ⟨258, true, (77859/500000)⟩, ⟨278, true, (20203/200000)⟩, ⟨128, true, (80399/500000)⟩, ⟨248, true, (58669/500000)⟩, ⟨145, true, (59931/200000)⟩, ⟨345, true, (59931/200000)⟩, ⟨245, true, (59931/200000)⟩, ⟨78, true, (74817/250000)⟩, ⟨58, true, (340929/1000000)⟩, ⟨48, true, (360473/1000000)⟩, ⟨37, true, (37969/125000)⟩, ⟨34, true, (14297/40000)⟩, ⟨178, true, (21021/200000)⟩, ⟨137, true, (4419/25000)⟩, ⟨56, true, (104239/1000000)⟩, ⟨57, true, (22731/200000)⟩, ⟨347, true, (22731/200000)⟩, ⟨123, true, (3819/40000)⟩, ⟨157, false, (194791/500000)⟩, ⟨246, false, (63/125)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 27, 28, 30, 31, 34, 38, 39, 41, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 66, 67, 68, 69, 71, 72, 73, 74, 76, 77, 79, 80, 82, 84, 85, 86, 89, 90, 92, 94, 95, 96, 98, 100, 101, 103] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [36, 50, 61, 69, 18, 57, 49], ⟨346, true, (44171/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [37, 51, 62, 70, 68, 57, 48], ⟨356, true, (23523/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [38, 52, 63, 71, 19, 57, 22], ⟨367, true, (39049/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [39, 53, 64, 72, 18, 10, 44], ⟨568, true, (199139/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 1,8, true⟩, [40, 54, 65, 73, 64, 13], ⟨168, true, (94371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [41, 55, 66, 74, 19, 13, 24], ⟨678, true, (144433/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [41, 5, 69, 71, 12, 53, 17], ⟨156, true, (297401/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, true⟩, [38, 52, 29, 69, 45, 44], ⟨27, false, (597/1000)⟩⟩]
def state5 : List Endpoint := [⟨27, false, (597/1000)⟩, ⟨156, true, (297401/1000000)⟩, ⟨678, true, (144433/1000000)⟩, ⟨168, true, (94371/1000000)⟩, ⟨568, true, (199139/1000000)⟩, ⟨367, true, (39049/250000)⟩, ⟨356, true, (23523/100000)⟩, ⟨346, true, (44171/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [37, 3, 66, 69, 79, 32, 62], ⟨236, true, (18661/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, true⟩, [37, 54, 55, 32, 44, 43], ⟨37, false, (72887/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [38, 55, 56, 33, 34, 63, 62], ⟨127, true, (179377/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [39, 56, 57, 34, 58, 22], ⟨157, true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [39, 0, 55, 57, 75, 33, 73], ⟨67, true, (18963/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [40, 1, 56, 58, 70, 69, 37], ⟨237, true, (93399/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [41, 2, 57, 59, 27, 67], ⟨247, true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [42, 3, 58, 60, 27, 64], ⟨347, true, (1828/15625)⟩⟩]
def state6 : List Endpoint := [⟨347, true, (1828/15625)⟩, ⟨247, true, (1828/15625)⟩, ⟨237, true, (93399/1000000)⟩, ⟨67, true, (18963/200000)⟩, ⟨157, true, (1828/15625)⟩, ⟨127, true, (179377/1000000)⟩, ⟨37, false, (72887/100000)⟩, ⟨236, true, (18661/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 39, [22, 41], ⟨17, true, (110117/500000)⟩⟩, ⟨.polynomial 40, [28, 20], ⟨158, true, (129657/500000)⟩⟩, ⟨.polynomial 0, [87, 81, 18], ⟨24, true, (349371/1000000)⟩⟩, ⟨.polynomial 41, [84, 82, 18], ⟨34, true, (81371/200000)⟩⟩, ⟨.polynomial 42, [85, 41, 18], ⟨35, true, (432469/1000000)⟩⟩, ⟨.polynomial 43, [86, 8, 18], ⟨37, true, (344011/1000000)⟩⟩, ⟨.polynomial 44, [43, 80, 18], ⟨58, true, (198189/500000)⟩⟩, ⟨.polynomial 45, [10, 81, 17], ⟨78, true, (41531/125000)⟩⟩]
def state7 : List Endpoint := [⟨78, true, (41531/125000)⟩, ⟨58, true, (198189/500000)⟩, ⟨37, true, (344011/1000000)⟩, ⟨35, true, (432469/1000000)⟩, ⟨34, true, (81371/200000)⟩, ⟨24, true, (349371/1000000)⟩, ⟨158, true, (129657/500000)⟩, ⟨17, true, (110117/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 46, [9, 75, 69], ⟨245, true, (18937/62500)⟩⟩, ⟨.polynomial 47, [9, 71, 70], ⟨345, true, (18937/62500)⟩⟩, ⟨.polynomial 1, [71, 69, 14], ⟨145, true, (18937/62500)⟩⟩, ⟨.polynomial 3, [8, 77, 96, 80, 63], ⟨246, true, (166039/1000000)⟩⟩, ⟨.polynomial 5, [85, 78, 19, 81, 54], ⟨123, true, (23933/250000)⟩⟩, ⟨.polynomial 48, [86, 76, 0, 3, 34], ⟨235, true, (3911/40000)⟩⟩, ⟨.polynomial 7, [5, 73, 83, 75, 57], ⟨247, true, (117531/1000000)⟩⟩, ⟨.polynomial 8, [5, 74, 80, 76, 58], ⟨347, true, (117531/1000000)⟩⟩]
def state8 : List Endpoint := [⟨347, true, (117531/1000000)⟩, ⟨247, true, (117531/1000000)⟩, ⟨235, true, (3911/40000)⟩, ⟨123, true, (23933/250000)⟩, ⟨246, true, (166039/1000000)⟩, ⟨145, true, (18937/62500)⟩, ⟨345, true, (18937/62500)⟩, ⟨245, true, (18937/62500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨347, true, (117531/1000000)⟩, ⟨247, true, (117531/1000000)⟩, ⟨235, true, (3911/40000)⟩, ⟨123, true, (23933/250000)⟩, ⟨246, true, (166039/1000000)⟩, ⟨145, true, (18937/62500)⟩, ⟨345, true, (18937/62500)⟩, ⟨78, true, (41531/125000)⟩, ⟨58, true, (198189/500000)⟩, ⟨37, true, (344011/1000000)⟩, ⟨35, true, (432469/1000000)⟩, ⟨34, true, (81371/200000)⟩, ⟨158, true, (129657/500000)⟩, ⟨17, true, (110117/500000)⟩, ⟨237, true, (93399/1000000)⟩, ⟨67, true, (18963/200000)⟩, ⟨127, true, (179377/1000000)⟩, ⟨37, false, (72887/100000)⟩, ⟨236, true, (18661/200000)⟩, ⟨27, false, (597/1000)⟩, ⟨156, true, (297401/1000000)⟩, ⟨356, true, (23523/100000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨135, false, (140069/200000)⟩, ⟨134, false, (140069/200000)⟩, ⟨15, true, (279/1000)⟩, ⟨128, true, (80399/500000)⟩, ⟨248, true, (58669/500000)⟩, ⟨48, true, (360473/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 18, 19, 21, 22, 23, 24, 25, 30, 33, 34, 35, 36, 37, 38, 41, 42, 48, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 89, 90, 91, 93, 95, 96, 97, 98, 100, 101, 102, 103] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 10, [49, 47, 48, 5, 32], ⟨157, true, (117531/1000000)⟩⟩, ⟨.polynomial 49, [64, 6, 28, 52, 26], ⟨14, true, (144891/500000)⟩⟩, ⟨.polynomial 11, [8, 61, 7, 64, 51, 62, 28], ⟨56, true, (34207/250000)⟩⟩, ⟨.polynomial 15, [63, 31, 60, 57, 33, 55, 42], ⟨468, true, (8117/40000)⟩⟩, ⟨.polynomial 16, [19, 32, 11, 56, 61, 20, 43], ⟨678, true, (144961/1000000)⟩⟩, ⟨.polynomial 50, [15, 57, 54, 70, 32, 23, 41], ⟨256, true, (40047/250000)⟩⟩, ⟨.polynomial 51, [12, 34, 11, 61, 55, 35, 32], ⟨258, true, (180909/1000000)⟩⟩, ⟨.polynomial 52, [12, 16, 34, 7, 5, 55, 41], ⟨137, true, (118821/500000)⟩⟩]
def state9 : List Endpoint := [⟨137, true, (118821/500000)⟩, ⟨258, true, (180909/1000000)⟩, ⟨256, true, (40047/250000)⟩, ⟨678, true, (144961/1000000)⟩, ⟨468, true, (8117/40000)⟩, ⟨56, true, (34207/250000)⟩, ⟨14, true, (144891/500000)⟩, ⟨157, true, (117531/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [18, 53, 35, 8, 71, 55, 33], ⟨47, true, (70649/500000)⟩⟩, ⟨.polynomial 54, [20, 8, 7, 57, 72, 56, 35], ⟨57, true, (143807/1000000)⟩⟩, ⟨.polynomial 55, [77, 30, 12, 69, 20, 62, 50], ⟨136, true, (1743/15625)⟩⟩, ⟨.polynomial 56, [4, 70, 19, 63, 75, 31, 51], ⟨168, true, (29473/250000)⟩⟩, ⟨.polynomial 57, [58, 25, 20, 57, 42, 11, 46], ⟨178, true, (144509/1000000)⟩⟩, ⟨.polynomial 20, [78, 73, 17], ⟨24, true, (352039/1000000)⟩⟩, ⟨.polynomial 58, [79, 11, 8], ⟨25, true, (6094/15625)⟩⟩, ⟨.polynomial 59, [77, 12, 36], ⟨35, true, (232529/500000)⟩⟩]
def state10 : List Endpoint := [⟨35, true, (232529/500000)⟩, ⟨25, true, (6094/15625)⟩, ⟨24, true, (352039/1000000)⟩, ⟨178, true, (144509/1000000)⟩, ⟨168, true, (29473/250000)⟩, ⟨136, true, (1743/15625)⟩, ⟨57, true, (143807/1000000)⟩, ⟨47, true, (70649/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 60, [78, 75, 5], ⟨13, true, (18597/62500)⟩⟩, ⟨.polynomial 61, [8, 7, 64], ⟨45, true, (75621/200000)⟩⟩, ⟨.polynomial 62, [0, 51, 42], ⟨48, false, (74739/100000)⟩⟩, ⟨.polynomial 23, [79, 76, 15], ⟨48, true, (15557/40000)⟩⟩, ⟨.polynomial 63, [79, 77, 8], ⟨18, true, (75973/250000)⟩⟩, ⟨.polynomial 25, [36, 78, 16], ⟨78, true, (41597/125000)⟩⟩, ⟨.polynomial 26, [23, 75, 69], ⟨245, true, (303531/1000000)⟩⟩, ⟨.polynomial 27, [23, 71, 70], ⟨345, true, (303531/1000000)⟩⟩]
def state11 : List Endpoint := [⟨345, true, (303531/1000000)⟩, ⟨245, true, (303531/1000000)⟩, ⟨78, true, (41597/125000)⟩, ⟨18, true, (75973/250000)⟩, ⟨48, true, (15557/40000)⟩, ⟨48, false, (74739/100000)⟩, ⟨45, true, (75621/200000)⟩, ⟨13, true, (18597/62500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 28, [71, 69, 23], ⟨145, true, (303531/1000000)⟩⟩, ⟨.polynomial 64, [49], ⟨58, true, (99/200)⟩⟩, ⟨.polynomial 65, [50], ⟨358, true, (1/5)⟩⟩, ⟨.polynomial 66, [50], ⟨149, true, (1/5)⟩⟩, ⟨.polynomial 29, [8, 69], ⟨248, true, (633/5000)⟩⟩, ⟨.polynomial 30, [8, 68], ⟨128, true, (21893/125000)⟩⟩, ⟨.polynomial 31, [8, 49], ⟨278, true, (5543/40000)⟩⟩, ⟨.polynomial 32, [8, 55], ⟨258, true, (229651/1000000)⟩⟩]
def state12 : List Endpoint := [⟨258, true, (229651/1000000)⟩, ⟨278, true, (5543/40000)⟩, ⟨128, true, (21893/125000)⟩, ⟨248, true, (633/5000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨58, true, (99/200)⟩, ⟨145, true, (303531/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 34, [7], ⟨134, false, (696469/1000000)⟩⟩, ⟨.polynomial 35, [9], ⟨135, false, (696469/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [73, 86, 93, 99, 20, 88], ⟨246, true, (166611/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [74, 87, 94, 100, 46, 91, 86], ⟨346, true, (115731/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [75, 88, 95, 101, 20, 38, 85], ⟨356, true, (246677/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [76, 89, 96, 102, 46, 51, 29], ⟨367, true, (89063/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [77, 90, 97, 103, 12, 6, 50], ⟨568, true, (146477/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [78, 91, 98, 104, 17, 8, 26], ⟨678, true, (181519/1000000)⟩⟩]
def state13 : List Endpoint := [⟨678, true, (181519/1000000)⟩, ⟨568, true, (146477/500000)⟩, ⟨367, true, (89063/500000)⟩, ⟨356, true, (246677/1000000)⟩, ⟨346, true, (115731/500000)⟩, ⟨246, true, (166611/1000000)⟩, ⟨135, false, (696469/1000000)⟩, ⟨134, false, (696469/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨678, true, (181519/1000000)⟩, ⟨568, true, (146477/500000)⟩, ⟨367, true, (89063/500000)⟩, ⟨356, true, (246677/1000000)⟩, ⟨346, true, (115731/500000)⟩, ⟨246, true, (166611/1000000)⟩, ⟨135, false, (696469/1000000)⟩, ⟨134, false, (696469/1000000)⟩, ⟨258, true, (229651/1000000)⟩, ⟨128, true, (21893/125000)⟩, ⟨248, true, (633/5000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨145, true, (303531/1000000)⟩, ⟨345, true, (303531/1000000)⟩, ⟨245, true, (303531/1000000)⟩, ⟨48, true, (15557/40000)⟩, ⟨48, false, (74739/100000)⟩, ⟨13, true, (18597/62500)⟩, ⟨25, true, (6094/15625)⟩, ⟨47, true, (70649/500000)⟩, ⟨468, true, (8117/40000)⟩, ⟨56, true, (34207/250000)⟩, ⟨14, true, (144891/500000)⟩, ⟨347, true, (117531/1000000)⟩, ⟨235, true, (3911/40000)⟩, ⟨123, true, (23933/250000)⟩, ⟨37, false, (72887/100000)⟩, ⟨27, false, (597/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 20, 21, 23, 25, 31, 36, 37, 38, 40, 42, 43, 57, 59, 62, 64, 67, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 105, 106, 107] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [39, 4, 61, 63, 31, 50, 13], ⟨156, true, (29783/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [18, 22, 59, 62, 43, 11], ⟨246, false, (50253/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [36, 3, 60, 24, 68, 27, 58], ⟨236, true, (46753/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [36, 51, 52, 27, 21, 26, 34], ⟨17, true, (283739/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [37, 52, 53, 28, 54, 17], ⟨157, true, (58809/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [37, 0, 51, 53, 66, 27, 65], ⟨67, true, (100081/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [38, 1, 52, 54, 63, 31, 32], ⟨237, true, (23553/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [39, 2, 53, 55, 22, 62], ⟨247, true, (58809/500000)⟩⟩]
def state14 : List Endpoint := [⟨247, true, (58809/500000)⟩, ⟨237, true, (23553/250000)⟩, ⟨67, true, (100081/1000000)⟩, ⟨157, true, (58809/500000)⟩, ⟨17, true, (283739/1000000)⟩, ⟨236, true, (46753/500000)⟩, ⟨246, false, (50253/100000)⟩, ⟨156, true, (29783/100000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [40, 3, 54, 56, 22, 60], ⟨347, true, (58809/500000)⟩⟩, ⟨.polynomial 0, [73, 70, 14], ⟨24, true, (352611/1000000)⟩⟩, ⟨.polynomial 41, [73, 71, 14], ⟨34, true, (208731/500000)⟩⟩, ⟨.polynomial 42, [74, 33, 14], ⟨35, true, (95301/200000)⟩⟩, ⟨.polynomial 43, [75, 6, 14], ⟨37, true, (371207/1000000)⟩⟩, ⟨.polynomial 44, [35, 71, 14], ⟨58, true, (261391/500000)⟩⟩, ⟨.polynomial 45, [8, 72, 14], ⟨78, true, (1873/5000)⟩⟩, ⟨.polynomial 46, [7, 69, 63], ⟨245, true, (151809/500000)⟩⟩]
def state15 : List Endpoint := [⟨245, true, (151809/500000)⟩, ⟨78, true, (1873/5000)⟩, ⟨58, true, (261391/500000)⟩, ⟨37, true, (371207/1000000)⟩, ⟨35, true, (95301/200000)⟩, ⟨34, true, (208731/500000)⟩, ⟨24, true, (352611/1000000)⟩, ⟨347, true, (58809/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 47, [7, 65, 64], ⟨345, true, (151809/500000)⟩⟩, ⟨.polynomial 1, [65, 63, 12], ⟨145, true, (151809/500000)⟩⟩, ⟨.polynomial 67, [84, 4, 37, 80, 56], ⟨28, true, (24213/250000)⟩⟩, ⟨.polynomial 3, [9, 72, 83, 74, 59], ⟨246, true, (83367/500000)⟩⟩, ⟨.polynomial 5, [77, 73, 17, 75, 18], ⟨123, true, (48091/500000)⟩⟩, ⟨.polynomial 68, [87, 33, 9, 77, 57], ⟨235, true, (54653/500000)⟩⟩, ⟨.polynomial 69, [11, 70, 42, 5, 57], ⟨347, true, (118441/1000000)⟩⟩, ⟨.polynomial 7, [7, 69, 78, 71, 55], ⟨247, true, (1838/15625)⟩⟩]
def state16 : List Endpoint := [⟨247, true, (1838/15625)⟩, ⟨347, true, (118441/1000000)⟩, ⟨235, true, (54653/500000)⟩, ⟨123, true, (48091/500000)⟩, ⟨246, true, (83367/500000)⟩, ⟨28, true, (24213/250000)⟩, ⟨145, true, (151809/500000)⟩, ⟨345, true, (151809/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 70, [55, 71, 10, 6, 59], ⟨158, true, (133821/500000)⟩⟩, ⟨.polynomial 10, [75, 73, 74, 7, 58], ⟨157, true, (1838/15625)⟩⟩, ⟨.polynomial 49, [44, 8, 57, 78, 32], ⟨14, true, (299733/1000000)⟩⟩, ⟨.polynomial 71, [6, 49, 80, 15, 24, 58, 68], ⟨136, true, (60553/500000)⟩⟩, ⟨.polynomial 11, [11, 88, 10, 91, 78, 89, 35], ⟨56, true, (137757/1000000)⟩⟩, ⟨.polynomial 15, [90, 38, 87, 84, 45, 82, 69], ⟨468, true, (53027/250000)⟩⟩, ⟨.polynomial 50, [18, 83, 80, 94, 61, 27, 67], ⟨256, true, (83239/500000)⟩⟩, ⟨.polynomial 72, [43, 95, 17, 28, 93, 0, 69], ⟨268, true, (1479/15625)⟩⟩]
def state17 : List Endpoint := [⟨268, true, (1479/15625)⟩, ⟨256, true, (83239/500000)⟩, ⟨468, true, (53027/250000)⟩, ⟨56, true, (137757/1000000)⟩, ⟨136, true, (60553/500000)⟩, ⟨14, true, (299733/1000000)⟩, ⟨157, true, (1838/15625)⟩, ⟨158, true, (133821/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 53, [20, 78, 63, 9, 50, 80, 38], ⟨47, true, (75403/500000)⟩⟩, ⟨.polynomial 54, [22, 7, 6, 82, 51, 81, 40], ⟨57, true, (18783/125000)⟩⟩, ⟨.polynomial 56, [42, 94, 20, 87, 15, 33, 75], ⟨168, true, (143219/1000000)⟩⟩, ⟨.polynomial 73, [24, 9, 18, 31, 23, 81, 70], ⟨137, true, (130123/500000)⟩⟩, ⟨.polynomial 57, [83, 32, 22, 82, 52, 10, 71], ⟨178, true, (175009/1000000)⟩⟩, ⟨.polynomial 20, [101, 98, 17], ⟨24, true, (176367/500000)⟩⟩, ⟨.polynomial 59, [101, 9, 41], ⟨35, true, (238717/500000)⟩⟩, ⟨.polynomial 60, [102, 99, 11], ⟨13, true, (153553/500000)⟩⟩]
def state18 : List Endpoint := [⟨13, true, (153553/500000)⟩, ⟨35, true, (238717/500000)⟩, ⟨24, true, (176367/500000)⟩, ⟨178, true, (175009/1000000)⟩, ⟨137, true, (130123/500000)⟩, ⟨168, true, (143219/1000000)⟩, ⟨57, true, (18783/125000)⟩, ⟨47, true, (75403/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨13, true, (153553/500000)⟩, ⟨35, true, (238717/500000)⟩, ⟨24, true, (176367/500000)⟩, ⟨178, true, (175009/1000000)⟩, ⟨137, true, (130123/500000)⟩, ⟨168, true, (143219/1000000)⟩, ⟨57, true, (18783/125000)⟩, ⟨47, true, (75403/500000)⟩, ⟨268, true, (1479/15625)⟩, ⟨256, true, (83239/500000)⟩, ⟨468, true, (53027/250000)⟩, ⟨56, true, (137757/1000000)⟩, ⟨136, true, (60553/500000)⟩, ⟨14, true, (299733/1000000)⟩, ⟨157, true, (1838/15625)⟩, ⟨158, true, (133821/500000)⟩, ⟨247, true, (1838/15625)⟩, ⟨347, true, (118441/1000000)⟩, ⟨235, true, (54653/500000)⟩, ⟨78, true, (1873/5000)⟩, ⟨37, true, (371207/1000000)⟩, ⟨34, true, (208731/500000)⟩, ⟨237, true, (23553/250000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨48, true, (15557/40000)⟩, ⟨37, false, (72887/100000)⟩, ⟨27, false, (597/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 25, 27, 29, 33, 51, 52, 56, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 61, [7, 6, 47], ⟨45, true, (39407/100000)⟩⟩, ⟨.polynomial 62, [0, 26, 30], ⟨58, true, (106799/200000)⟩⟩, ⟨.polynomial 62, [1, 35, 31], ⟨48, false, (29257/40000)⟩⟩, ⟨.polynomial 23, [63, 60, 13], ⟨48, true, (99527/250000)⟩⟩, ⟨.polynomial 63, [63, 61, 9], ⟨18, true, (329219/1000000)⟩⟩, ⟨.polynomial 26, [21, 58, 52], ⟨245, true, (18977/62500)⟩⟩, ⟨.polynomial 27, [23, 54, 53], ⟨345, true, (304441/1000000)⟩⟩, ⟨.polynomial 28, [54, 52, 21], ⟨145, true, (18977/62500)⟩⟩]
def state19 : List Endpoint := [⟨145, true, (18977/62500)⟩, ⟨345, true, (304441/1000000)⟩, ⟨245, true, (18977/62500)⟩, ⟨18, true, (329219/1000000)⟩, ⟨48, true, (99527/250000)⟩, ⟨48, false, (29257/40000)⟩, ⟨58, true, (106799/200000)⟩, ⟨45, true, (39407/100000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 29, [4, 49], ⟨248, true, (129589/1000000)⟩⟩, ⟨.polynomial 30, [4, 48], ⟨128, true, (189741/1000000)⟩⟩, ⟨.polynomial 31, [29, 37], ⟨278, true, (155991/1000000)⟩⟩, ⟨.polynomial 32, [5, 40], ⟨258, true, (229727/1000000)⟩⟩, ⟨.polynomial 34, [4], ⟨134, false, (43523/62500)⟩⟩, ⟨.polynomial 35, [6], ⟨135, false, (695559/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,1, true⟩, [54, 23, 25, 77, 78, 44], ⟨16, true, (46653/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [54, 67, 0, 78, 17, 69], ⟨246, true, (4169/25000)⟩⟩]
def state20 : List Endpoint := [⟨246, true, (4169/25000)⟩, ⟨16, true, (46653/500000)⟩, ⟨135, false, (695559/1000000)⟩, ⟨134, false, (43523/62500)⟩, ⟨258, true, (229727/1000000)⟩, ⟨278, true, (155991/1000000)⟩, ⟨128, true, (189741/1000000)⟩, ⟨248, true, (129589/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [55, 68, 1, 79, 37, 72, 67], ⟨346, true, (116869/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [56, 69, 2, 80, 18, 35, 66], ⟨356, true, (51183/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [57, 70, 3, 81, 38, 40, 22], ⟨367, true, (47319/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, false⟩, [58, 71, 4, 82, 26, 35, 64], ⟨467, true, (55353/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [59, 72, 5, 83, 26, 73, 34], ⟨567, true, (110573/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [60, 73, 6, 84, 19, 9, 36], ⟨568, true, (18947/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [61, 74, 7, 85, 41, 11, 25], ⟨678, true, (10349/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, false⟩, [57, 70, 29, 30, 44, 16], ⟨347, true, (24561/200000)⟩⟩]
def state21 : List Endpoint := [⟨347, true, (24561/200000)⟩, ⟨678, true, (10349/50000)⟩, ⟨568, true, (18947/62500)⟩, ⟨567, true, (110573/1000000)⟩, ⟨467, true, (55353/500000)⟩, ⟨367, true, (47319/250000)⟩, ⟨356, true, (51183/200000)⟩, ⟨346, true, (116869/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [21, 34, 81, 84, 65, 15], ⟨246, false, (249029/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,5, true⟩, [22, 35, 82, 85, 59, 54], ⟨456, false, (109239/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [59, 4, 83, 37, 91, 44, 81], ⟨236, true, (9473/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [59, 74, 75, 3, 27, 40, 57], ⟨17, true, (286891/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [60, 75, 76, 4, 77, 20], ⟨157, true, (23527/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [60, 0, 74, 76, 89, 40, 14], ⟨67, true, (100281/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [61, 1, 75, 77, 24, 84], ⟨247, true, (23527/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [5, 10, 11, 78, 87, 49, 4], ⟨237, true, (96599/1000000)⟩⟩]
def state22 : List Endpoint := [⟨237, true, (96599/1000000)⟩, ⟨247, true, (23527/200000)⟩, ⟨67, true, (100281/1000000)⟩, ⟨157, true, (23527/200000)⟩, ⟨17, true, (286891/1000000)⟩, ⟨236, true, (9473/100000)⟩, ⟨456, false, (109239/200000)⟩, ⟨246, false, (249029/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨237, true, (96599/1000000)⟩, ⟨247, true, (23527/200000)⟩, ⟨67, true, (100281/1000000)⟩, ⟨157, true, (23527/200000)⟩, ⟨17, true, (286891/1000000)⟩, ⟨236, true, (9473/100000)⟩, ⟨246, false, (249029/500000)⟩, ⟨347, true, (24561/200000)⟩, ⟨678, true, (10349/50000)⟩, ⟨367, true, (47319/250000)⟩, ⟨356, true, (51183/200000)⟩, ⟨346, true, (116869/500000)⟩, ⟨246, true, (4169/25000)⟩, ⟨16, true, (46653/500000)⟩, ⟨135, false, (695559/1000000)⟩, ⟨134, false, (43523/62500)⟩, ⟨128, true, (189741/1000000)⟩, ⟨48, true, (99527/250000)⟩, ⟨58, true, (106799/200000)⟩, ⟨47, true, (75403/500000)⟩, ⟨268, true, (1479/15625)⟩, ⟨56, true, (137757/1000000)⟩, ⟨136, true, (60553/500000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨37, false, (72887/100000)⟩, ⟨27, false, (597/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 22, 28, 30, 39, 40, 43, 44, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 97] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 0, [61, 58, 12], ⟨24, true, (8819/25000)⟩⟩, ⟨.polynomial 74, [62, 14, 52], ⟨12, true, (139653/500000)⟩⟩, ⟨.polynomial 41, [62, 60, 13], ⟨34, true, (209869/500000)⟩⟩, ⟨.polynomial 42, [63, 24, 13], ⟨35, true, (30417/62500)⟩⟩, ⟨.polynomial 75, [64, 17, 26], ⟨13, true, (76853/250000)⟩⟩, ⟨.polynomial 43, [65, 7, 14], ⟨37, true, (382557/1000000)⟩⟩, ⟨.polynomial 45, [8, 62, 14], ⟨78, true, (400261/1000000)⟩⟩, ⟨.polynomial 46, [8, 59, 53], ⟨245, true, (60727/200000)⟩⟩]
def state23 : List Endpoint := [⟨245, true, (60727/200000)⟩, ⟨78, true, (400261/1000000)⟩, ⟨37, true, (382557/1000000)⟩, ⟨13, true, (76853/250000)⟩, ⟨35, true, (30417/62500)⟩, ⟨34, true, (209869/500000)⟩, ⟨12, true, (139653/500000)⟩, ⟨24, true, (8819/25000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 47, [15, 55, 54], ⟨345, true, (61761/200000)⟩⟩, ⟨.polynomial 1, [55, 53, 12], ⟨145, true, (60727/200000)⟩⟩, ⟨.polynomial 76, [8, 31, 71, 39, 49], ⟨16, true, (93367/1000000)⟩⟩, ⟨.polynomial 3, [10, 62, 72, 64, 49], ⟨246, true, (83383/500000)⟩⟩, ⟨.polynomial 5, [67, 63, 17, 65, 18], ⟨123, true, (98089/1000000)⟩⟩, ⟨.polynomial 68, [75, 37, 9, 67, 47], ⟨235, true, (110949/1000000)⟩⟩, ⟨.polynomial 69, [11, 60, 33, 5, 47], ⟨347, true, (24813/200000)⟩⟩, ⟨.polynomial 70, [44, 60, 33, 5, 48], ⟨158, true, (272589/1000000)⟩⟩]
def state24 : List Endpoint := [⟨158, true, (272589/1000000)⟩, ⟨347, true, (24813/200000)⟩, ⟨235, true, (110949/1000000)⟩, ⟨123, true, (98089/1000000)⟩, ⟨246, true, (83383/500000)⟩, ⟨16, true, (93367/1000000)⟩, ⟨145, true, (60727/200000)⟩, ⟨345, true, (61761/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 49, [11, 6, 45, 66, 30], ⟨14, true, (76109/250000)⟩⟩, ⟨.polynomial 71, [4, 38, 68, 13, 22, 46, 56], ⟨136, true, (61741/500000)⟩⟩, ⟨.polynomial 77, [69, 36, 38, 47, 34, 39, 57], ⟨168, true, (4629/31250)⟩⟩, ⟨.polynomial 11, [10, 8, 9, 79, 67, 77, 34], ⟨56, true, (27727/200000)⟩⟩, ⟨.polynomial 15, [78, 36, 76, 73, 37, 71, 58], ⟨468, true, (217211/1000000)⟩⟩, ⟨.polynomial 50, [17, 72, 69, 82, 50, 26, 56], ⟨256, true, (42107/250000)⟩⟩, ⟨.polynomial 72, [46, 83, 40, 27, 81, 0, 58], ⟨268, true, (19361/200000)⟩⟩, ⟨.polynomial 53, [19, 67, 52, 8, 18, 69, 37], ⟨47, true, (155937/1000000)⟩⟩]
def state25 : List Endpoint := [⟨47, true, (155937/1000000)⟩, ⟨268, true, (19361/200000)⟩, ⟨256, true, (42107/250000)⟩, ⟨468, true, (217211/1000000)⟩, ⟨56, true, (27727/200000)⟩, ⟨168, true, (4629/31250)⟩, ⟨136, true, (61741/500000)⟩, ⟨14, true, (76109/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 54, [21, 27, 7, 71, 19, 70, 39], ⟨57, true, (152617/1000000)⟩⟩, ⟨.polynomial 73, [22, 28, 16, 29, 21, 69, 58], ⟨137, true, (5311/20000)⟩⟩, ⟨.polynomial 57, [71, 30, 44, 70, 43, 29, 59], ⟨178, true, (11157/62500)⟩⟩, ⟨.polynomial 20, [88, 85, 15], ⟨24, true, (176383/500000)⟩⟩, ⟨.polynomial 78, [89, 17, 79], ⟨12, true, (279367/1000000)⟩⟩, ⟨.polynomial 59, [89, 9, 39], ⟨35, true, (9751/20000)⟩⟩, ⟨.polynomial 60, [90, 19, 12], ⟨13, true, (309849/1000000)⟩⟩, ⟨.polynomial 61, [7, 6, 77], ⟨45, true, (200777/500000)⟩⟩]
def state26 : List Endpoint := [⟨45, true, (200777/500000)⟩, ⟨13, true, (309849/1000000)⟩, ⟨35, true, (9751/20000)⟩, ⟨12, true, (279367/1000000)⟩, ⟨24, true, (176383/500000)⟩, ⟨178, true, (11157/62500)⟩, ⟨137, true, (5311/20000)⟩, ⟨57, true, (152617/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 62, [0, 49, 60], ⟨58, true, (275331/500000)⟩⟩, ⟨.polynomial 62, [1, 65, 61], ⟨48, false, (723941/1000000)⟩⟩, ⟨.polynomial 23, [92, 90, 13], ⟨48, true, (403211/1000000)⟩⟩, ⟨.polynomial 63, [24, 91, 16], ⟨18, true, (66899/200000)⟩⟩, ⟨.polynomial 27, [21, 83, 82], ⟨345, true, (62013/200000)⟩⟩, ⟨.polynomial 29, [2, 77], ⟨248, true, (21/160)⟩⟩, ⟨.polynomial 30, [2, 76], ⟨128, true, (96391/500000)⟩⟩, ⟨.polynomial 31, [32, 65], ⟨278, true, (166677/1000000)⟩⟩]
def state27 : List Endpoint := [⟨278, true, (166677/1000000)⟩, ⟨128, true, (96391/500000)⟩, ⟨248, true, (21/160)⟩, ⟨345, true, (62013/200000)⟩, ⟨18, true, (66899/200000)⟩, ⟨48, true, (403211/1000000)⟩, ⟨48, false, (723941/1000000)⟩, ⟨58, true, (275331/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨278, true, (166677/1000000)⟩, ⟨128, true, (96391/500000)⟩, ⟨248, true, (21/160)⟩, ⟨345, true, (62013/200000)⟩, ⟨48, true, (403211/1000000)⟩, ⟨48, false, (723941/1000000)⟩, ⟨58, true, (275331/500000)⟩, ⟨13, true, (309849/1000000)⟩, ⟨35, true, (9751/20000)⟩, ⟨12, true, (279367/1000000)⟩, ⟨24, true, (176383/500000)⟩, ⟨178, true, (11157/62500)⟩, ⟨137, true, (5311/20000)⟩, ⟨57, true, (152617/1000000)⟩, ⟨47, true, (155937/1000000)⟩, ⟨268, true, (19361/200000)⟩, ⟨256, true, (42107/250000)⟩, ⟨468, true, (217211/1000000)⟩, ⟨56, true, (27727/200000)⟩, ⟨136, true, (61741/500000)⟩, ⟨14, true, (76109/250000)⟩, ⟨158, true, (272589/1000000)⟩, ⟨235, true, (110949/1000000)⟩, ⟨145, true, (60727/200000)⟩, ⟨245, true, (60727/200000)⟩, ⟨78, true, (400261/1000000)⟩, ⟨37, true, (382557/1000000)⟩, ⟨34, true, (209869/500000)⟩, ⟨237, true, (96599/1000000)⟩, ⟨157, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨37, false, (72887/100000)⟩, ⟨27, false, (597/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 30, 32, 33, 34, 37, 40, 43, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 32, [24, 35], ⟨258, true, (229729/1000000)⟩⟩, ⟨.polynomial 33, [10], ⟨15, true, (279367/1000000)⟩⟩, ⟨.polynomial 34, [25], ⟨134, false, (139273/200000)⟩⟩, ⟨.polynomial 35, [6], ⟨135, false, (137987/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,1, true⟩, [49, 20, 22, 71, 13, 2], ⟨16, true, (11723/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [49, 62, 0, 72, 15, 64], ⟨246, true, (166767/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [50, 63, 1, 73, 33, 67, 62], ⟨346, true, (117113/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [51, 64, 2, 74, 15, 29, 61], ⟨356, true, (259023/1000000)⟩⟩]
def state28 : List Endpoint := [⟨356, true, (259023/1000000)⟩, ⟨346, true, (117113/500000)⟩, ⟨246, true, (166767/1000000)⟩, ⟨16, true, (11723/125000)⟩, ⟨135, false, (137987/200000)⟩, ⟨134, false, (139273/200000)⟩, ⟨15, true, (279367/1000000)⟩, ⟨258, true, (229729/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [52, 65, 3, 75, 34, 36, 20], ⟨367, true, (194213/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [53, 66, 4, 76, 15, 8, 30], ⟨568, true, (307791/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [54, 67, 5, 77, 35, 10, 21], ⟨678, true, (109669/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [50, 63, 24, 25, 79, 72, 33], ⟨237, true, (3033/31250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, false⟩, [51, 64, 25, 26, 39, 15], ⟨347, true, (63323/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [18, 30, 75, 77, 59, 15], ⟨246, false, (24793/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [52, 4, 76, 32, 82, 36, 74], ⟨236, true, (11863/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [52, 67, 68, 2, 22, 35, 13], ⟨17, true, (144171/500000)⟩⟩]
def state29 : List Endpoint := [⟨17, true, (144171/500000)⟩, ⟨236, true, (11863/125000)⟩, ⟨246, false, (24793/50000)⟩, ⟨347, true, (63323/500000)⟩, ⟨237, true, (3033/31250)⟩, ⟨678, true, (109669/500000)⟩, ⟨568, true, (307791/1000000)⟩, ⟨367, true, (194213/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [52, 45, 66, 68, 80, 34, 11], ⟨67, true, (201/2000)⟩⟩, ⟨.polynomial 0, [84, 81, 11], ⟨24, true, (352767/1000000)⟩⟩, ⟨.polynomial 74, [85, 13, 75], ⟨12, true, (34973/125000)⟩⟩, ⟨.polynomial 41, [85, 83, 12], ⟨34, true, (210113/500000)⟩⟩, ⟨.polynomial 42, [86, 38, 12], ⟨35, true, (245329/500000)⟩⟩, ⟨.polynomial 75, [87, 16, 40], ⟨13, true, (155133/500000)⟩⟩, ⟨.polynomial 43, [88, 5, 13], ⟨37, true, (387713/1000000)⟩⟩, ⟨.polynomial 45, [6, 85, 12], ⟨78, true, (206419/500000)⟩⟩]
def state30 : List Endpoint := [⟨78, true, (206419/500000)⟩, ⟨37, true, (387713/1000000)⟩, ⟨13, true, (155133/500000)⟩, ⟨35, true, (245329/500000)⟩, ⟨34, true, (210113/500000)⟩, ⟨12, true, (34973/125000)⟩, ⟨24, true, (352767/1000000)⟩, ⟨67, true, (201/2000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 47, [11, 77, 76], ⟨345, true, (156323/500000)⟩⟩, ⟨.polynomial 76, [6, 43, 92, 23, 70], ⟨16, true, (23467/250000)⟩⟩, ⟨.polynomial 5, [87, 83, 11, 85, 12], ⟨123, true, (6167/62500)⟩⟩, ⟨.polynomial 68, [95, 58, 6, 87, 67], ⟨235, true, (111593/1000000)⟩⟩, ⟨.polynomial 69, [8, 80, 42, 3, 67], ⟨347, true, (25459/200000)⟩⟩, ⟨.polynomial 70, [27, 80, 35, 52, 68], ⟨158, true, (279973/1000000)⟩⟩, ⟨.polynomial 49, [8, 53, 28, 86, 26], ⟨14, true, (771/2500)⟩⟩, ⟨.polynomial 71, [4, 49, 88, 10, 16, 29, 76], ⟨136, true, (62191/500000)⟩⟩]
def state31 : List Endpoint := [⟨136, true, (62191/500000)⟩, ⟨14, true, (771/2500)⟩, ⟨158, true, (279973/1000000)⟩, ⟨347, true, (25459/200000)⟩, ⟨235, true, (111593/1000000)⟩, ⟨123, true, (6167/62500)⟩, ⟨16, true, (23467/250000)⟩, ⟨345, true, (156323/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨136, true, (62191/500000)⟩, ⟨14, true, (771/2500)⟩, ⟨158, true, (279973/1000000)⟩, ⟨347, true, (25459/200000)⟩, ⟨235, true, (111593/1000000)⟩, ⟨16, true, (23467/250000)⟩, ⟨345, true, (156323/500000)⟩, ⟨78, true, (206419/500000)⟩, ⟨37, true, (387713/1000000)⟩, ⟨13, true, (155133/500000)⟩, ⟨35, true, (245329/500000)⟩, ⟨34, true, (210113/500000)⟩, ⟨24, true, (352767/1000000)⟩, ⟨17, true, (144171/500000)⟩, ⟨236, true, (11863/125000)⟩, ⟨237, true, (3033/31250)⟩, ⟨356, true, (259023/1000000)⟩, ⟨135, false, (137987/200000)⟩, ⟨134, false, (139273/200000)⟩, ⟨15, true, (279367/1000000)⟩, ⟨258, true, (229729/1000000)⟩, ⟨128, true, (96391/500000)⟩, ⟨48, true, (403211/1000000)⟩, ⟨58, true, (275331/500000)⟩, ⟨268, true, (19361/200000)⟩, ⟨56, true, (27727/200000)⟩, ⟨145, true, (60727/200000)⟩, ⟨245, true, (60727/200000)⟩, ⟨157, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨37, false, (72887/100000)⟩, ⟨27, false, (597/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 20, 24, 28, 29, 30, 31, 33, 36, 38, 47, 50, 55, 56, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 77, [56, 23, 24, 19, 21, 25, 44], ⟨168, true, (152147/1000000)⟩⟩, ⟨.polynomial 11, [7, 6, 27, 66, 54, 64, 19], ⟨56, true, (223/1600)⟩⟩, ⟨.polynomial 15, [65, 23, 63, 60, 24, 58, 45], ⟨468, true, (218959/1000000)⟩⟩, ⟨.polynomial 50, [13, 59, 56, 69, 22, 17, 43], ⟨256, true, (42279/250000)⟩⟩, ⟨.polynomial 72, [34, 70, 27, 18, 68, 0, 45], ⟨268, true, (24697/250000)⟩⟩, ⟨.polynomial 53, [15, 54, 24, 8, 14, 56, 22], ⟨47, true, (9969/62500)⟩⟩, ⟨.polynomial 54, [17, 34, 7, 58, 15, 57, 24], ⟨57, true, (15361/100000)⟩⟩, ⟨.polynomial 73, [18, 35, 13, 20, 17, 56, 45], ⟨137, true, (10737/40000)⟩⟩]
def state32 : List Endpoint := [⟨137, true, (10737/40000)⟩, ⟨57, true, (15361/100000)⟩, ⟨47, true, (9969/62500)⟩, ⟨268, true, (24697/250000)⟩, ⟨256, true, (42279/250000)⟩, ⟨468, true, (218959/1000000)⟩, ⟨56, true, (223/1600)⟩, ⟨168, true, (152147/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 57, [58, 21, 31, 57, 30, 36, 46], ⟨178, true, (2841/15625)⟩⟩, ⟨.polynomial 78, [75, 14, 65], ⟨12, true, (69967/250000)⟩⟩, ⟨.polynomial 59, [75, 8, 26], ⟨35, true, (245699/500000)⟩⟩, ⟨.polynomial 60, [76, 16, 11], ⟨13, true, (249/800)⟩⟩, ⟨.polynomial 61, [6, 5, 63], ⟨45, true, (203057/500000)⟩⟩, ⟨.polynomial 62, [0, 35, 47], ⟨58, true, (22413/40000)⟩⟩, ⟨.polynomial 62, [1, 51, 48], ⟨48, false, (719381/1000000)⟩⟩, ⟨.polynomial 23, [78, 76, 12], ⟨48, true, (404959/1000000)⟩⟩]
def state33 : List Endpoint := [⟨48, true, (404959/1000000)⟩, ⟨48, false, (719381/1000000)⟩, ⟨58, true, (22413/40000)⟩, ⟨45, true, (203057/500000)⟩, ⟨13, true, (249/800)⟩, ⟨35, true, (245699/500000)⟩, ⟨12, true, (69967/250000)⟩, ⟨178, true, (2841/15625)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 63, [21, 77, 15], ⟨18, true, (67803/200000)⟩⟩, ⟨.polynomial 27, [20, 69, 68], ⟨345, true, (62659/200000)⟩⟩, ⟨.polynomial 29, [2, 63], ⟨248, true, (131819/1000000)⟩⟩, ⟨.polynomial 30, [2, 62], ⟨128, true, (195387/1000000)⟩⟩, ⟨.polynomial 31, [27, 52], ⟨278, true, (85957/500000)⟩⟩, ⟨.polynomial 33, [11], ⟨15, true, (69967/250000)⟩⟩, ⟨.polynomial 35, [4], ⟨135, false, (137341/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,1, true⟩, [67, 19, 21, 89, 13, 1], ⟨16, true, (23563/250000)⟩⟩]
def state34 : List Endpoint := [⟨16, true, (23563/250000)⟩, ⟨135, false, (137341/200000)⟩, ⟨15, true, (69967/250000)⟩, ⟨278, true, (85957/500000)⟩, ⟨128, true, (195387/1000000)⟩, ⟨248, true, (131819/1000000)⟩, ⟨345, true, (62659/200000)⟩, ⟨18, true, (67803/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [67, 80, 0, 90, 35, 84, 79], ⟨346, true, (234331/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [68, 81, 1, 91, 14, 29, 78], ⟨356, true, (260217/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [69, 82, 2, 92, 34, 41, 18], ⟨367, true, (196197/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [70, 83, 3, 93, 13, 47, 29], ⟨568, true, (311449/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [71, 84, 4, 94, 35, 7, 19], ⟨678, true, (225737/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [67, 80, 22, 23, 96, 89, 33], ⟨237, true, (48649/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, false⟩, [68, 81, 23, 24, 42, 57], ⟨247, true, (14717/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, false⟩, [69, 82, 24, 25, 42, 13], ⟨347, true, (64531/500000)⟩⟩]
def state35 : List Endpoint := [⟨347, true, (64531/500000)⟩, ⟨247, true, (14717/125000)⟩, ⟨237, true, (48649/500000)⟩, ⟨678, true, (225737/1000000)⟩, ⟨568, true, (311449/1000000)⟩, ⟨367, true, (196197/1000000)⟩, ⟨356, true, (260217/1000000)⟩, ⟨346, true, (234331/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨347, true, (64531/500000)⟩, ⟨247, true, (14717/125000)⟩, ⟨237, true, (48649/500000)⟩, ⟨678, true, (225737/1000000)⟩, ⟨568, true, (311449/1000000)⟩, ⟨367, true, (196197/1000000)⟩, ⟨356, true, (260217/1000000)⟩, ⟨346, true, (234331/1000000)⟩, ⟨16, true, (23563/250000)⟩, ⟨135, false, (137341/200000)⟩, ⟨15, true, (69967/250000)⟩, ⟨128, true, (195387/1000000)⟩, ⟨248, true, (131819/1000000)⟩, ⟨48, true, (404959/1000000)⟩, ⟨48, false, (719381/1000000)⟩, ⟨58, true, (22413/40000)⟩, ⟨13, true, (249/800)⟩, ⟨47, true, (9969/62500)⟩, ⟨268, true, (24697/250000)⟩, ⟨468, true, (218959/1000000)⟩, ⟨56, true, (223/1600)⟩, ⟨136, true, (62191/500000)⟩, ⟨14, true, (771/2500)⟩, ⟨235, true, (111593/1000000)⟩, ⟨24, true, (352767/1000000)⟩, ⟨134, false, (139273/200000)⟩, ⟨145, true, (60727/200000)⟩, ⟨157, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨37, false, (72887/100000)⟩, ⟨27, false, (597/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 17, 18, 20, 26, 27, 29, 30, 32, 33, 36, 44, 50, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [14, 19, 60, 62, 44, 12], ⟨246, false, (123639/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [37, 5, 61, 21, 67, 24, 59], ⟨236, true, (23743/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [37, 52, 53, 2, 18, 24, 12], ⟨17, true, (72387/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [37, 30, 51, 53, 65, 23, 11], ⟨67, true, (20139/200000)⟩⟩, ⟨.polynomial 74, [69, 12, 59], ⟨12, true, (70063/250000)⟩⟩, ⟨.polynomial 41, [69, 67, 12], ⟨34, true, (420331/1000000)⟩⟩, ⟨.polynomial 42, [70, 26, 12], ⟨35, true, (30787/62500)⟩⟩, ⟨.polynomial 75, [71, 15, 28], ⟨13, true, (155817/500000)⟩⟩]
def state36 : List Endpoint := [⟨13, true, (155817/500000)⟩, ⟨35, true, (30787/62500)⟩, ⟨34, true, (420331/1000000)⟩, ⟨12, true, (70063/250000)⟩, ⟨67, true, (20139/200000)⟩, ⟨17, true, (72387/250000)⟩, ⟨236, true, (23743/250000)⟩, ⟨246, false, (123639/250000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 43, [72, 4, 13], ⟨37, true, (97473/250000)⟩⟩, ⟨.polynomial 45, [5, 69, 12], ⟨78, true, (52429/125000)⟩⟩, ⟨.polynomial 46, [11, 66, 60], ⟨245, true, (37967/125000)⟩⟩, ⟨.polynomial 47, [11, 62, 61], ⟨345, true, (157531/500000)⟩⟩, ⟨.polynomial 76, [7, 32, 77, 22, 55], ⟨16, true, (9433/100000)⟩⟩, ⟨.polynomial 5, [72, 68, 11, 70, 12], ⟨123, true, (98991/1000000)⟩⟩, ⟨.polynomial 68, [80, 43, 7, 72, 52], ⟨235, true, (22381/200000)⟩⟩, ⟨.polynomial 79, [39, 65, 32, 4, 52], ⟨247, true, (368/3125)⟩⟩]
def state37 : List Endpoint := [⟨247, true, (368/3125)⟩, ⟨235, true, (22381/200000)⟩, ⟨123, true, (98991/1000000)⟩, ⟨16, true, (9433/100000)⟩, ⟨345, true, (157531/500000)⟩, ⟨245, true, (37967/125000)⟩, ⟨78, true, (52429/125000)⟩, ⟨37, true, (97473/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 69, [10, 66, 33, 4, 53], ⟨347, true, (32371/250000)⟩⟩, ⟨.polynomial 70, [27, 66, 32, 43, 54], ⟨158, true, (71073/250000)⟩⟩, ⟨.polynomial 49, [10, 44, 28, 72, 27], ⟨14, true, (62153/200000)⟩⟩, ⟨.polynomial 71, [5, 39, 74, 12, 17, 29, 62], ⟨136, true, (124909/1000000)⟩⟩, ⟨.polynomial 77, [75, 35, 38, 30, 31, 40, 63], ⟨168, true, (155057/1000000)⟩⟩, ⟨.polynomial 11, [9, 8, 47, 85, 73, 83, 46], ⟨56, true, (13991/100000)⟩⟩, ⟨.polynomial 15, [84, 33, 82, 79, 35, 77, 64], ⟨468, true, (219893/1000000)⟩⟩, ⟨.polynomial 50, [16, 78, 75, 88, 33, 21, 62], ⟨256, true, (169489/1000000)⟩⟩]
def state38 : List Endpoint := [⟨256, true, (169489/1000000)⟩, ⟨468, true, (219893/1000000)⟩, ⟨56, true, (13991/100000)⟩, ⟨168, true, (155057/1000000)⟩, ⟨136, true, (124909/1000000)⟩, ⟨14, true, (62153/200000)⟩, ⟨158, true, (71073/250000)⟩, ⟨347, true, (32371/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 72, [53, 89, 39, 22, 87, 0, 64], ⟨268, true, (49959/500000)⟩⟩, ⟨.polynomial 53, [18, 73, 35, 8, 17, 75, 34], ⟨47, true, (161687/1000000)⟩⟩, ⟨.polynomial 54, [20, 53, 7, 77, 18, 76, 51], ⟨57, true, (154127/1000000)⟩⟩, ⟨.polynomial 73, [21, 54, 15, 24, 20, 75, 64], ⟨137, true, (33783/125000)⟩⟩, ⟨.polynomial 57, [77, 25, 43, 76, 41, 55, 65], ⟨178, true, (183587/1000000)⟩⟩, ⟨.polynomial 78, [94, 16, 84], ⟨12, true, (28033/100000)⟩⟩, ⟨.polynomial 59, [94, 8, 36], ⟨35, true, (493127/1000000)⟩⟩, ⟨.polynomial 60, [95, 18, 11], ⟨13, true, (312239/1000000)⟩⟩]
def state39 : List Endpoint := [⟨13, true, (312239/1000000)⟩, ⟨35, true, (493127/1000000)⟩, ⟨12, true, (28033/100000)⟩, ⟨178, true, (183587/1000000)⟩, ⟨137, true, (33783/125000)⟩, ⟨57, true, (154127/1000000)⟩, ⟨47, true, (161687/1000000)⟩, ⟨268, true, (49959/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨13, true, (312239/1000000)⟩, ⟨35, true, (493127/1000000)⟩, ⟨12, true, (28033/100000)⟩, ⟨178, true, (183587/1000000)⟩, ⟨137, true, (33783/125000)⟩, ⟨57, true, (154127/1000000)⟩, ⟨47, true, (161687/1000000)⟩, ⟨268, true, (49959/500000)⟩, ⟨256, true, (169489/1000000)⟩, ⟨468, true, (219893/1000000)⟩, ⟨56, true, (13991/100000)⟩, ⟨168, true, (155057/1000000)⟩, ⟨136, true, (124909/1000000)⟩, ⟨14, true, (62153/200000)⟩, ⟨158, true, (71073/250000)⟩, ⟨347, true, (32371/250000)⟩, ⟨247, true, (368/3125)⟩, ⟨235, true, (22381/200000)⟩, ⟨16, true, (9433/100000)⟩, ⟨78, true, (52429/125000)⟩, ⟨37, true, (97473/250000)⟩, ⟨34, true, (420331/1000000)⟩, ⟨237, true, (48649/500000)⟩, ⟨48, true, (404959/1000000)⟩, ⟨24, true, (352767/1000000)⟩, ⟨134, false, (139273/200000)⟩, ⟨145, true, (60727/200000)⟩, ⟨157, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨37, false, (72887/100000)⟩, ⟨27, false, (597/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 23, 26, 34, 45, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 61, [6, 5, 50], ⟨45, true, (204407/500000)⟩⟩, ⟨.polynomial 62, [0, 24, 34], ⟨58, true, (564773/1000000)⟩⟩, ⟨.polynomial 62, [1, 38, 35], ⟨48, false, (716681/1000000)⟩⟩, ⟨.polynomial 23, [65, 63, 12], ⟨48, true, (405893/1000000)⟩⟩, ⟨.polynomial 63, [22, 64, 15], ⟨18, true, (342387/1000000)⟩⟩, ⟨.polynomial 26, [21, 61, 55], ⟨245, true, (3797/12500)⟩⟩, ⟨.polynomial 27, [21, 57, 56], ⟨345, true, (78871/250000)⟩⟩, ⟨.polynomial 29, [3, 51], ⟨248, true, (132123/1000000)⟩⟩]
def state40 : List Endpoint := [⟨248, true, (132123/1000000)⟩, ⟨345, true, (78871/250000)⟩, ⟨245, true, (3797/12500)⟩, ⟨18, true, (342387/1000000)⟩, ⟨48, true, (405893/1000000)⟩, ⟨48, false, (716681/1000000)⟩, ⟨58, true, (564773/1000000)⟩, ⟨45, true, (204407/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 30, [3, 50], ⟨128, true, (19733/100000)⟩⟩, ⟨.polynomial 31, [28, 40], ⟨278, true, (8733/50000)⟩⟩, ⟨.polynomial 32, [4, 43], ⟨258, true, (3591/15625)⟩⟩, ⟨.polynomial 33, [13], ⟨15, true, (28033/100000)⟩⟩, ⟨.polynomial 35, [5], ⟨135, false, (171129/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,1, true⟩, [56, 21, 23, 78, 15, 1], ⟨16, true, (757/8000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [56, 69, 0, 79, 35, 73, 68], ⟨346, true, (234353/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [57, 70, 1, 80, 16, 32, 67], ⟨356, true, (130383/500000)⟩⟩]
def state41 : List Endpoint := [⟨356, true, (130383/500000)⟩, ⟨346, true, (234353/1000000)⟩, ⟨16, true, (757/8000)⟩, ⟨135, false, (171129/250000)⟩, ⟨15, true, (28033/100000)⟩, ⟨258, true, (3591/15625)⟩, ⟨278, true, (8733/50000)⟩, ⟨128, true, (19733/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [58, 71, 2, 81, 36, 38, 20], ⟨367, true, (197197/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [59, 72, 3, 82, 15, 6, 31], ⟨568, true, (39173/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [60, 73, 4, 83, 37, 8, 21], ⟨678, true, (114549/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [56, 69, 24, 25, 85, 78, 36], ⟨237, true, (97429/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, false⟩, [57, 70, 25, 26, 44, 14], ⟨247, true, (59363/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, false⟩, [58, 71, 26, 27, 42, 14], ⟨347, true, (6529/50000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [19, 31, 82, 84, 66, 14], ⟨246, false, (24689/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [59, 5, 83, 33, 89, 40, 81], ⟨236, true, (19001/200000)⟩⟩]
def state42 : List Endpoint := [⟨236, true, (19001/200000)⟩, ⟨246, false, (24689/50000)⟩, ⟨347, true, (6529/50000)⟩, ⟨247, true, (59363/500000)⟩, ⟨237, true, (97429/1000000)⟩, ⟨678, true, (114549/500000)⟩, ⟨568, true, (39173/125000)⟩, ⟨367, true, (197197/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [59, 74, 75, 2, 24, 37, 12], ⟨17, true, (290403/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [59, 52, 73, 75, 87, 35, 11], ⟨67, true, (50421/500000)⟩⟩, ⟨.polynomial 74, [91, 12, 81], ⟨12, true, (449/1600)⟩⟩, ⟨.polynomial 41, [91, 89, 12], ⟨34, true, (420353/1000000)⟩⟩, ⟨.polynomial 42, [92, 38, 12], ⟨35, true, (123419/250000)⟩⟩, ⟨.polynomial 75, [93, 15, 41], ⟨13, true, (156267/500000)⟩⟩, ⟨.polynomial 43, [94, 4, 13], ⟨37, true, (391039/1000000)⟩⟩, ⟨.polynomial 45, [5, 91, 12], ⟨78, true, (21147/50000)⟩⟩]
def state43 : List Endpoint := [⟨78, true, (21147/50000)⟩, ⟨37, true, (391039/1000000)⟩, ⟨13, true, (156267/500000)⟩, ⟨35, true, (123419/250000)⟩, ⟨34, true, (420353/1000000)⟩, ⟨12, true, (449/1600)⟩, ⟨67, true, (50421/500000)⟩, ⟨17, true, (290403/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨78, true, (21147/50000)⟩, ⟨37, true, (391039/1000000)⟩, ⟨13, true, (156267/500000)⟩, ⟨35, true, (123419/250000)⟩, ⟨34, true, (420353/1000000)⟩, ⟨12, true, (449/1600)⟩, ⟨17, true, (290403/1000000)⟩, ⟨236, true, (19001/200000)⟩, ⟨246, false, (24689/50000)⟩, ⟨347, true, (6529/50000)⟩, ⟨247, true, (59363/500000)⟩, ⟨237, true, (97429/1000000)⟩, ⟨356, true, (130383/500000)⟩, ⟨135, false, (171129/250000)⟩, ⟨15, true, (28033/100000)⟩, ⟨128, true, (19733/100000)⟩, ⟨48, true, (405893/1000000)⟩, ⟨58, true, (564773/1000000)⟩, ⟨47, true, (161687/1000000)⟩, ⟨268, true, (49959/500000)⟩, ⟨56, true, (13991/100000)⟩, ⟨24, true, (352767/1000000)⟩, ⟨134, false, (139273/200000)⟩, ⟨145, true, (60727/200000)⟩, ⟨157, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨37, false, (72887/100000)⟩, ⟨27, false, (597/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 16, 19, 20, 23, 28, 30, 38, 39, 42, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 46, [10, 53, 47], ⟨245, true, (152363/500000)⟩⟩, ⟨.polynomial 47, [10, 49, 48], ⟨345, true, (15829/50000)⟩⟩, ⟨.polynomial 76, [7, 22, 64, 16, 42], ⟨16, true, (18937/200000)⟩⟩, ⟨.polynomial 5, [59, 55, 10, 57, 11], ⟨123, true, (3967/40000)⟩⟩, ⟨.polynomial 68, [67, 30, 7, 59, 39], ⟨235, true, (112081/1000000)⟩⟩, ⟨.polynomial 79, [26, 52, 23, 4, 39], ⟨247, true, (14869/125000)⟩⟩, ⟨.polynomial 69, [10, 53, 24, 4, 40], ⟨347, true, (3271/25000)⟩⟩, ⟨.polynomial 70, [21, 53, 24, 30, 41], ⟨158, true, (35789/125000)⟩⟩]
def state44 : List Endpoint := [⟨158, true, (35789/125000)⟩, ⟨347, true, (3271/25000)⟩, ⟨247, true, (14869/125000)⟩, ⟨235, true, (112081/1000000)⟩, ⟨123, true, (3967/40000)⟩, ⟨16, true, (18937/200000)⟩, ⟨345, true, (15829/50000)⟩, ⟨245, true, (152363/500000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 49, [10, 31, 22, 59, 21], ⟨14, true, (78111/250000)⟩⟩, ⟨.polynomial 71, [5, 29, 61, 12, 16, 23, 49], ⟨136, true, (62623/500000)⟩⟩, ⟨.polynomial 77, [62, 27, 29, 24, 25, 30, 50], ⟨168, true, (19591/125000)⟩⟩, ⟨.polynomial 11, [9, 8, 34, 72, 60, 70, 33], ⟨56, true, (140277/1000000)⟩⟩, ⟨.polynomial 15, [71, 27, 69, 66, 28, 64, 51], ⟨468, true, (22051/100000)⟩⟩, ⟨.polynomial 50, [16, 65, 62, 75, 27, 20, 49], ⟨256, true, (169723/1000000)⟩⟩, ⟨.polynomial 72, [40, 76, 31, 21, 74, 0, 51], ⟨268, true, (50223/500000)⟩⟩, ⟨.polynomial 53, [18, 60, 29, 8, 17, 62, 28], ⟨47, true, (40779/250000)⟩⟩]
def state45 : List Endpoint := [⟨47, true, (40779/250000)⟩, ⟨268, true, (50223/500000)⟩, ⟨256, true, (169723/1000000)⟩, ⟨468, true, (22051/100000)⟩, ⟨56, true, (140277/1000000)⟩, ⟨168, true, (19591/125000)⟩, ⟨136, true, (62623/500000)⟩, ⟨14, true, (78111/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 54, [20, 40, 7, 64, 18, 63, 38], ⟨57, true, (6179/40000)⟩⟩, ⟨.polynomial 73, [21, 41, 15, 23, 20, 62, 51], ⟨137, true, (271443/1000000)⟩⟩, ⟨.polynomial 57, [64, 24, 35, 63, 34, 42, 52], ⟨178, true, (184461/1000000)⟩⟩, ⟨.polynomial 78, [81, 16, 71], ⟨12, true, (56137/200000)⟩⟩, ⟨.polynomial 59, [81, 8, 32], ⟨35, true, (494043/1000000)⟩⟩, ⟨.polynomial 60, [82, 18, 11], ⟨13, true, (312931/1000000)⟩⟩, ⟨.polynomial 61, [6, 5, 69], ⟨45, true, (410591/1000000)⟩⟩, ⟨.polynomial 62, [0, 39, 53], ⟨58, true, (141871/250000)⟩⟩]
def state46 : List Endpoint := [⟨58, true, (141871/250000)⟩, ⟨45, true, (410591/1000000)⟩, ⟨13, true, (312931/1000000)⟩, ⟨35, true, (494043/1000000)⟩, ⟨12, true, (56137/200000)⟩, ⟨178, true, (184461/1000000)⟩, ⟨137, true, (271443/1000000)⟩, ⟨57, true, (6179/40000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 62, [1, 57, 54], ⟨48, false, (89363/125000)⟩⟩, ⟨.polynomial 23, [84, 82, 12], ⟨48, true, (40651/100000)⟩⟩, ⟨.polynomial 63, [23, 83, 15], ⟨18, true, (344413/1000000)⟩⟩, ⟨.polynomial 26, [21, 80, 74], ⟨245, true, (38119/125000)⟩⟩, ⟨.polynomial 27, [21, 76, 75], ⟨345, true, (7921/25000)⟩⟩, ⟨.polynomial 29, [3, 70], ⟨248, true, (33081/250000)⟩⟩, ⟨.polynomial 30, [3, 69], ⟨128, true, (99249/500000)⟩⟩, ⟨.polynomial 31, [31, 59], ⟨278, true, (176121/1000000)⟩⟩]
def state47 : List Endpoint := [⟨278, true, (176121/1000000)⟩, ⟨128, true, (99249/500000)⟩, ⟨248, true, (33081/250000)⟩, ⟨345, true, (7921/25000)⟩, ⟨245, true, (38119/125000)⟩, ⟨18, true, (344413/1000000)⟩, ⟨48, true, (40651/100000)⟩, ⟨48, false, (89363/125000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 32, [4, 62], ⟨258, true, (115363/500000)⟩⟩, ⟨.polynomial 33, [13], ⟨15, true, (56137/200000)⟩⟩, ⟨.polynomial 35, [5], ⟨135, false, (17079/25000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,1, true⟩, [75, 21, 23, 97, 15, 1], ⟨16, true, (47447/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [75, 88, 0, 98, 40, 92, 87], ⟨346, true, (117179/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [76, 89, 1, 99, 16, 32, 86], ⟨356, true, (261063/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [77, 90, 2, 100, 39, 49, 20], ⟨367, true, (197771/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [78, 91, 3, 101, 15, 6, 31], ⟨568, true, (157457/500000)⟩⟩]
def state48 : List Endpoint := [⟨568, true, (157457/500000)⟩, ⟨367, true, (197771/1000000)⟩, ⟨356, true, (261063/1000000)⟩, ⟨346, true, (117179/500000)⟩, ⟨16, true, (47447/500000)⟩, ⟨135, false, (17079/25000)⟩, ⟨15, true, (56137/200000)⟩, ⟨258, true, (115363/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨568, true, (157457/500000)⟩, ⟨367, true, (197771/1000000)⟩, ⟨356, true, (261063/1000000)⟩, ⟨346, true, (117179/500000)⟩, ⟨16, true, (47447/500000)⟩, ⟨135, false, (17079/25000)⟩, ⟨15, true, (56137/200000)⟩, ⟨278, true, (176121/1000000)⟩, ⟨128, true, (99249/500000)⟩, ⟨248, true, (33081/250000)⟩, ⟨345, true, (7921/25000)⟩, ⟨245, true, (38119/125000)⟩, ⟨48, true, (40651/100000)⟩, ⟨48, false, (89363/125000)⟩, ⟨58, true, (141871/250000)⟩, ⟨13, true, (312931/1000000)⟩, ⟨178, true, (184461/1000000)⟩, ⟨57, true, (6179/40000)⟩, ⟨47, true, (40779/250000)⟩, ⟨268, true, (50223/500000)⟩, ⟨468, true, (22051/100000)⟩, ⟨56, true, (140277/1000000)⟩, ⟨136, true, (62623/500000)⟩, ⟨14, true, (78111/250000)⟩, ⟨235, true, (112081/1000000)⟩, ⟨78, true, (21147/50000)⟩, ⟨34, true, (420353/1000000)⟩, ⟨24, true, (352767/1000000)⟩, ⟨134, false, (139273/200000)⟩, ⟨145, true, (60727/200000)⟩, ⟨157, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨37, false, (72887/100000)⟩, ⟨27, false, (597/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 18, 21, 23, 24, 25, 27, 28, 30, 31, 35, 40, 44, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [45, 58, 4, 68, 25, 7, 16], ⟨678, true, (28859/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [41, 54, 18, 19, 70, 63, 25], ⟨237, true, (9751/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, false⟩, [42, 55, 19, 20, 29, 13], ⟨247, true, (119637/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, false⟩, [43, 56, 20, 21, 29, 13], ⟨347, true, (131557/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [17, 24, 67, 69, 51, 13], ⟨246, false, (246633/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [44, 5, 68, 26, 74, 29, 66], ⟨236, true, (5939/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [44, 59, 60, 2, 21, 29, 12], ⟨17, true, (145513/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [44, 37, 58, 60, 72, 28, 11], ⟨67, true, (6309/62500)⟩⟩]
def state49 : List Endpoint := [⟨67, true, (6309/62500)⟩, ⟨17, true, (145513/500000)⟩, ⟨236, true, (5939/62500)⟩, ⟨246, false, (246633/500000)⟩, ⟨347, true, (131557/1000000)⟩, ⟨247, true, (119637/1000000)⟩, ⟨237, true, (9751/100000)⟩, ⟨678, true, (28859/125000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 74, [76, 12, 66], ⟨12, true, (140447/500000)⟩⟩, ⟨.polynomial 41, [76, 74, 12], ⟨34, true, (210179/500000)⟩⟩, ⟨.polynomial 42, [77, 31, 12], ⟨35, true, (24717/50000)⟩⟩, ⟨.polynomial 75, [78, 15, 33], ⟨13, true, (15657/50000)⟩⟩, ⟨.polynomial 43, [79, 4, 13], ⟨37, true, (78343/200000)⟩⟩, ⟨.polynomial 45, [5, 76, 12], ⟨78, true, (26551/62500)⟩⟩, ⟨.polynomial 46, [11, 73, 67], ⟨245, true, (305637/1000000)⟩⟩, ⟨.polynomial 47, [11, 69, 68], ⟨345, true, (317557/1000000)⟩⟩]
def state50 : List Endpoint := [⟨345, true, (317557/1000000)⟩, ⟨245, true, (305637/1000000)⟩, ⟨78, true, (26551/62500)⟩, ⟨37, true, (78343/200000)⟩, ⟨13, true, (15657/50000)⟩, ⟨35, true, (24717/50000)⟩, ⟨34, true, (210179/500000)⟩, ⟨12, true, (140447/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 76, [7, 37, 84, 22, 62], ⟨16, true, (94937/1000000)⟩⟩, ⟨.polynomial 5, [79, 75, 11, 77, 12], ⟨123, true, (19859/200000)⟩⟩, ⟨.polynomial 68, [87, 50, 7, 79, 59], ⟨235, true, (28047/250000)⟩⟩, ⟨.polynomial 79, [46, 72, 37, 4, 59], ⟨247, true, (119799/1000000)⟩⟩, ⟨.polynomial 69, [10, 73, 38, 4, 60], ⟨347, true, (131727/1000000)⟩⟩, ⟨.polynomial 70, [27, 73, 35, 50, 61], ⟨158, true, (287553/1000000)⟩⟩, ⟨.polynomial 49, [10, 51, 28, 79, 27], ⟨14, true, (156777/500000)⟩⟩, ⟨.polynomial 71, [5, 44, 81, 12, 17, 29, 69], ⟨136, true, (125469/1000000)⟩⟩]
def state51 : List Endpoint := [⟨136, true, (125469/1000000)⟩, ⟨14, true, (156777/500000)⟩, ⟨158, true, (287553/1000000)⟩, ⟨347, true, (131727/1000000)⟩, ⟨247, true, (119799/1000000)⟩, ⟨235, true, (28047/250000)⟩, ⟨123, true, (19859/200000)⟩, ⟨16, true, (94937/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 77, [82, 38, 43, 30, 32, 45, 70], ⟨168, true, (78851/500000)⟩⟩, ⟨.polynomial 11, [9, 8, 54, 92, 80, 90, 53], ⟨56, true, (5621/40000)⟩⟩, ⟨.polynomial 15, [91, 34, 89, 86, 38, 84, 71], ⟨468, true, (220893/1000000)⟩⟩, ⟨.polynomial 50, [16, 85, 82, 95, 33, 21, 69], ⟨256, true, (1359/8000)⟩⟩, ⟨.polynomial 72, [60, 96, 42, 22, 94, 0, 71], ⟨268, true, (3149/31250)⟩⟩, ⟨.polynomial 53, [18, 80, 35, 8, 17, 82, 34], ⟨47, true, (32809/200000)⟩⟩, ⟨.polynomial 54, [20, 60, 7, 84, 18, 83, 58], ⟨57, true, (30941/200000)⟩⟩, ⟨.polynomial 73, [21, 61, 15, 24, 20, 82, 71], ⟨137, true, (272231/1000000)⟩⟩]
def state52 : List Endpoint := [⟨137, true, (272231/1000000)⟩, ⟨57, true, (30941/200000)⟩, ⟨47, true, (32809/200000)⟩, ⟨268, true, (3149/31250)⟩, ⟨256, true, (1359/8000)⟩, ⟨468, true, (220893/1000000)⟩, ⟨56, true, (5621/40000)⟩, ⟨168, true, (78851/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨137, true, (272231/1000000)⟩, ⟨57, true, (30941/200000)⟩, ⟨47, true, (32809/200000)⟩, ⟨268, true, (3149/31250)⟩, ⟨256, true, (1359/8000)⟩, ⟨468, true, (220893/1000000)⟩, ⟨56, true, (5621/40000)⟩, ⟨168, true, (78851/500000)⟩, ⟨136, true, (125469/1000000)⟩, ⟨14, true, (156777/500000)⟩, ⟨158, true, (287553/1000000)⟩, ⟨347, true, (131727/1000000)⟩, ⟨247, true, (119799/1000000)⟩, ⟨235, true, (28047/250000)⟩, ⟨16, true, (94937/1000000)⟩, ⟨78, true, (26551/62500)⟩, ⟨37, true, (78343/200000)⟩, ⟨34, true, (210179/500000)⟩, ⟨17, true, (145513/500000)⟩, ⟨237, true, (9751/100000)⟩, ⟨356, true, (261063/1000000)⟩, ⟨48, true, (40651/100000)⟩, ⟨58, true, (141871/250000)⟩, ⟨24, true, (352767/1000000)⟩, ⟨134, false, (139273/200000)⟩, ⟨145, true, (60727/200000)⟩, ⟨157, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨37, false, (72887/100000)⟩, ⟨27, false, (597/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 19, 22, 25, 30, 34, 44, 46, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 57, [47, 18, 22, 46, 21, 26, 36], ⟨178, true, (23127/125000)⟩⟩, ⟨.polynomial 78, [63, 15, 54], ⟨12, true, (280937/1000000)⟩⟩, ⟨.polynomial 59, [63, 8, 22], ⟨35, true, (123647/250000)⟩⟩, ⟨.polynomial 60, [64, 17, 11], ⟨13, true, (156703/500000)⟩⟩, ⟨.polynomial 61, [6, 5, 52], ⟨45, true, (1647/4000)⟩⟩, ⟨.polynomial 62, [0, 26, 37], ⟨58, true, (28463/50000)⟩⟩, ⟨.polynomial 62, [1, 41, 38], ⟨48, false, (142749/200000)⟩⟩, ⟨.polynomial 23, [67, 65, 12], ⟨48, true, (406893/1000000)⟩⟩]
def state53 : List Endpoint := [⟨48, true, (406893/1000000)⟩, ⟨48, false, (142749/200000)⟩, ⟨58, true, (28463/50000)⟩, ⟨45, true, (1647/4000)⟩, ⟨13, true, (156703/500000)⟩, ⟨35, true, (123647/250000)⟩, ⟨12, true, (280937/1000000)⟩, ⟨178, true, (23127/125000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 63, [22, 66, 15], ⟨18, true, (345639/1000000)⟩⟩, ⟨.polynomial 26, [21, 63, 57], ⟨245, true, (305799/1000000)⟩⟩, ⟨.polynomial 27, [21, 59, 58], ⟨345, true, (317727/1000000)⟩⟩, ⟨.polynomial 29, [3, 53], ⟨248, true, (132449/1000000)⟩⟩, ⟨.polynomial 30, [3, 52], ⟨128, true, (49801/250000)⟩⟩, ⟨.polynomial 31, [28, 43], ⟨278, true, (88451/500000)⟩⟩, ⟨.polynomial 32, [4, 46], ⟨258, true, (115683/500000)⟩⟩, ⟨.polynomial 33, [13], ⟨15, true, (280937/1000000)⟩⟩]
def state54 : List Endpoint := [⟨15, true, (280937/1000000)⟩, ⟨258, true, (115683/500000)⟩, ⟨278, true, (88451/500000)⟩, ⟨128, true, (49801/250000)⟩, ⟨248, true, (132449/1000000)⟩, ⟨345, true, (317727/1000000)⟩, ⟨245, true, (305799/1000000)⟩, ⟨18, true, (345639/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 35, [5], ⟨135, false, (682273/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,1, true⟩, [58, 21, 23, 79, 15, 1], ⟨16, true, (2377/25000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [58, 71, 0, 80, 35, 75, 70], ⟨346, true, (234359/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [59, 72, 1, 81, 16, 32, 69], ⟨356, true, (261241/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [60, 73, 2, 82, 36, 39, 20], ⟨367, true, (198131/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [61, 74, 3, 83, 15, 6, 31], ⟨568, true, (315927/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [62, 75, 4, 84, 37, 8, 21], ⟨678, true, (1449/6250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [59, 71, 24, 25, 86, 80, 36], ⟨237, true, (97561/1000000)⟩⟩]
def state55 : List Endpoint := [⟨237, true, (97561/1000000)⟩, ⟨678, true, (1449/6250)⟩, ⟨568, true, (315927/1000000)⟩, ⟨367, true, (198131/1000000)⟩, ⟨356, true, (261241/1000000)⟩, ⟨346, true, (234359/1000000)⟩, ⟨16, true, (2377/25000)⟩, ⟨135, false, (682273/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,4, false⟩, [60, 72, 25, 26, 47, 14], ⟨247, true, (120249/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, false⟩, [61, 73, 26, 27, 42, 14], ⟨347, true, (26439/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [19, 31, 84, 86, 68, 14], ⟨246, false, (49293/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [62, 5, 85, 33, 90, 40, 83], ⟨236, true, (19007/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [62, 76, 77, 2, 24, 37, 12], ⟨17, true, (291453/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [62, 55, 75, 77, 89, 35, 11], ⟨67, true, (50507/500000)⟩⟩, ⟨.polynomial 74, [92, 12, 83], ⟨12, true, (7027/25000)⟩⟩, ⟨.polynomial 41, [92, 91, 12], ⟨34, true, (420359/1000000)⟩⟩]
def state56 : List Endpoint := [⟨34, true, (420359/1000000)⟩, ⟨12, true, (7027/25000)⟩, ⟨67, true, (50507/500000)⟩, ⟨17, true, (291453/1000000)⟩, ⟨236, true, (19007/200000)⟩, ⟨246, false, (49293/100000)⟩, ⟨347, true, (26439/200000)⟩, ⟨247, true, (120249/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨34, true, (420359/1000000)⟩, ⟨12, true, (7027/25000)⟩, ⟨67, true, (50507/500000)⟩, ⟨17, true, (291453/1000000)⟩, ⟨236, true, (19007/200000)⟩, ⟨246, false, (49293/100000)⟩, ⟨347, true, (26439/200000)⟩, ⟨247, true, (120249/1000000)⟩, ⟨237, true, (97561/1000000)⟩, ⟨678, true, (1449/6250)⟩, ⟨367, true, (198131/1000000)⟩, ⟨356, true, (261241/1000000)⟩, ⟨346, true, (234359/1000000)⟩, ⟨16, true, (2377/25000)⟩, ⟨135, false, (682273/1000000)⟩, ⟨15, true, (280937/1000000)⟩, ⟨128, true, (49801/250000)⟩, ⟨48, true, (406893/1000000)⟩, ⟨58, true, (28463/50000)⟩, ⟨47, true, (32809/200000)⟩, ⟨268, true, (3149/31250)⟩, ⟨56, true, (5621/40000)⟩, ⟨136, true, (125469/1000000)⟩, ⟨24, true, (352767/1000000)⟩, ⟨134, false, (139273/200000)⟩, ⟨145, true, (60727/200000)⟩, ⟨157, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨37, false, (72887/100000)⟩, ⟨27, false, (597/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 19, 24, 26, 34, 35, 38, 40, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 42, [61, 21, 11], ⟨35, true, (247383/500000)⟩⟩, ⟨.polynomial 75, [62, 14, 23], ⟨13, true, (313549/1000000)⟩⟩, ⟨.polynomial 43, [63, 4, 12], ⟨37, true, (78429/200000)⟩⟩, ⟨.polynomial 45, [5, 61, 12], ⟨78, true, (212927/500000)⟩⟩, ⟨.polynomial 46, [11, 58, 52], ⟨245, true, (306249/1000000)⟩⟩, ⟨.polynomial 47, [11, 54, 53], ⟨345, true, (63639/200000)⟩⟩, ⟨.polynomial 76, [7, 27, 68, 21, 47], ⟨16, true, (9511/100000)⟩⟩, ⟨.polynomial 5, [64, 60, 11, 62, 12], ⟨123, true, (24843/250000)⟩⟩]
def state57 : List Endpoint := [⟨123, true, (24843/250000)⟩, ⟨16, true, (9511/100000)⟩, ⟨345, true, (63639/200000)⟩, ⟨245, true, (306249/1000000)⟩, ⟨78, true, (212927/500000)⟩, ⟨37, true, (78429/200000)⟩, ⟨13, true, (313549/1000000)⟩, ⟨35, true, (247383/500000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 68, [71, 36, 7, 64, 45], ⟨235, true, (112257/1000000)⟩⟩, ⟨.polynomial 79, [32, 57, 28, 4, 45], ⟨247, true, (30089/250000)⟩⟩, ⟨.polynomial 69, [10, 58, 29, 4, 46], ⟨347, true, (66153/500000)⟩⟩, ⟨.polynomial 70, [26, 58, 29, 36, 47], ⟨158, true, (18023/62500)⟩⟩, ⟨.polynomial 49, [10, 37, 27, 64, 26], ⟨14, true, (314301/1000000)⟩⟩, ⟨.polynomial 71, [5, 34, 66, 12, 17, 28, 54], ⟨136, true, (125617/1000000)⟩⟩, ⟨.polynomial 77, [67, 32, 34, 29, 30, 35, 55], ⟨168, true, (39581/250000)⟩⟩, ⟨.polynomial 11, [9, 8, 40, 76, 65, 75, 39], ⟨56, true, (140691/1000000)⟩⟩]
def state58 : List Endpoint := [⟨56, true, (140691/1000000)⟩, ⟨168, true, (39581/250000)⟩, ⟨136, true, (125617/1000000)⟩, ⟨14, true, (314301/1000000)⟩, ⟨158, true, (18023/62500)⟩, ⟨347, true, (66153/500000)⟩, ⟨247, true, (30089/250000)⟩, ⟨235, true, (112257/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 15, [76, 32, 74, 71, 33, 69, 56], ⟨468, true, (221127/1000000)⟩⟩, ⟨.polynomial 50, [16, 70, 67, 79, 32, 21, 55], ⟨256, true, (21247/125000)⟩⟩, ⟨.polynomial 53, [17, 64, 33, 7, 16, 66, 32], ⟨47, true, (164659/1000000)⟩⟩, ⟨.polynomial 54, [19, 45, 6, 68, 17, 67, 43], ⟨57, true, (154859/1000000)⟩⟩, ⟨.polynomial 73, [20, 46, 14, 23, 19, 66, 56], ⟨137, true, (54551/200000)⟩⟩, ⟨.polynomial 57, [68, 24, 39, 67, 38, 47, 57], ⟨178, true, (92689/500000)⟩⟩, ⟨.polynomial 78, [84, 15, 75], ⟨12, true, (28111/100000)⟩⟩, ⟨.polynomial 59, [84, 7, 34], ⟨35, true, (123733/250000)⟩⟩]
def state59 : List Endpoint := [⟨35, true, (123733/250000)⟩, ⟨12, true, (28111/100000)⟩, ⟨178, true, (92689/500000)⟩, ⟨137, true, (54551/200000)⟩, ⟨57, true, (154859/1000000)⟩, ⟨47, true, (164659/1000000)⟩, ⟨256, true, (21247/125000)⟩, ⟨468, true, (221127/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 60, [85, 17, 10], ⟨13, true, (313727/1000000)⟩⟩, ⟨.polynomial 61, [6, 5, 73], ⟨45, true, (206259/500000)⟩⟩, ⟨.polynomial 62, [0, 43, 58], ⟨58, true, (570411/1000000)⟩⟩, ⟨.polynomial 62, [1, 62, 59], ⟨48, false, (712977/1000000)⟩⟩, ⟨.polynomial 23, [88, 86, 11], ⟨48, true, (407127/1000000)⟩⟩, ⟨.polynomial 80, [44, 60, 73], ⟨59, true, (124937/1000000)⟩⟩, ⟨.polynomial 63, [23, 88, 15], ⟨18, true, (173217/500000)⟩⟩, ⟨.polynomial 26, [21, 85, 79], ⟨245, true, (76589/250000)⟩⟩]
def state60 : List Endpoint := [⟨245, true, (76589/250000)⟩, ⟨18, true, (173217/500000)⟩, ⟨59, true, (124937/1000000)⟩, ⟨48, true, (407127/1000000)⟩, ⟨48, false, (712977/1000000)⟩, ⟨58, true, (570411/1000000)⟩, ⟨45, true, (206259/500000)⟩, ⟨13, true, (313727/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 27, [21, 81, 80], ⟨345, true, (159153/500000)⟩⟩, ⟨.polynomial 29, [4, 75], ⟨248, true, (5301/40000)⟩⟩, ⟨.polynomial 30, [3, 74], ⟨128, true, (199663/1000000)⟩⟩, ⟨.polynomial 31, [31, 65], ⟨278, true, (35467/200000)⟩⟩, ⟨.polynomial 32, [4, 68], ⟨258, true, (57947/250000)⟩⟩, ⟨.polynomial 33, [14], ⟨15, true, (28111/100000)⟩⟩, ⟨.polynomial 35, [5], ⟨135, false, (340847/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,1, true⟩, [80, 21, 23, 101, 16, 1], ⟨16, true, (95207/1000000)⟩⟩]
def state61 : List Endpoint := [⟨16, true, (95207/1000000)⟩, ⟨135, false, (340847/500000)⟩, ⟨15, true, (28111/100000)⟩, ⟨258, true, (57947/250000)⟩, ⟨278, true, (35467/200000)⟩, ⟨128, true, (199663/1000000)⟩, ⟨248, true, (5301/40000)⟩, ⟨345, true, (159153/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨16, true, (95207/1000000)⟩, ⟨135, false, (340847/500000)⟩, ⟨15, true, (28111/100000)⟩, ⟨258, true, (57947/250000)⟩, ⟨278, true, (35467/200000)⟩, ⟨128, true, (199663/1000000)⟩, ⟨248, true, (5301/40000)⟩, ⟨345, true, (159153/500000)⟩, ⟨245, true, (76589/250000)⟩, ⟨59, true, (124937/1000000)⟩, ⟨48, true, (407127/1000000)⟩, ⟨48, false, (712977/1000000)⟩, ⟨58, true, (570411/1000000)⟩, ⟨13, true, (313727/1000000)⟩, ⟨35, true, (123733/250000)⟩, ⟨178, true, (92689/500000)⟩, ⟨137, true, (54551/200000)⟩, ⟨57, true, (154859/1000000)⟩, ⟨47, true, (164659/1000000)⟩, ⟨468, true, (221127/1000000)⟩, ⟨56, true, (140691/1000000)⟩, ⟨136, true, (125617/1000000)⟩, ⟨14, true, (314301/1000000)⟩, ⟨158, true, (18023/62500)⟩, ⟨235, true, (112257/1000000)⟩, ⟨78, true, (212927/500000)⟩, ⟨37, true, (78429/200000)⟩, ⟨34, true, (420359/1000000)⟩, ⟨237, true, (97561/1000000)⟩, ⟨346, true, (234359/1000000)⟩, ⟨24, true, (352767/1000000)⟩, ⟨134, false, (139273/200000)⟩, ⟨145, true, (60727/200000)⟩, ⟨157, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨37, false, (72887/100000)⟩, ⟨27, false, (597/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21, 23, 24, 26, 27, 28, 31, 36, 37, 40, 48, 52, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [47, 60, 0, 69, 14, 24, 57], ⟨356, true, (130677/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [48, 61, 1, 70, 27, 29, 17], ⟨367, true, (39673/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [49, 62, 2, 71, 14, 5, 25], ⟨568, true, (31659/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [50, 63, 3, 72, 28, 7, 18], ⟨678, true, (232387/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [47, 59, 21, 22, 74, 68, 28], ⟨237, true, (19519/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, false⟩, [48, 60, 22, 23, 35, 13], ⟨247, true, (60327/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, false⟩, [49, 61, 23, 24, 33, 13], ⟨347, true, (16577/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [18, 26, 72, 74, 56, 13], ⟨246, false, (123177/250000)⟩⟩]
def state62 : List Endpoint := [⟨246, false, (123177/250000)⟩, ⟨347, true, (16577/125000)⟩, ⟨247, true, (60327/500000)⟩, ⟨237, true, (19519/200000)⟩, ⟨678, true, (232387/1000000)⟩, ⟨568, true, (31659/100000)⟩, ⟨367, true, (39673/200000)⟩, ⟨356, true, (130677/500000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [50, 5, 73, 28, 78, 32, 71], ⟨236, true, (95043/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [50, 64, 65, 2, 22, 31, 11], ⟨17, true, (145871/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,5, false⟩, [50, 43, 63, 65, 53, 12], ⟨57, false, (210803/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [51, 44, 64, 66, 78, 31, 11], ⟨67, true, (50531/500000)⟩⟩, ⟨.polynomial 74, [81, 12, 72], ⟨12, true, (281207/1000000)⟩⟩, ⟨.polynomial 42, [81, 33, 12], ⟨35, true, (99009/200000)⟩⟩, ⟨.polynomial 75, [82, 14, 35], ⟨13, true, (9807/31250)⟩⟩, ⟨.polynomial 43, [83, 3, 13], ⟨37, true, (392427/1000000)⟩⟩]
def state63 : List Endpoint := [⟨37, true, (392427/1000000)⟩, ⟨13, true, (9807/31250)⟩, ⟨35, true, (99009/200000)⟩, ⟨12, true, (281207/1000000)⟩, ⟨67, true, (50531/500000)⟩, ⟨57, false, (210803/500000)⟩, ⟨17, true, (145871/500000)⟩, ⟨236, true, (95043/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 45, [4, 81, 12], ⟨78, true, (426449/1000000)⟩⟩, ⟨.polynomial 46, [11, 78, 72], ⟨245, true, (153327/500000)⟩⟩, ⟨.polynomial 47, [11, 74, 73], ⟨345, true, (39827/125000)⟩⟩, ⟨.polynomial 76, [6, 39, 88, 21, 67], ⟨16, true, (47613/500000)⟩⟩, ⟨.polynomial 5, [84, 80, 11, 82, 12], ⟨123, true, (99423/1000000)⟩⟩, ⟨.polynomial 68, [91, 56, 7, 84, 65], ⟨235, true, (56151/500000)⟩⟩, ⟨.polynomial 79, [52, 77, 40, 4, 65], ⟨247, true, (4829/40000)⟩⟩, ⟨.polynomial 69, [50, 78, 41, 4, 66], ⟨347, true, (13269/100000)⟩⟩]
def state64 : List Endpoint := [⟨347, true, (13269/100000)⟩, ⟨247, true, (4829/40000)⟩, ⟨235, true, (56151/500000)⟩, ⟨123, true, (99423/1000000)⟩, ⟨16, true, (47613/500000)⟩, ⟨345, true, (39827/125000)⟩, ⟨245, true, (153327/500000)⟩, ⟨78, true, (426449/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨347, true, (13269/100000)⟩, ⟨247, true, (4829/40000)⟩, ⟨235, true, (56151/500000)⟩, ⟨123, true, (99423/1000000)⟩, ⟨16, true, (47613/500000)⟩, ⟨345, true, (39827/125000)⟩, ⟨78, true, (426449/1000000)⟩, ⟨37, true, (392427/1000000)⟩, ⟨13, true, (9807/31250)⟩, ⟨35, true, (99009/200000)⟩, ⟨67, true, (50531/500000)⟩, ⟨57, false, (210803/500000)⟩, ⟨17, true, (145871/500000)⟩, ⟨236, true, (95043/1000000)⟩, ⟨237, true, (19519/200000)⟩, ⟨135, false, (340847/500000)⟩, ⟨15, true, (28111/100000)⟩, ⟨128, true, (199663/1000000)⟩, ⟨59, true, (124937/1000000)⟩, ⟨48, true, (407127/1000000)⟩, ⟨58, true, (570411/1000000)⟩, ⟨137, true, (54551/200000)⟩, ⟨56, true, (140691/1000000)⟩, ⟨34, true, (420359/1000000)⟩, ⟨346, true, (234359/1000000)⟩, ⟨134, false, (139273/200000)⟩, ⟨145, true, (60727/200000)⟩, ⟨157, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨37, false, (72887/100000)⟩, ⟨27, false, (597/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨345, false, (31657/55000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 19, 25, 26, 29, 33, 34, 36, 40, 44, 51, 53, 55, 56, 57, 58, 60, 61, 62, 63, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 81, [9, 41, 18, 47, 11], ⟨359, true, (68379/500000)⟩⟩, ⟨.polynomial 70, [17, 46, 21, 27, 36], ⟨158, true, (144449/500000)⟩⟩, ⟨.polynomial 49, [10, 28, 18, 52, 17], ⟨14, true, (157399/500000)⟩⟩, ⟨.polynomial 71, [6, 25, 54, 12, 16, 19, 42], ⟨136, true, (31429/250000)⟩⟩, ⟨.polynomial 11, [9, 8, 30, 62, 52, 61, 29], ⟨56, true, (140801/1000000)⟩⟩, ⟨.polynomial 15, [62, 22, 60, 58, 24, 56, 43], ⟨468, true, (8851/40000)⟩⟩, ⟨.polynomial 50, [15, 57, 54, 65, 22, 19, 42], ⟨256, true, (42511/250000)⟩⟩, ⟨.polynomial 82, [28, 66, 19, 20, 14, 58, 43], ⟨267, true, (2121/15625)⟩⟩]
def state65 : List Endpoint := [⟨267, true, (2121/15625)⟩, ⟨256, true, (42511/250000)⟩, ⟨468, true, (8851/40000)⟩, ⟨56, true, (140801/1000000)⟩, ⟨136, true, (31429/250000)⟩, ⟨14, true, (157399/500000)⟩, ⟨158, true, (144449/500000)⟩, ⟨359, true, (68379/500000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 53, [17, 52, 24, 8, 16, 54, 23], ⟨47, true, (165067/1000000)⟩⟩, ⟨.polynomial 54, [32, 36, 6, 56, 17, 55, 34], ⟨57, true, (77481/500000)⟩⟩, ⟨.polynomial 73, [33, 37, 15, 22, 19, 54, 45], ⟨137, true, (17069/62500)⟩⟩, ⟨.polynomial 57, [56, 23, 31, 55, 30, 38, 46], ⟨178, true, (46403/250000)⟩⟩, ⟨.polynomial 78, [71, 16, 63], ⟨12, true, (140613/500000)⟩⟩, ⟨.polynomial 83, [72, 23, 5], ⟨27, true, (164903/500000)⟩⟩, ⟨.polynomial 60, [72, 18, 10], ⟨13, true, (156971/500000)⟩⟩, ⟨.polynomial 61, [6, 5, 61], ⟨45, true, (413029/1000000)⟩⟩]
def state66 : List Endpoint := [⟨45, true, (413029/1000000)⟩, ⟨13, true, (156971/500000)⟩, ⟨27, true, (164903/500000)⟩, ⟨12, true, (140613/500000)⟩, ⟨178, true, (46403/250000)⟩, ⟨137, true, (17069/62500)⟩, ⟨57, true, (77481/500000)⟩, ⟨47, true, (165067/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 62, [0, 35, 48], ⟨58, true, (142789/250000)⟩⟩, ⟨.polynomial 23, [74, 72, 11], ⟨48, true, (16291/40000)⟩⟩, ⟨.polynomial 80, [34, 49, 60], ⟨59, true, (12511/100000)⟩⟩, ⟨.polynomial 26, [20, 71, 65], ⟨245, true, (12269/40000)⟩⟩, ⟨.polynomial 27, [20, 67, 66], ⟨345, true, (31869/100000)⟩⟩, ⟨.polynomial 29, [3, 61], ⟨248, true, (132573/1000000)⟩⟩, ⟨.polynomial 31, [28, 52], ⟨278, true, (88791/500000)⟩⟩, ⟨.polynomial 32, [3, 55], ⟨258, true, (232067/1000000)⟩⟩]
def state67 : List Endpoint := [⟨258, true, (232067/1000000)⟩, ⟨278, true, (88791/500000)⟩, ⟨248, true, (132573/1000000)⟩, ⟨345, true, (31869/100000)⟩, ⟨245, true, (12269/40000)⟩, ⟨59, true, (12511/100000)⟩, ⟨48, true, (16291/40000)⟩, ⟨58, true, (142789/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 33, [11], ⟨15, true, (140613/500000)⟩⟩, ⟨.polynomial 35, [4], ⟨135, false, (68131/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,1, true⟩, [65, 19, 21, 85, 13, 1], ⟨16, true, (95291/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [65, 78, 0, 86, 34, 41, 16], ⟨367, true, (4963/25000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [66, 79, 1, 87, 12, 8, 54], ⟨456, true, (81947/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [67, 80, 2, 88, 12, 5, 27], ⟨568, true, (317023/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [68, 81, 3, 89, 36, 7, 18], ⟨678, true, (116353/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [68, 55, 88, 89, 6, 79, 57], ⟨156, true, (11983/40000)⟩⟩]
def state68 : List Endpoint := [⟨156, true, (11983/40000)⟩, ⟨678, true, (116353/500000)⟩, ⟨568, true, (317023/1000000)⟩, ⟨456, true, (81947/250000)⟩, ⟨367, true, (4963/25000)⟩, ⟨16, true, (95291/1000000)⟩, ⟨135, false, (68131/100000)⟩, ⟨15, true, (140613/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨156, true, (11983/40000)⟩, ⟨678, true, (116353/500000)⟩, ⟨568, true, (317023/1000000)⟩, ⟨456, true, (81947/250000)⟩, ⟨367, true, (4963/25000)⟩, ⟨16, true, (95291/1000000)⟩, ⟨135, false, (68131/100000)⟩, ⟨15, true, (140613/500000)⟩, ⟨248, true, (132573/1000000)⟩, ⟨345, true, (31869/100000)⟩, ⟨59, true, (12511/100000)⟩, ⟨48, true, (16291/40000)⟩, ⟨58, true, (142789/250000)⟩, ⟨13, true, (156971/500000)⟩, ⟨27, true, (164903/500000)⟩, ⟨12, true, (140613/500000)⟩, ⟨57, true, (77481/500000)⟩, ⟨47, true, (165067/1000000)⟩, ⟨468, true, (8851/40000)⟩, ⟨56, true, (140801/1000000)⟩, ⟨136, true, (31429/250000)⟩, ⟨14, true, (157399/500000)⟩, ⟨359, true, (68379/500000)⟩, ⟨235, true, (56151/500000)⟩, ⟨67, true, (50531/500000)⟩, ⟨34, true, (420359/1000000)⟩, ⟨134, false, (139273/200000)⟩, ⟨145, true, (60727/200000)⟩, ⟨149, true, (1/5)⟩, ⟨37, false, (72887/100000)⟩, ⟨345, false, (31657/55000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 13, 14, 15, 17, 18, 19, 22, 23, 26, 27, 28, 29, 31, 34, 42, 55, 57, 58, 60, 61, 65, 66, 67, 73, 74, 75, 76, 78, 79, 81, 83, 86, 87, 88, 89, 90, 91, 92] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [29, 4, 24, 45, 10, 22, 33], ⟨569, true, (26953/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, false⟩, [33, 38, 17, 18, 26, 10], ⟨347, true, (4153/31250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [33, 4, 44, 21, 49, 25, 43], ⟨236, true, (11881/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [33, 40, 41, 1, 16, 24, 10], ⟨17, true, (9123/31250)⟩⟩]
def state69 : List Endpoint := [⟨17, true, (9123/31250)⟩, ⟨236, true, (11881/125000)⟩, ⟨347, true, (4153/31250)⟩, ⟨569, true, (26953/250000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-140613/500000),[])]
def factor1 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-420359/1000000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-16291/40000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-142789/250000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-132573/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [((68131/100000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor8 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((139273/200000),[])]
def factor9 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((68131/100000),[])]
def factor10 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-1/5),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-11881/125000),[])]
def factor13 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-8851/40000),[])]
def factor14 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((168053/250000),[]), (1,[3, 6])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-26953/250000),[])]
def factor16 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-95291/1000000),[])]
def factor17 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-31429/250000),[])]
def factor18 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-164903/500000),[])]
def factor19 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-9123/31250),[])]
def factor20 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-11983/40000),[])]
def factor21 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-116353/500000),[])]
def factor22 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4]), (-1,[1]), ((-21/250),[])]
def factor32 : Polynomial := [(1,[4]),(-1,[3])]
def factor33 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation34
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation34
def factor34 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation35
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation35
def factor35 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]
namespace CoordinateRelation36
def terms : SignedPoly := earSupportTerms (5,1,0,2,3) true (7458361/4000000)
end CoordinateRelation36
def factor36 : Polynomial := [((-4733121/4000000),[2]), ((4733121/4000000),[1]), ((7458361/4000000),[2, 5]), ((-7458361/4000000),[1, 5])]
def factor37 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((139273/200000),[])]
def factor40 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6]), ((-93/1000),[])]
def factor41 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-140801/1000000),[])]
def factor42 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor43 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((907/1000),[]), (1,[3, 8])]
def factor44 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state69, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨12, true, (140613/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((140613/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨34, true, (420359/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((420359/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (16291/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((16291/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (142789/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((142789/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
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
  · have he := hb (⟨248, true, (132573/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((132573/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨345, true, (31869/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((31869/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (139273/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((139273/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (68131/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((68131/100000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (1/5)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((1/5):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨236, true, (11881/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((11881/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (8851/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((8851/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨456, true, (81947/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((81947/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (26953/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((26953/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (95291/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((95291/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (31429/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((31429/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨27, true, (164903/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((164903/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (9123/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((9123/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (11983/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((11983/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (116353/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((116353/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_bounds.overlap_rational.2.2.1
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation35.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation35.rel.index facts true).getD [] = (CoordinateRelation35.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation35.rel.terms) hs (by decide +kernel) hr
    unfold factor35
    norm_num [CoordinateRelation35.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 5 1 0 2 3 true (5303/10000) (5303/10000) (3049/10000) (7458361/4000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,1,0) true (5303/10000) (140613/500000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨15, true, (140613/500000)⟩) (by decide +kernel)))
      (square_floor hs (1,0,2) true (5303/10000) (140613/500000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨12, true, (140613/500000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨23, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation36.terms) hs (by decide +kernel) hr
    have hU := hb (⟨135, false, (68131/100000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((68131/100000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (2,3,5)) :=
      Bracket.read_sound (b := (2,3,5)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (2,3,5)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor36
    norm_num [CoordinateRelation36.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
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
  · have he := hb (⟨145, true, (60727/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((60727/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨26, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,6)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (140801/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((140801/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((40129/200000),(68771/250000)), ((231009/500000),(504519/1000000)), ((143163/200000),(204721/250000)), ((596279/1000000),(665959/1000000)), ((531577/1000000),(332551/500000)), ((758059/1000000),(205517/250000)), ((11259/62500),(103561/500000)), ((37531/125000),(172103/500000)), ((327827/500000),(11979/15625)), ((727029/1000000),(415659/500000)), ((232377/250000),1), ((237303/1000000),(34351/100000)), ((73593/500000),(142733/500000)), ((190011/200000),1)]

def box0 : Box := [((31/251),(3879/10000)), ((9337/25000),(31657/55000)), ((571681/1000000),(220/251)), ((26539/50000),(220/251)), ((23343/55000),(220/251)), ((6121/10000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((554511/1000000),1), ((31/251),(23461/50000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(3879/10000)⟩, ⟨0,1,true,(9337/25000)⟩, ⟨0,5,true,(6121/10000)⟩, ⟨1,3,true,(106233/250000)⟩, ⟨2,3,true,(26539/50000)⟩, ⟨2,11,false,(23461/50000)⟩, ⟨3,10,true,(554511/1000000)⟩, ⟨4,2,true,(571681/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(3879/10000)), ((9337/25000),(31657/55000)), ((571681/1000000),(865531/1000000)), ((26539/50000),(759499/1000000)), ((23343/55000),(150157/200000)), ((6121/10000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((768133/1000000),1), ((36977/200000),(23461/50000)), ((31/251),(31657/55000)), ((765293/1000000),1)]
def cutGroup1 : List Cut := [⟨4,11,true,(36977/200000)⟩, ⟨5,10,true,(656889/1000000)⟩, ⟨6,2,false,(865531/1000000)⟩, ⟨6,10,true,(768133/1000000)⟩, ⟨7,4,false,(31129/40000)⟩, ⟨8,3,false,(759499/1000000)⟩, ⟨9,4,false,(150157/200000)⟩, ⟨10,13,true,(765293/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(3879/10000)), ((9337/25000),(31657/55000)), ((571681/1000000),(865531/1000000)), ((26539/50000),(759499/1000000)), ((23343/55000),(150157/200000)), ((6121/10000),(851741/1000000)), ((130851/1000000),(5297/8000)), ((96583/500000),(25879/31250)), ((31/251),(220/251)), ((31/251),(220/251)), ((768133/1000000),1), ((36977/200000),(23461/50000)), ((31/251),(511033/1000000)), ((39989/50000),1)]
def cutGroup2 : List Cut := [⟨11,5,false,(851741/1000000)⟩, ⟨11,12,false,(511033/1000000)⟩, ⟨11,13,true,(39989/50000)⟩, ⟨12,7,true,(96583/500000)⟩, ⟨13,6,false,(5297/8000)⟩, ⟨14,7,false,(432877/500000)⟩, ⟨15,7,false,(25879/31250)⟩, ⟨16,6,true,(130851/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(3879/10000)), ((9337/25000),(31657/55000)), ((571681/1000000),(865531/1000000)), ((26539/50000),(759499/1000000)), ((23343/55000),(150157/200000)), ((6121/10000),(851741/1000000)), ((130851/1000000),(521639/1000000)), ((224537/1000000),(111147/200000)), ((400881/1000000),(220/251)), ((633823/1000000),(220/251)), ((768133/1000000),1), ((36977/200000),(23461/50000)), ((31/251),(511033/1000000)), ((39989/50000),1)]
def cutGroup3 : List Cut := [⟨17,6,false,(521639/1000000)⟩, ⟨17,7,false,(9027/15625)⟩, ⟨18,9,true,(180313/500000)⟩, ⟨19,8,true,(400881/1000000)⟩, ⟨20,7,false,(111147/200000)⟩, ⟨21,9,true,(453801/1000000)⟩, ⟨22,9,true,(633823/1000000)⟩, ⟨23,7,true,(224537/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((47251/250000),(3879/10000)), ((9337/25000),(31657/55000)), ((38327/62500),(104623/125000)), ((26539/50000),(759499/1000000)), ((23343/55000),(150157/200000)), ((6121/10000),(851741/1000000)), ((130851/1000000),(314659/1000000)), ((224537/1000000),(411827/1000000)), ((267803/500000),(220/251)), ((633823/1000000),(220/251)), ((768133/1000000),1), ((47251/250000),(23461/50000)), ((31/251),(511033/1000000)), ((39989/50000),1)]
def cutGroup4 : List Cut := [⟨24,6,false,(314659/1000000)⟩, ⟨24,7,false,(248267/500000)⟩, ⟨25,8,true,(267803/500000)⟩, ⟨26,7,false,(411827/1000000)⟩, ⟨27,0,true,(47251/250000)⟩, ⟨27,2,true,(38327/62500)⟩, ⟨28,11,true,(47251/250000)⟩, ⟨29,2,false,(104623/125000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((47251/250000),(3879/10000)), ((9337/25000),(504519/1000000)), ((38327/62500),(104623/125000)), ((118751/200000),(150157/200000)), ((26539/50000),(150157/200000)), ((620787/1000000),(416249/500000)), ((130851/1000000),(314659/1000000)), ((224537/1000000),(411827/1000000)), ((267803/500000),(220/251)), ((633823/1000000),(220/251)), ((768133/1000000),1), ((47251/250000),(23461/50000)), ((140327/1000000),(511033/1000000)), ((39989/50000),1)]
def cutGroup5 : List Cut := [⟨30,12,true,(140327/1000000)⟩, ⟨31,4,true,(11437/25000)⟩, ⟨32,3,false,(150157/200000)⟩, ⟨32,4,true,(26539/50000)⟩, ⟨33,1,false,(504519/1000000)⟩, ⟨33,3,true,(118751/200000)⟩, ⟨34,5,true,(620787/1000000)⟩, ⟨35,5,false,(416249/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((40129/200000),(68771/250000)), ((445081/1000000),(504519/1000000)), ((38327/62500),(104623/125000)), ((596279/1000000),(150157/200000)), ((26539/50000),(150157/200000)), ((758059/1000000),(416249/500000)), ((130851/1000000),(314659/1000000)), ((224537/1000000),(411827/1000000)), ((267803/500000),(220/251)), ((633823/1000000),(220/251)), ((768133/1000000),1), ((47251/250000),(34351/100000)), ((73593/500000),(511033/1000000)), ((39989/50000),1)]
def cutGroup6 : List Cut := [⟨36,5,true,(317303/500000)⟩, ⟨37,0,true,(40129/200000)⟩, ⟨0,0,false,(68771/250000)⟩, ⟨0,1,true,(445081/1000000)⟩, ⟨0,5,true,(758059/1000000)⟩, ⟨2,3,true,(596279/1000000)⟩, ⟨2,11,false,(34351/100000)⟩, ⟨38,12,true,(73593/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((40129/200000),(68771/250000)), ((445081/1000000),(504519/1000000)), ((143163/200000),(204721/250000)), ((596279/1000000),(665959/1000000)), ((26539/50000),(669857/1000000)), ((758059/1000000),(416249/500000)), ((130851/1000000),(314659/1000000)), ((224537/1000000),(411827/1000000)), ((267803/500000),(220/251)), ((633823/1000000),(220/251)), ((232377/250000),1), ((237303/1000000),(34351/100000)), ((73593/500000),(511033/1000000)), ((39989/50000),1)]
def cutGroup7 : List Cut := [⟨4,2,true,(143163/200000)⟩, ⟨4,11,true,(237303/1000000)⟩, ⟨5,10,true,(159411/200000)⟩, ⟨6,2,false,(204721/250000)⟩, ⟨6,10,true,(232377/250000)⟩, ⟨7,4,false,(669857/1000000)⟩, ⟨8,3,false,(4267/6250)⟩, ⟨39,3,false,(665959/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((40129/200000),(68771/250000)), ((445081/1000000),(504519/1000000)), ((143163/200000),(204721/250000)), ((596279/1000000),(665959/1000000)), ((531577/1000000),(669857/1000000)), ((758059/1000000),(205517/250000)), ((11259/62500),(314659/1000000)), ((812/3125),(411827/1000000)), ((267803/500000),(220/251)), ((633823/1000000),(220/251)), ((232377/250000),1), ((237303/1000000),(34351/100000)), ((73593/500000),(142733/500000)), ((190011/200000),1)]
def cutGroup8 : List Cut := [⟨10,13,true,(109423/125000)⟩, ⟨11,4,true,(531577/1000000)⟩, ⟨11,5,false,(205517/250000)⟩, ⟨11,12,false,(142733/500000)⟩, ⟨11,13,true,(190011/200000)⟩, ⟨40,7,true,(812/3125)⟩, ⟨16,6,true,(153343/1000000)⟩, ⟨41,6,true,(11259/62500)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((40129/200000),(68771/250000)), ((231009/500000),(504519/1000000)), ((143163/200000),(204721/250000)), ((596279/1000000),(665959/1000000)), ((531577/1000000),(669857/1000000)), ((758059/1000000),(205517/250000)), ((11259/62500),(103561/500000)), ((37531/125000),(172103/500000)), ((267803/500000),(11979/15625)), ((727029/1000000),(415659/500000)), ((232377/250000),1), ((237303/1000000),(34351/100000)), ((73593/500000),(142733/500000)), ((190011/200000),1)]
def cutGroup9 : List Cut := [⟨42,8,false,(408833/500000)⟩, ⟨43,8,false,(11979/15625)⟩, ⟨44,9,false,(415659/500000)⟩, ⟨22,9,true,(727029/1000000)⟩, ⟨23,7,true,(37531/125000)⟩, ⟨24,1,true,(231009/500000)⟩, ⟨24,6,false,(103561/500000)⟩, ⟨24,7,false,(172103/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨25,4,false,(332551/500000)⟩, ⟨25,8,true,(327827/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state69, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state69, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor26.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor26 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hEHQ hACP hAPR hBHP hCFQ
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
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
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
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  exact coordinate_false p hs hstate69

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rmpmpm
