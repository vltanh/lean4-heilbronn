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

/-! The scalar contradiction of the AB/EF route rmmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmmpmp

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

def facts : List SFact := [Bracket.fact (2,7,9) true, Bracket.fact (2,5,7) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (6,8,0) true, Bracket.fact (4,6,1) false, Bracket.fact (4,6,9) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,1) false, Bracket.fact (6,9,3) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (5,6,3) true, Bracket.fact (6,0,9) false, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (5,6,3) true) :: (Bracket.fact (6,0,9) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨2, .central false, .hull 3, .hull 6, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨2, .central false, .hull 4, .hull 6, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨0, .hull 4, .central false, .hull 2, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (6,8,0) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (4,6,9) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .hull 6, .central false, .hull 4, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨0, .hull 3, .central false, .hull 2, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩]) ht8 (by rfl)
  let tb18 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,2) false) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht16 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb19 := (Bracket.fact (2,5,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (2,7,9) true) :=
    Plucker.infer_sound (p := ⟨2,0,5,7,9⟩) ht19
      (by decide : Plucker.infer ⟨2,0,5,7,9⟩ tb19 = some (Bracket.fact (2,7,9) true))
  let tb20 := (Bracket.fact (2,7,9) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨459, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨138, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (279/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,4,7⟩
def clause : Clause := [[(-1,[23, 47]), (1,[24, 37]), (-1,[27, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,6⟩
def clause : Clause := [[(1,[23, 56]), (-1,[25, 36]), (-1,[26, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(-1,[35, 16]), (1,[13, 56]), (-1,[36, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (-1,[36, 59]), (1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 3 2 4 6 9
def clause : Clause := [[(-1,[246, 39]), (1,[469, 23]), (-1,[269, 34]), (-1,[249, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 3 2 5 1 6
def clause : Clause := [[(-1,[125, 36]), (1,[156, 23]), (-1,[126, 35]), (-1,[256, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 3 2 5 1 9
def clause : Clause := [[(1,[125, 39]), (-1,[159, 23]), (-1,[129, 35]), (-1,[259, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(-1,[256, 39]), (1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 3 2 6 7 9
def clause : Clause := [[(-1,[267, 39]), (1,[679, 23]), (-1,[279, 36]), (-1,[269, 37])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (-1,[124, 36]), (1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 7 2 3 4 1
def clause : Clause := [[(-1,[234, 17]), (-1,[134, 27]), (1,[124, 37]), (-1,[123, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 9 3 4 1 7
def clause : Clause := [[(-1,[134, 279]), (-1,[147, 239]), (1,[137, 249]), (-1,[347, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 1 7 0 2 3 6
def clause : Clause := [[(1,[23, 167]), (-1,[236, 17]), (-1,[36, 127]), (-1,[26, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.supportPent (3,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.supportPent (4,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def terms : SignedPoly := [(1,[(2,3,4)]),(-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨2,0,3,4,5⟩
def clause : Clause := [[(-1,[23, 245]), (1,[24, 235]), (-1,[25, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (1,[124, 137]), (-1,[127, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (1,[136, 24]), (-1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(-1,[36, 249]), (1,[369, 24]), (-1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.quad (2,4,5,9) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.quad (4,5,9,1) [7] false
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(-1,[245, 269]), (1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨5,2,4,1,7⟩
def clause : Clause := [[(1,[245, 157]), (-1,[125, 457]), (-1,[257, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 0 6 2 3 1 7
def clause : Clause := [[(1,[123, 67]), (-1,[137, 26]), (-1,[127, 36]), (-1,[237, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 2 7 0 3 1 6
def clause : Clause := [[(-1,[13, 267]), (1,[136, 27]), (-1,[16, 237]), (-1,[36, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 4 1 0 2 3 7
def clause : Clause := [[(-1,[23, 147]), (-1,[237, 14]), (1,[37, 124]), (-1,[27, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [[(-1,[26]), (-1,[67]), (1,[27]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (4,5,6,9)
def clause : Clause := [[(-1,[456]), (1,[469]), (1,[459]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C25.terms (by simpa [C25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.1) (by decide +kernel),
    signed_clause hs C26.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C26.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (2,4,5,9) [6, 7] true (by decide +kernel),
    quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    signed_clause hs C54.terms (by
      have h := p.upper_area.1
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [12, 58, 34], ⟨56, false, (63/125)⟩⟩, ⟨.polynomial 1, [62, 52, 58, 57, 14], ⟨37, true, (8699/62500)⟩⟩, ⟨.polynomial 2, [62, 56, 60, 57, 16], ⟨56, true, (75469/500000)⟩⟩, ⟨.polynomial 3, [58, 50, 57, 53, 2], ⟨13, true, (3819/40000)⟩⟩, ⟨.polynomial 4, [59, 48, 58, 52, 3], ⟨39, true, (3819/40000)⟩⟩, ⟨.polynomial 5, [48, 28, 46, 30, 7], ⟨234, true, (11851/125000)⟩⟩, ⟨.polynomial 6, [45, 24, 44, 25, 7], ⟨247, true, (22731/200000)⟩⟩, ⟨.polynomial 7, [44, 2, 34, 63, 43, 61, 21], ⟨469, true, (6713/50000)⟩⟩]
def state0 : List Endpoint := [⟨469, true, (6713/50000)⟩, ⟨247, true, (22731/200000)⟩, ⟨234, true, (11851/125000)⟩, ⟨39, true, (3819/40000)⟩, ⟨13, true, (3819/40000)⟩, ⟨56, true, (75469/500000)⟩, ⟨37, true, (8699/62500)⟩, ⟨56, false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [43, 62, 39, 63, 42, 4, 22], ⟨156, true, (6857/40000)⟩⟩, ⟨.polynomial 9, [25, 70, 38, 64, 41, 5, 14], ⟨39, true, (109677/1000000)⟩⟩, ⟨.polynomial 10, [44, 0, 37, 65, 42, 64, 24], ⟨569, true, (174473/1000000)⟩⟩, ⟨.polynomial 11, [39, 1, 37, 65, 38, 9, 25], ⟨679, true, (28317/250000)⟩⟩, ⟨.polynomial 12, [6, 59, 37, 70, 50, 66, 22], ⟨46, true, (13297/100000)⟩⟩, ⟨.polynomial 13, [7, 59, 38, 70, 56, 64, 20], ⟨37, true, (4369/25000)⟩⟩, ⟨.polynomial 14, [39, 40, 32, 54, 38, 43, 20], ⟨137, true, (21821/125000)⟩⟩, ⟨.polynomial 15, [57, 61, 69, 45, 73, 0, 29], ⟨167, true, (58641/500000)⟩⟩]
def state1 : List Endpoint := [⟨167, true, (58641/500000)⟩, ⟨137, true, (21821/125000)⟩, ⟨37, true, (4369/25000)⟩, ⟨46, true, (13297/100000)⟩, ⟨679, true, (28317/250000)⟩, ⟨569, true, (174473/1000000)⟩, ⟨39, true, (109677/1000000)⟩, ⟨156, true, (6857/40000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [74, 13, 50], ⟨25, true, (168469/500000)⟩⟩, ⟨.polynomial 17, [10, 50, 36], ⟨245, true, (59931/200000)⟩⟩, ⟨.polynomial 18, [55, 45, 10], ⟨249, true, (16013/50000)⟩⟩, ⟨.polynomial 19, [53, 50, 10], ⟨125, true, (14297/40000)⟩⟩, ⟨.polynomial 20, [54, 47, 9], ⟨259, true, (360473/1000000)⟩⟩, ⟨.polynomial 21, [52, 49, 5], ⟨127, true, (151641/500000)⟩⟩, ⟨.polynomial 22, [50, 49, 10], ⟨279, true, (74817/250000)⟩⟩, ⟨.polynomial 23, [63, 37], ⟨39, true, (80399/500000)⟩⟩]
def state2 : List Endpoint := [⟨39, true, (80399/500000)⟩, ⟨279, true, (74817/250000)⟩, ⟨127, true, (151641/500000)⟩, ⟨259, true, (360473/1000000)⟩, ⟨125, true, (14297/40000)⟩, ⟨249, true, (16013/50000)⟩, ⟨245, true, (59931/200000)⟩, ⟨25, true, (168469/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [77, 24], ⟨49, true, (18123/125000)⟩⟩, ⟨.polynomial 25, [86], ⟨234, true, (279/1000)⟩⟩, ⟨.polynomial 26, [], ⟨459, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [41, 69, 81, 85, 10, 82], ⟨56, true, (163371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,9, false⟩, [42, 70, 82, 86, 4, 68], ⟨369, true, (94371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [43, 71, 83, 87, 81, 67, 54], ⟨146, true, (23523/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [44, 72, 84, 88, 81, 23, 54], ⟨467, true, (12179/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [45, 73, 85, 89, 6, 12, 53], ⟨469, true, (188577/1000000)⟩⟩]
def state3 : List Endpoint := [⟨469, true, (188577/1000000)⟩, ⟨467, true, (12179/125000)⟩, ⟨146, true, (23523/100000)⟩, ⟨369, true, (94371/1000000)⟩, ⟨56, true, (163371/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨49, true, (18123/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [46, 74, 86, 90, 82, 12, 53], ⟨156, true, (44171/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [47, 75, 87, 91, 79, 11, 18], ⟨167, true, (19453/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, true⟩, [45, 53, 83, 85, 47, 46], ⟨27, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [44, 6, 62, 77, 94, 31, 80], ⟨16, true, (18661/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,5, true⟩, [40, 25, 63, 70, 44, 9], ⟨456, false, (550313/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [38, 54, 55, 56, 24, 9, 1], ⟨67, true, (55517/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [39, 55, 56, 57, 20, 76], ⟨247, true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [2, 54, 8, 58, 91, 89, 3], ⟨17, true, (93051/1000000)⟩⟩]
def state4 : List Endpoint := [⟨17, true, (93051/1000000)⟩, ⟨247, true, (1828/15625)⟩, ⟨67, true, (55517/500000)⟩, ⟨456, false, (550313/1000000)⟩, ⟨16, true, (18661/200000)⟩, ⟨27, false, (597/1000)⟩, ⟨167, true, (19453/125000)⟩, ⟨156, true, (44171/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨17, true, (93051/1000000)⟩, ⟨247, true, (1828/15625)⟩, ⟨67, true, (55517/500000)⟩, ⟨456, false, (550313/1000000)⟩, ⟨16, true, (18661/200000)⟩, ⟨27, false, (597/1000)⟩, ⟨167, true, (19453/125000)⟩, ⟨156, true, (44171/200000)⟩, ⟨469, true, (188577/1000000)⟩, ⟨146, true, (23523/100000)⟩, ⟨56, true, (163371/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨39, true, (80399/500000)⟩, ⟨279, true, (74817/250000)⟩, ⟨259, true, (360473/1000000)⟩, ⟨37, true, (4369/25000)⟩, ⟨56, false, (63/125)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 16, 17, 19, 26, 39, 41, 43, 44, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 71, 73, 74, 77, 78, 81, 82, 83, 84, 85, 90, 91, 92, 93, 94, 95, 98, 99, 101] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 0, [59, 10, 45], ⟨25, true, (349371/1000000)⟩⟩, ⟨.polynomial 27, [60, 3, 42], ⟨27, true, (148517/500000)⟩⟩, ⟨.polynomial 28, [3, 46, 35], ⟨245, true, (18937/62500)⟩⟩, ⟨.polynomial 29, [49, 43, 11], ⟨249, true, (374577/1000000)⟩⟩, ⟨.polynomial 30, [49, 47, 11], ⟨125, true, (81371/200000)⟩⟩, ⟨.polynomial 31, [48, 46, 11], ⟨127, true, (42703/125000)⟩⟩, ⟨.polynomial 2, [5, 63, 65, 64, 34], ⟨56, true, (166039/1000000)⟩⟩, ⟨.polynomial 3, [65, 11, 64, 60, 24], ⟨13, true, (23933/250000)⟩⟩]
def state5 : List Endpoint := [⟨13, true, (23933/250000)⟩, ⟨56, true, (166039/1000000)⟩, ⟨127, true, (42703/125000)⟩, ⟨125, true, (81371/200000)⟩, ⟨249, true, (374577/1000000)⟩, ⟨245, true, (18937/62500)⟩, ⟨27, true, (148517/500000)⟩, ⟨25, true, (349371/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 32, [69, 5, 7, 20, 35], ⟨235, true, (263781/1000000)⟩⟩, ⟨.polynomial 6, [6, 41, 56, 42, 27], ⟨247, true, (117531/1000000)⟩⟩, ⟨.polynomial 33, [60, 42, 4, 49, 32], ⟨137, true, (7801/40000)⟩⟩, ⟨.polynomial 10, [56, 24, 51, 69, 26, 68, 39], ⟨569, true, (8117/40000)⟩⟩, ⟨.polynomial 11, [53, 25, 26, 69, 52, 28, 40], ⟨679, true, (6811/50000)⟩⟩, ⟨.polynomial 12, [25, 17, 52, 72, 60, 70, 38], ⟨46, true, (159053/1000000)⟩⟩, ⟨.polynomial 13, [26, 14, 53, 12, 64, 68, 36], ⟨37, true, (203053/1000000)⟩⟩, ⟨.polynomial 34, [7, 61, 19, 27, 72, 62, 42], ⟨136, true, (53917/500000)⟩⟩]
def state6 : List Endpoint := [⟨136, true, (53917/500000)⟩, ⟨37, true, (203053/1000000)⟩, ⟨46, true, (159053/1000000)⟩, ⟨679, true, (6811/50000)⟩, ⟨569, true, (8117/40000)⟩, ⟨137, true, (7801/40000)⟩, ⟨247, true, (117531/1000000)⟩, ⟨235, true, (263781/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 35, [73, 12, 67, 28, 29, 62, 43], ⟨369, true, (109763/1000000)⟩⟩, ⟨.polynomial 16, [76, 10, 62], ⟨25, true, (352039/1000000)⟩⟩, ⟨.polynomial 36, [67, 61, 2], ⟨123, true, (146917/500000)⟩⟩, ⟨.polynomial 37, [68, 59, 2], ⟨239, true, (295763/1000000)⟩⟩, ⟨.polynomial 17, [10, 64, 53], ⟨245, true, (303531/1000000)⟩⟩, ⟨.polynomial 20, [66, 61, 9], ⟨259, true, (15557/40000)⟩⟩, ⟨.polynomial 22, [63, 62, 9], ⟨279, true, (16111/50000)⟩⟩, ⟨.polynomial 38, [34], ⟨249, true, (99/200)⟩⟩]
def state7 : List Endpoint := [⟨249, true, (99/200)⟩, ⟨279, true, (16111/50000)⟩, ⟨259, true, (15557/40000)⟩, ⟨245, true, (303531/1000000)⟩, ⟨239, true, (295763/1000000)⟩, ⟨123, true, (146917/500000)⟩, ⟨25, true, (352039/1000000)⟩, ⟨369, true, (109763/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 39, [35], ⟨149, true, (1/5)⟩⟩, ⟨.polynomial 23, [5, 53], ⟨39, true, (170459/1000000)⟩⟩, ⟨.polynomial 40, [4, 52], ⟨59, true, (633/5000)⟩⟩, ⟨.polynomial 24, [83, 38], ⟨49, true, (21109/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [56, 77, 85, 87, 10, 86], ⟨56, true, (166611/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [57, 78, 86, 88, 83, 19, 67], ⟨467, true, (98263/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [58, 79, 87, 89, 2, 6, 66], ⟨469, true, (25019/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [59, 80, 88, 90, 84, 26, 66], ⟨156, true, (115731/500000)⟩⟩]
def state8 : List Endpoint := [⟨156, true, (115731/500000)⟩, ⟨469, true, (25019/100000)⟩, ⟨467, true, (98263/1000000)⟩, ⟨56, true, (166611/1000000)⟩, ⟨49, true, (21109/100000)⟩, ⟨59, true, (633/5000)⟩, ⟨39, true, (170459/1000000)⟩, ⟨149, true, (1/5)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [60, 81, 89, 91, 32, 26, 21], ⟨167, true, (168271/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [57, 16, 73, 82, 93, 25, 85], ⟨16, true, (93337/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [54, 22, 74, 79, 60, 7], ⟨56, false, (503923/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [55, 23, 75, 80, 14, 11], ⟨246, true, (1541/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [54, 67, 68, 69, 22, 7, 2], ⟨67, true, (57897/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [55, 68, 69, 70, 49, 28, 18], ⟨237, true, (54219/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [56, 69, 70, 71, 17, 85], ⟨247, true, (58809/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [42, 68, 9, 72, 94, 92, 5], ⟨17, true, (1454/15625)⟩⟩]
def state9 : List Endpoint := [⟨17, true, (1454/15625)⟩, ⟨247, true, (58809/500000)⟩, ⟨237, true, (54219/200000)⟩, ⟨67, true, (57897/500000)⟩, ⟨246, true, (1541/15625)⟩, ⟨56, false, (503923/1000000)⟩, ⟨16, true, (93337/1000000)⟩, ⟨167, true, (168271/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨17, true, (1454/15625)⟩, ⟨247, true, (58809/500000)⟩, ⟨237, true, (54219/200000)⟩, ⟨67, true, (57897/500000)⟩, ⟨246, true, (1541/15625)⟩, ⟨56, false, (503923/1000000)⟩, ⟨16, true, (93337/1000000)⟩, ⟨167, true, (168271/1000000)⟩, ⟨156, true, (115731/500000)⟩, ⟨469, true, (25019/100000)⟩, ⟨56, true, (166611/1000000)⟩, ⟨49, true, (21109/100000)⟩, ⟨39, true, (170459/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨249, true, (99/200)⟩, ⟨279, true, (16111/50000)⟩, ⟨259, true, (15557/40000)⟩, ⟨123, true, (146917/500000)⟩, ⟨37, true, (203053/1000000)⟩, ⟨456, false, (550313/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨146, true, (23523/100000)⟩, ⟨459, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 21, 25, 43, 45, 49, 51, 52, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 88, 89, 91, 92, 93, 94, 97, 98, 99, 100, 101] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 0, [57, 10, 48], ⟨25, true, (352611/1000000)⟩⟩, ⟨.polynomial 27, [58, 4, 45], ⟨27, true, (150897/500000)⟩⟩, ⟨.polynomial 28, [3, 49, 39], ⟨245, true, (151809/500000)⟩⟩, ⟨.polynomial 41, [7, 49, 24], ⟨124, true, (213427/500000)⟩⟩, ⟨.polynomial 30, [52, 50, 12], ⟨125, true, (208731/500000)⟩⟩, ⟨.polynomial 31, [51, 49, 12], ⟨127, true, (354271/1000000)⟩⟩, ⟨.polynomial 2, [5, 61, 63, 62, 39], ⟨56, true, (83367/500000)⟩⟩, ⟨.polynomial 3, [63, 13, 62, 60, 12], ⟨13, true, (47887/500000)⟩⟩]
def state10 : List Endpoint := [⟨13, true, (47887/500000)⟩, ⟨56, true, (83367/500000)⟩, ⟨127, true, (354271/1000000)⟩, ⟨125, true, (208731/500000)⟩, ⟨124, true, (213427/500000)⟩, ⟨245, true, (151809/500000)⟩, ⟨27, true, (150897/500000)⟩, ⟨25, true, (352611/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 32, [67, 5, 7, 31, 40], ⟨235, true, (4146/15625)⟩⟩, ⟨.polynomial 42, [6, 52, 23, 57, 35], ⟨246, true, (19727/200000)⟩⟩, ⟨.polynomial 6, [7, 46, 6, 47, 34], ⟨247, true, (59013/500000)⟩⟩, ⟨.polynomial 43, [6, 48, 58, 49, 40], ⟨157, true, (9387/100000)⟩⟩, ⟨.polynomial 44, [70, 25, 64, 8, 37], ⟨14, true, (25321/250000)⟩⟩, ⟨.polynomial 33, [30, 49, 7, 55, 41], ⟨137, true, (202723/1000000)⟩⟩, ⟨.polynomial 10, [62, 26, 57, 70, 30, 69, 47], ⟨569, true, (211103/1000000)⟩⟩, ⟨.polynomial 11, [59, 27, 30, 70, 58, 33, 48], ⟨679, true, (149289/1000000)⟩⟩]
def state11 : List Endpoint := [⟨679, true, (149289/1000000)⟩, ⟨569, true, (211103/1000000)⟩, ⟨137, true, (202723/1000000)⟩, ⟨14, true, (25321/250000)⟩, ⟨157, true, (9387/100000)⟩, ⟨247, true, (59013/500000)⟩, ⟨246, true, (19727/200000)⟩, ⟨235, true, (4146/15625)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 45, [2, 73, 10, 71, 18, 22, 46], ⟨67, true, (4673/40000)⟩⟩, ⟨.polynomial 35, [72, 31, 68, 40, 29, 7, 49], ⟨369, true, (8043/62500)⟩⟩, ⟨.polynomial 46, [10, 62, 24, 20, 73, 12, 38], ⟨136, true, (112491/1000000)⟩⟩, ⟨.polynomial 47, [78, 55, 21, 6, 17, 61, 47], ⟨37, true, (41413/200000)⟩⟩, ⟨.polynomial 16, [77, 13, 68], ⟨25, true, (176367/500000)⟩⟩, ⟨.polynomial 48, [78, 4, 65], ⟨27, true, (12113/40000)⟩⟩, ⟨.polynomial 36, [72, 68, 3], ⟨123, true, (298491/1000000)⟩⟩, ⟨.polynomial 37, [73, 66, 5], ⟨239, true, (4917/15625)⟩⟩]
def state12 : List Endpoint := [⟨239, true, (4917/15625)⟩, ⟨123, true, (298491/1000000)⟩, ⟨27, true, (12113/40000)⟩, ⟨25, true, (176367/500000)⟩, ⟨37, true, (41413/200000)⟩, ⟨136, true, (112491/1000000)⟩, ⟨369, true, (8043/62500)⟩, ⟨67, true, (4673/40000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 17, [13, 71, 61], ⟨245, true, (152013/500000)⟩⟩, ⟨.polynomial 49, [15, 71, 46], ⟨124, true, (85373/200000)⟩⟩, ⟨.polynomial 20, [74, 69, 11], ⟨259, true, (397103/1000000)⟩⟩, ⟨.polynomial 22, [71, 70, 11], ⟨279, true, (335289/1000000)⟩⟩, ⟨.polynomial 50, [65, 64, 16], ⟨145, true, (27987/100000)⟩⟩, ⟨.polynomial 23, [5, 62], ⟨39, true, (90683/500000)⟩⟩, ⟨.polynomial 40, [3, 61], ⟨59, true, (64631/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [64, 81, 86, 88, 10, 87], ⟨56, true, (4169/25000)⟩⟩]
def state13 : List Endpoint := [⟨56, true, (4169/25000)⟩, ⟨59, true, (64631/500000)⟩, ⟨39, true, (90683/500000)⟩, ⟨145, true, (27987/100000)⟩, ⟨279, true, (335289/1000000)⟩, ⟨259, true, (397103/1000000)⟩, ⟨124, true, (85373/200000)⟩, ⟨245, true, (152013/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [65, 82, 87, 89, 19, 6, 74], ⟨146, true, (60121/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [66, 83, 88, 90, 87, 22, 74], ⟨467, true, (9837/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [67, 84, 89, 91, 87, 29, 73], ⟨156, true, (116869/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [68, 85, 90, 92, 35, 29, 21], ⟨167, true, (172639/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [65, 73, 83, 25, 31, 7], ⟨157, true, (23497/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [64, 46, 80, 27, 95, 24, 89], ⟨16, true, (46939/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [64, 23, 81, 86, 69, 7], ⟨56, false, (100719/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [65, 24, 82, 87, 14, 53], ⟨246, true, (49343/500000)⟩⟩]
def state14 : List Endpoint := [⟨246, true, (49343/500000)⟩, ⟨56, false, (100719/200000)⟩, ⟨16, true, (46939/500000)⟩, ⟨157, true, (23497/250000)⟩, ⟨167, true, (172639/1000000)⟩, ⟨156, true, (116869/500000)⟩, ⟨467, true, (9837/100000)⟩, ⟨146, true, (60121/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨246, true, (49343/500000)⟩, ⟨56, false, (100719/200000)⟩, ⟨16, true, (46939/500000)⟩, ⟨157, true, (23497/250000)⟩, ⟨167, true, (172639/1000000)⟩, ⟨156, true, (116869/500000)⟩, ⟨467, true, (9837/100000)⟩, ⟨146, true, (60121/250000)⟩, ⟨56, true, (4169/25000)⟩, ⟨39, true, (90683/500000)⟩, ⟨279, true, (335289/1000000)⟩, ⟨259, true, (397103/1000000)⟩, ⟨124, true, (85373/200000)⟩, ⟨245, true, (152013/500000)⟩, ⟨239, true, (4917/15625)⟩, ⟨123, true, (298491/1000000)⟩, ⟨27, true, (12113/40000)⟩, ⟨37, true, (41413/200000)⟩, ⟨14, true, (25321/250000)⟩, ⟨235, true, (4146/15625)⟩, ⟨49, true, (21109/100000)⟩, ⟨149, true, (1/5)⟩, ⟨249, true, (99/200)⟩, ⟨456, false, (550313/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 20, 27, 31, 51, 53, 54, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [27, 3, 39, 40, 26, 19, 15], ⟨237, true, (272929/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [28, 4, 40, 41, 14, 13], ⟨247, true, (59047/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [25, 39, 8, 42, 20, 57, 4], ⟨17, true, (23637/250000)⟩⟩, ⟨.polynomial 0, [62, 11, 53], ⟨25, true, (8819/25000)⟩⟩, ⟨.polynomial 28, [2, 53, 44], ⟨245, true, (152047/500000)⟩⟩, ⟨.polynomial 41, [5, 53, 12], ⟨124, true, (43217/100000)⟩⟩, ⟨.polynomial 30, [56, 54, 11], ⟨125, true, (209869/500000)⟩⟩, ⟨.polynomial 31, [55, 53, 11], ⟨127, true, (358639/1000000)⟩⟩]
def state15 : List Endpoint := [⟨127, true, (358639/1000000)⟩, ⟨125, true, (209869/500000)⟩, ⟨124, true, (43217/100000)⟩, ⟨245, true, (152047/500000)⟩, ⟨25, true, (8819/25000)⟩, ⟨17, true, (23637/250000)⟩, ⟨247, true, (59047/500000)⟩, ⟨237, true, (272929/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 51, [48, 47, 11], ⟨145, true, (69997/250000)⟩⟩, ⟨.polynomial 52, [49, 15, 46], ⟨456, true, (28437/100000)⟩⟩, ⟨.polynomial 2, [6, 67, 69, 68, 46], ⟨56, true, (83383/500000)⟩⟩, ⟨.polynomial 3, [69, 13, 68, 66, 12], ⟨13, true, (24073/250000)⟩⟩, ⟨.polynomial 32, [73, 7, 8, 38, 47], ⟨235, true, (265597/1000000)⟩⟩, ⟨.polynomial 42, [8, 58, 35, 63, 42], ⟨246, true, (49347/500000)⟩⟩, ⟨.polynomial 6, [9, 53, 8, 54, 41], ⟨247, true, (59481/500000)⟩⟩, ⟨.polynomial 43, [8, 55, 64, 6, 47], ⟨157, true, (9431/100000)⟩⟩]
def state16 : List Endpoint := [⟨157, true, (9431/100000)⟩, ⟨247, true, (59481/500000)⟩, ⟨246, true, (49347/500000)⟩, ⟨235, true, (265597/1000000)⟩, ⟨13, true, (24073/250000)⟩, ⟨56, true, (83383/500000)⟩, ⟨456, true, (28437/100000)⟩, ⟨145, true, (69997/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 44, [76, 37, 70, 10, 44], ⟨14, true, (102143/1000000)⟩⟩, ⟨.polynomial 33, [32, 56, 9, 61, 48], ⟨137, true, (51333/250000)⟩⟩, ⟨.polynomial 10, [68, 27, 63, 76, 29, 75, 54], ⟨569, true, (107599/500000)⟩⟩, ⟨.polynomial 11, [65, 28, 29, 76, 64, 36, 55], ⟨679, true, (31059/200000)⟩⟩, ⟨.polynomial 45, [2, 79, 12, 77, 19, 22, 53], ⟨67, true, (118291/1000000)⟩⟩, ⟨.polynomial 13, [47, 18, 65, 37, 36, 77, 52], ⟨37, true, (208401/1000000)⟩⟩, ⟨.polynomial 35, [79, 44, 75, 48, 31, 8, 57], ⟨369, true, (130263/1000000)⟩⟩, ⟨.polynomial 46, [11, 69, 25, 22, 80, 15, 47], ⟨136, true, (56893/500000)⟩⟩]
def state17 : List Endpoint := [⟨136, true, (56893/500000)⟩, ⟨369, true, (130263/1000000)⟩, ⟨37, true, (208401/1000000)⟩, ⟨67, true, (118291/1000000)⟩, ⟨679, true, (31059/200000)⟩, ⟨569, true, (107599/500000)⟩, ⟨137, true, (51333/250000)⟩, ⟨14, true, (102143/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 14, [68, 34, 63, 38, 67, 71, 54], ⟨137, true, (51403/250000)⟩⟩, ⟨.polynomial 16, [84, 14, 75], ⟨25, true, (176383/500000)⟩⟩, ⟨.polynomial 48, [85, 5, 72], ⟨27, true, (304291/1000000)⟩⟩, ⟨.polynomial 36, [79, 75, 3], ⟨123, true, (149893/500000)⟩⟩, ⟨.polynomial 37, [80, 73, 5], ⟨239, true, (316263/1000000)⟩⟩, ⟨.polynomial 17, [14, 78, 69], ⟨245, true, (152481/500000)⟩⟩, ⟨.polynomial 49, [16, 78, 37], ⟨124, true, (216089/500000)⟩⟩, ⟨.polynomial 20, [81, 76, 12], ⟨259, true, (200599/500000)⟩⟩]
def state18 : List Endpoint := [⟨259, true, (200599/500000)⟩, ⟨124, true, (216089/500000)⟩, ⟨245, true, (152481/500000)⟩, ⟨239, true, (316263/1000000)⟩, ⟨123, true, (149893/500000)⟩, ⟨27, true, (304291/1000000)⟩, ⟨25, true, (176383/500000)⟩, ⟨137, true, (51403/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨259, true, (200599/500000)⟩, ⟨124, true, (216089/500000)⟩, ⟨245, true, (152481/500000)⟩, ⟨239, true, (316263/1000000)⟩, ⟨123, true, (149893/500000)⟩, ⟨27, true, (304291/1000000)⟩, ⟨25, true, (176383/500000)⟩, ⟨137, true, (51403/250000)⟩, ⟨37, true, (208401/1000000)⟩, ⟨679, true, (31059/200000)⟩, ⟨569, true, (107599/500000)⟩, ⟨14, true, (102143/1000000)⟩, ⟨157, true, (9431/100000)⟩, ⟨247, true, (59481/500000)⟩, ⟨246, true, (49347/500000)⟩, ⟨235, true, (265597/1000000)⟩, ⟨456, true, (28437/100000)⟩, ⟨127, true, (358639/1000000)⟩, ⟨125, true, (209869/500000)⟩, ⟨17, true, (23637/250000)⟩, ⟨49, true, (21109/100000)⟩, ⟨149, true, (1/5)⟩, ⟨249, true, (99/200)⟩, ⟨456, false, (550313/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 15, 16, 17, 18, 19, 22, 24, 25, 29, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 22, [46, 45, 9], ⟨279, true, (68259/200000)⟩⟩, ⟨.polynomial 50, [41, 40, 13], ⟨145, true, (28031/100000)⟩⟩, ⟨.polynomial 53, [18, 27, 12], ⟨469, true, (31321/125000)⟩⟩, ⟨.polynomial 23, [6, 39], ⟨39, true, (91137/500000)⟩⟩, ⟨.polynomial 40, [4, 38], ⟨59, true, (26119/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [41, 57, 62, 64, 11, 63], ⟨56, true, (166767/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [42, 58, 63, 65, 17, 7, 50], ⟨146, true, (48423/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [43, 59, 64, 66, 63, 20, 50], ⟨467, true, (9857/100000)⟩⟩]
def state19 : List Endpoint := [⟨467, true, (9857/100000)⟩, ⟨146, true, (48423/200000)⟩, ⟨56, true, (166767/1000000)⟩, ⟨59, true, (26119/200000)⟩, ⟨39, true, (91137/500000)⟩, ⟨469, true, (31321/125000)⟩, ⟨145, true, (28031/100000)⟩, ⟨279, true, (68259/200000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [44, 60, 65, 67, 63, 26, 49], ⟨156, true, (117113/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [45, 61, 66, 68, 28, 26, 16], ⟨167, true, (21881/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [42, 50, 59, 23, 28, 8], ⟨157, true, (47177/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [41, 8, 56, 25, 71, 22, 65], ⟨16, true, (9397/100000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [41, 22, 57, 62, 46, 7], ⟨56, false, (50343/100000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [42, 23, 58, 63, 15, 35], ⟨246, true, (98801/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [41, 3, 53, 54, 40, 29, 18], ⟨237, true, (136659/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [42, 4, 54, 55, 17, 16], ⟨247, true, (119103/1000000)⟩⟩]
def state20 : List Endpoint := [⟨247, true, (119103/1000000)⟩, ⟨237, true, (136659/500000)⟩, ⟨246, true, (98801/1000000)⟩, ⟨56, false, (50343/100000)⟩, ⟨16, true, (9397/100000)⟩, ⟨157, true, (47177/500000)⟩, ⟨167, true, (21881/125000)⟩, ⟨156, true, (117113/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [39, 53, 8, 56, 27, 71, 4], ⟨17, true, (94709/1000000)⟩⟩, ⟨.polynomial 0, [76, 11, 67], ⟨25, true, (352767/1000000)⟩⟩, ⟨.polynomial 28, [2, 67, 58], ⟨245, true, (305103/1000000)⟩⟩, ⟨.polynomial 41, [5, 67, 12], ⟨124, true, (108479/250000)⟩⟩, ⟨.polynomial 30, [70, 68, 11], ⟨125, true, (210113/500000)⟩⟩, ⟨.polynomial 31, [69, 67, 11], ⟨127, true, (45131/125000)⟩⟩, ⟨.polynomial 51, [62, 61, 11], ⟨145, true, (140177/500000)⟩⟩, ⟨.polynomial 52, [63, 15, 60], ⟨456, true, (28457/100000)⟩⟩]
def state21 : List Endpoint := [⟨456, true, (28457/100000)⟩, ⟨145, true, (140177/500000)⟩, ⟨127, true, (45131/125000)⟩, ⟨125, true, (210113/500000)⟩, ⟨124, true, (108479/250000)⟩, ⟨245, true, (305103/1000000)⟩, ⟨25, true, (352767/1000000)⟩, ⟨17, true, (94709/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 3, [82, 12, 81, 79, 11], ⟨13, true, (96401/1000000)⟩⟩, ⟨.polynomial 32, [86, 6, 7, 51, 60], ⟨235, true, (33251/125000)⟩⟩, ⟨.polynomial 42, [7, 71, 48, 76, 55], ⟨246, true, (98819/1000000)⟩⟩, ⟨.polynomial 6, [8, 66, 7, 67, 54], ⟨247, true, (119407/1000000)⟩⟩, ⟨.polynomial 43, [7, 68, 77, 5, 60], ⟨157, true, (47213/500000)⟩⟩, ⟨.polynomial 44, [89, 50, 83, 9, 57], ⟨14, true, (4097/40000)⟩⟩, ⟨.polynomial 33, [34, 69, 8, 74, 61], ⟨137, true, (51659/250000)⟩⟩, ⟨.polynomial 10, [81, 27, 76, 89, 31, 88, 67], ⟨569, true, (13517/62500)⟩⟩]
def state22 : List Endpoint := [⟨569, true, (13517/62500)⟩, ⟨137, true, (51659/250000)⟩, ⟨14, true, (4097/40000)⟩, ⟨157, true, (47213/500000)⟩, ⟨247, true, (119407/1000000)⟩, ⟨246, true, (98819/1000000)⟩, ⟨235, true, (33251/125000)⟩, ⟨13, true, (96401/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 11, [78, 28, 31, 89, 77, 40, 68], ⟨679, true, (31413/200000)⟩⟩, ⟨.polynomial 45, [2, 92, 11, 90, 18, 21, 66], ⟨67, true, (29727/250000)⟩⟩, ⟨.polynomial 13, [60, 17, 78, 39, 38, 90, 65], ⟨37, true, (2093/10000)⟩⟩, ⟨.polynomial 35, [92, 57, 88, 61, 31, 8, 70], ⟨369, true, (65213/500000)⟩⟩, ⟨.polynomial 46, [11, 82, 24, 21, 93, 14, 60], ⟨136, true, (57141/500000)⟩⟩, ⟨.polynomial 14, [81, 36, 76, 40, 80, 84, 67], ⟨137, true, (208687/1000000)⟩⟩, ⟨.polynomial 48, [97, 4, 84], ⟨27, true, (76227/250000)⟩⟩, ⟨.polynomial 36, [91, 87, 2], ⟨123, true, (150141/500000)⟩⟩]
def state23 : List Endpoint := [⟨123, true, (150141/500000)⟩, ⟨27, true, (76227/250000)⟩, ⟨137, true, (208687/1000000)⟩, ⟨136, true, (57141/500000)⟩, ⟨369, true, (65213/500000)⟩, ⟨37, true, (2093/10000)⟩, ⟨67, true, (29727/250000)⟩, ⟨679, true, (31413/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨123, true, (150141/500000)⟩, ⟨27, true, (76227/250000)⟩, ⟨137, true, (208687/1000000)⟩, ⟨369, true, (65213/500000)⟩, ⟨37, true, (2093/10000)⟩, ⟨679, true, (31413/200000)⟩, ⟨569, true, (13517/62500)⟩, ⟨14, true, (4097/40000)⟩, ⟨157, true, (47213/500000)⟩, ⟨247, true, (119407/1000000)⟩, ⟨246, true, (98819/1000000)⟩, ⟨235, true, (33251/125000)⟩, ⟨456, true, (28457/100000)⟩, ⟨127, true, (45131/125000)⟩, ⟨125, true, (210113/500000)⟩, ⟨25, true, (352767/1000000)⟩, ⟨17, true, (94709/1000000)⟩, ⟨146, true, (48423/200000)⟩, ⟨49, true, (21109/100000)⟩, ⟨149, true, (1/5)⟩, ⟨249, true, (99/200)⟩, ⟨456, false, (550313/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 4, 5, 7, 8, 10, 11, 12, 13, 14, 16, 18, 19, 22, 23, 33, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 37, [50, 43, 3], ⟨239, true, (158213/500000)⟩⟩, ⟨.polynomial 17, [10, 48, 39], ⟨245, true, (305407/1000000)⟩⟩, ⟨.polynomial 49, [12, 48, 19], ⟨124, true, (216967/500000)⟩⟩, ⟨.polynomial 20, [51, 46, 9], ⟨259, true, (12571/31250)⟩⟩, ⟨.polynomial 22, [48, 47, 9], ⟨279, true, (68613/200000)⟩⟩, ⟨.polynomial 50, [43, 42, 13], ⟨145, true, (140213/500000)⟩⟩, ⟨.polynomial 53, [18, 29, 12], ⟨469, true, (125921/500000)⟩⟩, ⟨.polynomial 23, [6, 41], ⟨39, true, (5699/31250)⟩⟩]
def state24 : List Endpoint := [⟨39, true, (5699/31250)⟩, ⟨469, true, (125921/500000)⟩, ⟨145, true, (140213/500000)⟩, ⟨279, true, (68613/200000)⟩, ⟨259, true, (12571/31250)⟩, ⟨124, true, (216967/500000)⟩, ⟨245, true, (305407/1000000)⟩, ⟨239, true, (158213/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 40, [4, 40], ⟨59, true, (2046/15625)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [43, 59, 64, 66, 16, 6, 51], ⟨146, true, (242653/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [44, 60, 65, 67, 64, 19, 51], ⟨467, true, (49333/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [45, 61, 66, 68, 64, 25, 50], ⟨156, true, (234331/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [46, 62, 67, 69, 28, 25, 14], ⟨167, true, (176317/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [43, 51, 60, 22, 27, 7], ⟨157, true, (18887/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [42, 7, 57, 24, 72, 21, 66], ⟨16, true, (47/500)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [42, 21, 58, 63, 47, 6], ⟨56, false, (503387/1000000)⟩⟩]
def state25 : List Endpoint := [⟨56, false, (503387/1000000)⟩, ⟨16, true, (47/500)⟩, ⟨157, true, (18887/200000)⟩, ⟨167, true, (176317/1000000)⟩, ⟨156, true, (234331/1000000)⟩, ⟨467, true, (49333/500000)⟩, ⟨146, true, (242653/1000000)⟩, ⟨59, true, (2046/15625)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [43, 22, 59, 64, 14, 36], ⟨246, true, (12357/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [42, 3, 54, 55, 41, 28, 17], ⟨237, true, (273677/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [43, 4, 55, 56, 16, 15], ⟨247, true, (119459/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [40, 54, 8, 57, 26, 72, 4], ⟨17, true, (94761/1000000)⟩⟩, ⟨.polynomial 28, [1, 67, 58], ⟨245, true, (305459/1000000)⟩⟩, ⟨.polynomial 41, [4, 67, 11], ⟨124, true, (434509/1000000)⟩⟩, ⟨.polynomial 30, [70, 68, 10], ⟨125, true, (420331/1000000)⟩⟩, ⟨.polynomial 31, [69, 67, 10], ⟨127, true, (362317/1000000)⟩⟩]
def state26 : List Endpoint := [⟨127, true, (362317/1000000)⟩, ⟨125, true, (420331/1000000)⟩, ⟨124, true, (434509/1000000)⟩, ⟨245, true, (305459/1000000)⟩, ⟨17, true, (94761/1000000)⟩, ⟨247, true, (119459/1000000)⟩, ⟨237, true, (273677/1000000)⟩, ⟨246, true, (12357/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 51, [62, 61, 10], ⟨145, true, (56087/200000)⟩⟩, ⟨.polynomial 52, [63, 14, 60], ⟨456, true, (142333/500000)⟩⟩, ⟨.polynomial 3, [82, 11, 81, 79, 10], ⟨13, true, (19287/200000)⟩⟩, ⟨.polynomial 32, [86, 6, 42, 51, 60], ⟨235, true, (33269/125000)⟩⟩, ⟨.polynomial 42, [7, 71, 48, 76, 55], ⟨246, true, (98863/1000000)⟩⟩, ⟨.polynomial 6, [8, 66, 7, 67, 54], ⟨247, true, (2989/25000)⟩⟩, ⟨.polynomial 43, [7, 68, 77, 5, 60], ⟨157, true, (94451/1000000)⟩⟩, ⟨.polynomial 44, [89, 50, 83, 9, 57], ⟨14, true, (102521/1000000)⟩⟩]
def state27 : List Endpoint := [⟨14, true, (102521/1000000)⟩, ⟨157, true, (94451/1000000)⟩, ⟨247, true, (2989/25000)⟩, ⟨246, true, (98863/1000000)⟩, ⟨235, true, (33269/125000)⟩, ⟨13, true, (19287/200000)⟩, ⟨456, true, (142333/500000)⟩, ⟨145, true, (56087/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 10, [80, 24, 75, 88, 28, 87, 66], ⟨569, true, (108261/500000)⟩⟩, ⟨.polynomial 11, [77, 25, 28, 88, 76, 37, 67], ⟨679, true, (78829/500000)⟩⟩, ⟨.polynomial 45, [36, 91, 10, 89, 16, 19, 65], ⟨67, true, (119439/1000000)⟩⟩, ⟨.polynomial 13, [59, 15, 77, 36, 35, 89, 64], ⟨37, true, (52417/250000)⟩⟩, ⟨.polynomial 35, [91, 56, 87, 60, 28, 7, 69], ⟨369, true, (130451/1000000)⟩⟩, ⟨.polynomial 46, [10, 81, 22, 19, 92, 13, 59], ⟨136, true, (22911/200000)⟩⟩, ⟨.polynomial 14, [80, 33, 75, 37, 79, 83, 66], ⟨137, true, (209561/1000000)⟩⟩, ⟨.polynomial 48, [96, 4, 83], ⟨27, true, (305439/1000000)⟩⟩]
def state28 : List Endpoint := [⟨27, true, (305439/1000000)⟩, ⟨137, true, (209561/1000000)⟩, ⟨136, true, (22911/200000)⟩, ⟨369, true, (130451/1000000)⟩, ⟨37, true, (52417/250000)⟩, ⟨67, true, (119439/1000000)⟩, ⟨679, true, (78829/500000)⟩, ⟨569, true, (108261/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨27, true, (305439/1000000)⟩, ⟨137, true, (209561/1000000)⟩, ⟨136, true, (22911/200000)⟩, ⟨369, true, (130451/1000000)⟩, ⟨37, true, (52417/250000)⟩, ⟨679, true, (78829/500000)⟩, ⟨569, true, (108261/500000)⟩, ⟨14, true, (102521/1000000)⟩, ⟨157, true, (94451/1000000)⟩, ⟨247, true, (2989/25000)⟩, ⟨246, true, (98863/1000000)⟩, ⟨235, true, (33269/125000)⟩, ⟨456, true, (142333/500000)⟩, ⟨127, true, (362317/1000000)⟩, ⟨125, true, (420331/1000000)⟩, ⟨17, true, (94761/1000000)⟩, ⟨146, true, (242653/1000000)⟩, ⟨25, true, (352767/1000000)⟩, ⟨49, true, (21109/100000)⟩, ⟨149, true, (1/5)⟩, ⟨249, true, (99/200)⟩, ⟨456, false, (550313/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 20, 30, 55, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 36, [50, 46, 2], ⟨123, true, (60111/200000)⟩⟩, ⟨.polynomial 37, [51, 44, 4], ⟨239, true, (316451/1000000)⟩⟩, ⟨.polynomial 17, [11, 49, 40], ⟨245, true, (7639/25000)⟩⟩, ⟨.polynomial 49, [13, 49, 19], ⟨124, true, (108629/250000)⟩⟩, ⟨.polynomial 20, [52, 47, 10], ⟨259, true, (201261/500000)⟩⟩, ⟨.polynomial 22, [49, 48, 10], ⟨279, true, (171829/500000)⟩⟩, ⟨.polynomial 50, [44, 43, 14], ⟨145, true, (280451/1000000)⟩⟩, ⟨.polynomial 53, [19, 30, 13], ⟨469, true, (63047/250000)⟩⟩]
def state29 : List Endpoint := [⟨469, true, (63047/250000)⟩, ⟨145, true, (280451/1000000)⟩, ⟨279, true, (171829/500000)⟩, ⟨259, true, (201261/500000)⟩, ⟨124, true, (108629/250000)⟩, ⟨245, true, (7639/25000)⟩, ⟨239, true, (316451/1000000)⟩, ⟨123, true, (60111/200000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 23, [6, 42], ⟨39, true, (91191/500000)⟩⟩, ⟨.polynomial 40, [4, 41], ⟨59, true, (65513/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [44, 60, 65, 67, 17, 6, 52], ⟨146, true, (15177/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [45, 61, 66, 68, 65, 20, 52], ⟨467, true, (98699/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [46, 62, 67, 69, 65, 26, 51], ⟨156, true, (234353/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [47, 63, 68, 70, 28, 26, 14], ⟨167, true, (88403/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [44, 52, 61, 23, 28, 7], ⟨157, true, (94453/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [43, 7, 58, 25, 73, 22, 67], ⟨16, true, (9401/100000)⟩⟩]
def state30 : List Endpoint := [⟨16, true, (9401/100000)⟩, ⟨157, true, (94453/1000000)⟩, ⟨167, true, (88403/500000)⟩, ⟨156, true, (234353/1000000)⟩, ⟨467, true, (98699/1000000)⟩, ⟨146, true, (15177/62500)⟩, ⟨59, true, (65513/500000)⟩, ⟨39, true, (91191/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [43, 22, 59, 64, 48, 6], ⟨56, false, (503377/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [44, 23, 60, 65, 14, 37], ⟨246, true, (791/8000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [43, 3, 55, 56, 42, 29, 17], ⟨237, true, (273819/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [44, 4, 56, 57, 16, 15], ⟨247, true, (59789/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [41, 55, 8, 58, 27, 73, 4], ⟨17, true, (94779/1000000)⟩⟩, ⟨.polynomial 28, [1, 68, 59], ⟨245, true, (152789/500000)⟩⟩, ⟨.polynomial 41, [4, 68, 11], ⟨124, true, (434707/1000000)⟩⟩, ⟨.polynomial 30, [71, 69, 10], ⟨125, true, (420353/1000000)⟩⟩]
def state31 : List Endpoint := [⟨125, true, (420353/1000000)⟩, ⟨124, true, (434707/1000000)⟩, ⟨245, true, (152789/500000)⟩, ⟨17, true, (94779/1000000)⟩, ⟨247, true, (59789/500000)⟩, ⟨237, true, (273819/1000000)⟩, ⟨246, true, (791/8000)⟩, ⟨56, false, (503377/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 31, [70, 68, 10], ⟨127, true, (181403/500000)⟩⟩, ⟨.polynomial 51, [63, 62, 10], ⟨145, true, (280453/1000000)⟩⟩, ⟨.polynomial 52, [64, 14, 61], ⟨456, true, (284699/1000000)⟩⟩, ⟨.polynomial 3, [83, 11, 82, 80, 10], ⟨13, true, (19289/200000)⟩⟩, ⟨.polynomial 32, [87, 6, 45, 52, 61], ⟨235, true, (1331/5000)⟩⟩, ⟨.polynomial 42, [7, 72, 49, 77, 56], ⟨246, true, (98877/1000000)⟩⟩, ⟨.polynomial 6, [8, 67, 7, 68, 55], ⟨247, true, (29903/250000)⟩⟩, ⟨.polynomial 43, [7, 69, 78, 5, 61], ⟨157, true, (11807/125000)⟩⟩]
def state32 : List Endpoint := [⟨157, true, (11807/125000)⟩, ⟨247, true, (29903/250000)⟩, ⟨246, true, (98877/1000000)⟩, ⟨235, true, (1331/5000)⟩, ⟨13, true, (19289/200000)⟩, ⟨456, true, (284699/1000000)⟩, ⟨145, true, (280453/1000000)⟩, ⟨127, true, (181403/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 44, [90, 51, 84, 9, 58], ⟨14, true, (102553/1000000)⟩⟩, ⟨.polynomial 10, [81, 24, 76, 89, 28, 88, 67], ⟨569, true, (216579/1000000)⟩⟩, ⟨.polynomial 11, [78, 25, 28, 89, 77, 38, 68], ⟨679, true, (157867/1000000)⟩⟩, ⟨.polynomial 45, [36, 92, 10, 90, 16, 19, 66], ⟨67, true, (14957/125000)⟩⟩, ⟨.polynomial 13, [60, 15, 78, 36, 35, 90, 65], ⟨37, true, (5249/25000)⟩⟩, ⟨.polynomial 35, [92, 57, 88, 61, 28, 7, 70], ⟨369, true, (130457/1000000)⟩⟩, ⟨.polynomial 46, [10, 82, 22, 19, 93, 13, 60], ⟨136, true, (5733/50000)⟩⟩, ⟨.polynomial 14, [81, 33, 76, 37, 80, 84, 67], ⟨137, true, (209851/1000000)⟩⟩]
def state33 : List Endpoint := [⟨137, true, (209851/1000000)⟩, ⟨136, true, (5733/50000)⟩, ⟨369, true, (130457/1000000)⟩, ⟨37, true, (5249/25000)⟩, ⟨67, true, (14957/125000)⟩, ⟨679, true, (157867/1000000)⟩, ⟨569, true, (216579/1000000)⟩, ⟨14, true, (102553/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨137, true, (209851/1000000)⟩, ⟨136, true, (5733/50000)⟩, ⟨369, true, (130457/1000000)⟩, ⟨37, true, (5249/25000)⟩, ⟨67, true, (14957/125000)⟩, ⟨679, true, (157867/1000000)⟩, ⟨569, true, (216579/1000000)⟩, ⟨14, true, (102553/1000000)⟩, ⟨157, true, (11807/125000)⟩, ⟨247, true, (29903/250000)⟩, ⟨246, true, (98877/1000000)⟩, ⟨235, true, (1331/5000)⟩, ⟨456, true, (284699/1000000)⟩, ⟨127, true, (181403/500000)⟩, ⟨125, true, (420353/1000000)⟩, ⟨17, true, (94779/1000000)⟩, ⟨146, true, (15177/62500)⟩, ⟨25, true, (352767/1000000)⟩, ⟨49, true, (21109/100000)⟩, ⟨149, true, (1/5)⟩, ⟨249, true, (99/200)⟩, ⟨456, false, (550313/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 19, 29, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 48, [57, 4, 44], ⟨27, true, (38207/125000)⟩⟩, ⟨.polynomial 36, [51, 47, 2], ⟨123, true, (15033/50000)⟩⟩, ⟨.polynomial 37, [52, 45, 4], ⟨239, true, (316457/1000000)⟩⟩, ⟨.polynomial 17, [12, 50, 41], ⟨245, true, (76403/250000)⟩⟩, ⟨.polynomial 49, [14, 50, 20], ⟨124, true, (434709/1000000)⟩⟩, ⟨.polynomial 20, [53, 48, 11], ⟨259, true, (402579/1000000)⟩⟩, ⟨.polynomial 22, [50, 49, 11], ⟨279, true, (343867/1000000)⟩⟩, ⟨.polynomial 50, [45, 44, 15], ⟨145, true, (35057/125000)⟩⟩]
def state34 : List Endpoint := [⟨145, true, (35057/125000)⟩, ⟨279, true, (343867/1000000)⟩, ⟨259, true, (402579/1000000)⟩, ⟨124, true, (434709/1000000)⟩, ⟨245, true, (76403/250000)⟩, ⟨239, true, (316457/1000000)⟩, ⟨123, true, (15033/50000)⟩, ⟨27, true, (38207/125000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 53, [20, 31, 14], ⟨469, true, (126139/500000)⟩⟩, ⟨.polynomial 23, [6, 43], ⟨39, true, (91193/500000)⟩⟩, ⟨.polynomial 40, [4, 42], ⟨59, true, (32761/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [45, 61, 66, 68, 18, 6, 53], ⟨146, true, (60723/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [46, 62, 67, 69, 66, 21, 53], ⟨467, true, (9871/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [47, 63, 68, 70, 66, 27, 52], ⟨156, true, (117179/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [48, 64, 69, 71, 29, 27, 14], ⟨167, true, (22123/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [43, 6, 58, 25, 73, 22, 67], ⟨16, true, (94013/1000000)⟩⟩]
def state35 : List Endpoint := [⟨16, true, (94013/1000000)⟩, ⟨167, true, (22123/125000)⟩, ⟨156, true, (117179/500000)⟩, ⟨467, true, (9871/100000)⟩, ⟨146, true, (60723/250000)⟩, ⟨59, true, (32761/250000)⟩, ⟨39, true, (91193/500000)⟩, ⟨469, true, (126139/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [43, 22, 59, 64, 48, 5], ⟨56, false, (4027/8000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [44, 23, 60, 65, 13, 37], ⟨246, true, (98881/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [43, 26, 55, 56, 42, 29, 16], ⟨237, true, (68467/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [44, 27, 56, 57, 15, 14], ⟨247, true, (119617/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [41, 55, 7, 58, 27, 73, 4], ⟨17, true, (18957/200000)⟩⟩, ⟨.polynomial 28, [1, 68, 59], ⟨245, true, (305617/1000000)⟩⟩, ⟨.polynomial 41, [4, 68, 10], ⟨124, true, (434773/1000000)⟩⟩, ⟨.polynomial 30, [71, 69, 9], ⟨125, true, (210179/500000)⟩⟩]
def state36 : List Endpoint := [⟨125, true, (210179/500000)⟩, ⟨124, true, (434773/1000000)⟩, ⟨245, true, (305617/1000000)⟩, ⟨17, true, (18957/200000)⟩, ⟨247, true, (119617/1000000)⟩, ⟨237, true, (68467/250000)⟩, ⟨246, true, (98881/1000000)⟩, ⟨56, false, (4027/8000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 31, [70, 68, 9], ⟨127, true, (45373/125000)⟩⟩, ⟨.polynomial 52, [63, 12, 60], ⟨456, true, (28471/100000)⟩⟩, ⟨.polynomial 3, [82, 10, 81, 79, 9], ⟨13, true, (1507/15625)⟩⟩, ⟨.polynomial 32, [86, 5, 44, 51, 60], ⟨235, true, (33277/125000)⟩⟩, ⟨.polynomial 42, [6, 71, 48, 76, 55], ⟨246, true, (49441/500000)⟩⟩, ⟨.polynomial 6, [7, 66, 6, 67, 54], ⟨247, true, (29907/250000)⟩⟩, ⟨.polynomial 43, [6, 68, 77, 22, 60], ⟨157, true, (94457/1000000)⟩⟩, ⟨.polynomial 44, [89, 50, 83, 8, 57], ⟨14, true, (102563/1000000)⟩⟩]
def state37 : List Endpoint := [⟨14, true, (102563/1000000)⟩, ⟨157, true, (94457/1000000)⟩, ⟨247, true, (29907/250000)⟩, ⟨246, true, (49441/500000)⟩, ⟨235, true, (33277/125000)⟩, ⟨13, true, (1507/15625)⟩, ⟨456, true, (28471/100000)⟩, ⟨127, true, (45373/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 10, [80, 22, 75, 88, 26, 87, 66], ⟨569, true, (13537/62500)⟩⟩, ⟨.polynomial 11, [77, 23, 26, 88, 76, 36, 67], ⟨679, true, (19747/125000)⟩⟩, ⟨.polynomial 45, [34, 91, 9, 89, 15, 18, 65], ⟨67, true, (11973/100000)⟩⟩, ⟨.polynomial 13, [59, 14, 77, 34, 33, 89, 64], ⟨37, true, (105039/500000)⟩⟩, ⟨.polynomial 35, [91, 56, 87, 60, 26, 7, 69], ⟨369, true, (65229/500000)⟩⟩, ⟨.polynomial 46, [10, 81, 21, 18, 92, 12, 59], ⟨136, true, (114697/1000000)⟩⟩, ⟨.polynomial 14, [80, 31, 75, 35, 79, 83, 66], ⟨137, true, (209953/1000000)⟩⟩, ⟨.polynomial 48, [96, 4, 83], ⟨27, true, (30573/100000)⟩⟩]
def state38 : List Endpoint := [⟨27, true, (30573/100000)⟩, ⟨137, true, (209953/1000000)⟩, ⟨136, true, (114697/1000000)⟩, ⟨369, true, (65229/500000)⟩, ⟨37, true, (105039/500000)⟩, ⟨67, true, (11973/100000)⟩, ⟨679, true, (19747/125000)⟩, ⟨569, true, (13537/62500)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨27, true, (30573/100000)⟩, ⟨137, true, (209953/1000000)⟩, ⟨136, true, (114697/1000000)⟩, ⟨369, true, (65229/500000)⟩, ⟨37, true, (105039/500000)⟩, ⟨679, true, (19747/125000)⟩, ⟨569, true, (13537/62500)⟩, ⟨14, true, (102563/1000000)⟩, ⟨157, true, (94457/1000000)⟩, ⟨247, true, (29907/250000)⟩, ⟨246, true, (49441/500000)⟩, ⟨235, true, (33277/125000)⟩, ⟨456, true, (28471/100000)⟩, ⟨127, true, (45373/125000)⟩, ⟨17, true, (18957/200000)⟩, ⟨146, true, (60723/250000)⟩, ⟨39, true, (91193/500000)⟩, ⟨25, true, (352767/1000000)⟩, ⟨49, true, (21109/100000)⟩, ⟨149, true, (1/5)⟩, ⟨249, true, (99/200)⟩, ⟨456, false, (550313/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 19, 28, 30, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 36, [48, 44, 2], ⟨123, true, (300697/1000000)⟩⟩, ⟨.polynomial 37, [49, 42, 4], ⟨239, true, (158229/500000)⟩⟩, ⟨.polynomial 17, [11, 47, 39], ⟨245, true, (76407/250000)⟩⟩, ⟨.polynomial 49, [13, 47, 18], ⟨124, true, (217387/500000)⟩⟩, ⟨.polynomial 20, [50, 45, 10], ⟨259, true, (12581/31250)⟩⟩, ⟨.polynomial 22, [47, 46, 10], ⟨279, true, (42997/125000)⟩⟩, ⟨.polynomial 50, [43, 42, 14], ⟨145, true, (280457/1000000)⟩⟩, ⟨.polynomial 53, [19, 30, 13], ⟨469, true, (126151/500000)⟩⟩]
def state39 : List Endpoint := [⟨469, true, (126151/500000)⟩, ⟨145, true, (280457/1000000)⟩, ⟨279, true, (42997/125000)⟩, ⟨259, true, (12581/31250)⟩, ⟨124, true, (217387/500000)⟩, ⟨245, true, (76407/250000)⟩, ⟨239, true, (158229/500000)⟩, ⟨123, true, (300697/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 40, [3, 39], ⟨59, true, (131049/1000000)⟩⟩, ⟨.polynomial 54, [2], ⟨134, false, (719543/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [43, 58, 63, 65, 17, 6, 50], ⟨146, true, (7591/31250)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [44, 59, 64, 66, 63, 20, 50], ⟨467, true, (98713/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [45, 60, 65, 67, 26, 25, 13], ⟨167, true, (177047/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [41, 5, 54, 23, 69, 20, 63], ⟨16, true, (47007/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [41, 20, 55, 60, 45, 5], ⟨56, false, (251687/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [42, 21, 56, 61, 12, 35], ⟨246, true, (98883/1000000)⟩⟩]
def state40 : List Endpoint := [⟨246, true, (98883/1000000)⟩, ⟨56, false, (251687/500000)⟩, ⟨16, true, (47007/500000)⟩, ⟨167, true, (177047/1000000)⟩, ⟨467, true, (98713/1000000)⟩, ⟨146, true, (7591/31250)⟩, ⟨134, false, (719543/1000000)⟩, ⟨59, true, (131049/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [41, 24, 52, 53, 40, 27, 15], ⟨237, true, (54777/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [42, 25, 53, 54, 14, 13], ⟨247, true, (11963/100000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [39, 52, 6, 55, 25, 69, 4], ⟨17, true, (94787/1000000)⟩⟩, ⟨.polynomial 28, [1, 64, 56], ⟨245, true, (30563/100000)⟩⟩, ⟨.polynomial 41, [4, 64, 9], ⟨124, true, (86959/200000)⟩⟩, ⟨.polynomial 31, [65, 63, 8], ⟨127, true, (363047/1000000)⟩⟩, ⟨.polynomial 52, [59, 10, 56], ⟨456, true, (284713/1000000)⟩⟩, ⟨.polynomial 3, [77, 9, 76, 74, 8], ⟨13, true, (96449/1000000)⟩⟩]
def state41 : List Endpoint := [⟨13, true, (96449/1000000)⟩, ⟨456, true, (284713/1000000)⟩, ⟨127, true, (363047/1000000)⟩, ⟨124, true, (86959/200000)⟩, ⟨245, true, (30563/100000)⟩, ⟨17, true, (94787/1000000)⟩, ⟨247, true, (11963/100000)⟩, ⟨237, true, (54777/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 32, [81, 4, 41, 48, 56], ⟨235, true, (266221/1000000)⟩⟩, ⟨.polynomial 42, [5, 66, 45, 71, 52], ⟨246, true, (24721/250000)⟩⟩, ⟨.polynomial 6, [6, 62, 5, 63, 51], ⟨247, true, (59817/500000)⟩⟩, ⟨.polynomial 44, [83, 46, 77, 6, 53], ⟨14, true, (102567/1000000)⟩⟩, ⟨.polynomial 10, [74, 44, 69, 82, 23, 81, 61], ⟨569, true, (43319/200000)⟩⟩, ⟨.polynomial 11, [71, 45, 23, 82, 70, 33, 62], ⟨679, true, (19753/125000)⟩⟩, ⟨.polynomial 13, [54, 11, 70, 30, 29, 82, 59], ⟨37, true, (105059/500000)⟩⟩, ⟨.polynomial 35, [84, 51, 80, 55, 47, 5, 63], ⟨369, true, (130459/1000000)⟩⟩]
def state42 : List Endpoint := [⟨369, true, (130459/1000000)⟩, ⟨37, true, (105059/500000)⟩, ⟨679, true, (19753/125000)⟩, ⟨569, true, (43319/200000)⟩, ⟨14, true, (102567/1000000)⟩, ⟨247, true, (59817/500000)⟩, ⟨246, true, (24721/250000)⟩, ⟨235, true, (266221/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨369, true, (130459/1000000)⟩, ⟨37, true, (105059/500000)⟩, ⟨679, true, (19753/125000)⟩, ⟨569, true, (43319/200000)⟩, ⟨14, true, (102567/1000000)⟩, ⟨247, true, (59817/500000)⟩, ⟨246, true, (24721/250000)⟩, ⟨235, true, (266221/1000000)⟩, ⟨13, true, (96449/1000000)⟩, ⟨456, true, (284713/1000000)⟩, ⟨127, true, (363047/1000000)⟩, ⟨17, true, (94787/1000000)⟩, ⟨237, true, (54777/200000)⟩, ⟨56, false, (251687/500000)⟩, ⟨16, true, (47007/500000)⟩, ⟨146, true, (7591/31250)⟩, ⟨134, false, (719543/1000000)⟩, ⟨279, true, (42997/125000)⟩, ⟨239, true, (158229/500000)⟩, ⟨157, true, (94457/1000000)⟩, ⟨25, true, (352767/1000000)⟩, ⟨49, true, (21109/100000)⟩, ⟨149, true, (1/5)⟩, ⟨27, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 17, 18, 21, 22, 26, 30, 40, 49, 50, 51, 54, 55, 56, 57, 60, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 85, 86, 87, 88, 89] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 46, [8, 39, 14, 12, 48, 10, 23], ⟨136, true, (11471/100000)⟩⟩, ⟨.polynomial 14, [38, 18, 34, 19, 37, 41, 28], ⟨137, true, (105003/500000)⟩⟩, ⟨.polynomial 36, [47, 43, 1], ⟨123, true, (30071/100000)⟩⟩, ⟨.polynomial 37, [48, 41, 3], ⟨239, true, (316459/1000000)⟩⟩, ⟨.polynomial 17, [9, 46, 38], ⟨245, true, (152817/500000)⟩⟩, ⟨.polynomial 49, [11, 46, 20], ⟨124, true, (108699/250000)⟩⟩, ⟨.polynomial 20, [49, 44, 9], ⟨259, true, (80519/200000)⟩⟩, ⟨.polynomial 22, [46, 45, 9], ⟨279, true, (43003/125000)⟩⟩]
def state43 : List Endpoint := [⟨279, true, (43003/125000)⟩, ⟨259, true, (80519/200000)⟩, ⟨124, true, (108699/250000)⟩, ⟨245, true, (152817/500000)⟩, ⟨239, true, (316459/1000000)⟩, ⟨123, true, (30071/100000)⟩, ⟨137, true, (105003/500000)⟩, ⟨136, true, (11471/100000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 53, [17, 32, 11], ⟨469, true, (63077/250000)⟩⟩, ⟨.polynomial 23, [5, 40], ⟨39, true, (182387/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [41, 55, 58, 60, 21, 20, 8], ⟨167, true, (177073/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [38, 2, 49, 17, 62, 15, 57], ⟨16, true, (18803/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [38, 31, 45, 46, 37, 19, 9], ⟨237, true, (27389/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [39, 32, 46, 47, 8, 7], ⟨247, true, (23927/200000)⟩⟩, ⟨.polynomial 28, [0, 56, 48], ⟨245, true, (61127/200000)⟩⟩, ⟨.polynomial 31, [56, 54, 4], ⟨127, true, (363073/1000000)⟩⟩]
def state44 : List Endpoint := [⟨127, true, (363073/1000000)⟩, ⟨245, true, (61127/200000)⟩, ⟨247, true, (23927/200000)⟩, ⟨237, true, (27389/100000)⟩, ⟨16, true, (18803/200000)⟩, ⟨167, true, (177073/1000000)⟩, ⟨39, true, (182387/1000000)⟩, ⟨469, true, (63077/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 3, [65, 4, 64, 63, 29], ⟨13, true, (1929/20000)⟩⟩, ⟨.polynomial 32, [69, 2, 37, 42, 47], ⟨235, true, (266223/1000000)⟩⟩, ⟨.polynomial 10, [61, 8, 56, 67, 11, 66, 49], ⟨569, true, (54149/250000)⟩⟩, ⟨.polynomial 11, [58, 9, 11, 67, 57, 20, 50], ⟨679, true, (158043/1000000)⟩⟩, ⟨.polynomial 45, [18, 70, 4, 68, 7, 8, 48], ⟨67, true, (14971/125000)⟩⟩, ⟨.polynomial 46, [4, 60, 9, 8, 69, 5, 44], ⟨136, true, (22943/200000)⟩⟩, ⟨.polynomial 48, [72, 1, 61], ⟨27, true, (38221/125000)⟩⟩, ⟨.polynomial 36, [68, 64, 1], ⟨123, true, (60143/200000)⟩⟩]
def state45 : List Endpoint := [⟨123, true, (60143/200000)⟩, ⟨27, true, (38221/125000)⟩, ⟨136, true, (22943/200000)⟩, ⟨67, true, (14971/125000)⟩, ⟨679, true, (158043/1000000)⟩, ⟨569, true, (54149/250000)⟩, ⟨235, true, (266223/1000000)⟩, ⟨13, true, (1929/20000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨123, true, (60143/200000)⟩, ⟨27, true, (38221/125000)⟩, ⟨136, true, (22943/200000)⟩, ⟨679, true, (158043/1000000)⟩, ⟨569, true, (54149/250000)⟩, ⟨235, true, (266223/1000000)⟩, ⟨127, true, (363073/1000000)⟩, ⟨16, true, (18803/200000)⟩, ⟨134, false, (719543/1000000)⟩, ⟨157, true, (94457/1000000)⟩, ⟨49, true, (21109/100000)⟩, ⟨149, true, (1/5)⟩, ⟨234, true, (279/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 4, 5, 6, 8, 12, 40, 43, 45, 46, 49, 50, 53, 56, 57, 58, 59, 62, 63, 65, 66, 67, 68, 69, 70, 72, 75, 76] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 20, [23, 19, 4], ⟨259, true, (100649/250000)⟩⟩, ⟨.polynomial 22, [21, 20, 4], ⟨279, true, (344043/1000000)⟩⟩, ⟨.polynomial 40, [1, 16], ⟨59, true, (2621/20000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [16, 12, 19, 20, 15, 8, 3], ⟨237, true, (68473/250000)⟩⟩]
def state46 : List Endpoint := [⟨237, true, (68473/250000)⟩, ⟨59, true, (2621/20000)⟩, ⟨279, true, (344043/1000000)⟩, ⟨259, true, (100649/250000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-21109/100000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-2621/20000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-100649/250000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((719543/1000000),[])]
def factor9 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-1/5),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-54149/250000),[])]
def factor13 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-18803/200000),[])]
def factor14 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-22943/200000),[])]
def factor15 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-38221/125000),[])]
def factor16 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-68473/250000),[])]
def factor17 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-158043/1000000),[])]
def factor18 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-363073/1000000),[])]
def factor24 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-344043/1000000),[])]
def factor26 : Polynomial := [(1,[2]),(-1,[4])]
def factor27 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[3]), (-1,[0]), ((-21/250),[])]
def factor34 : Polynomial := [(1,[7]), (-1,[0])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state46, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨49, true, (21109/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((21109/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (2621/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((2621/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨259, true, (100649/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((100649/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (719543/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((719543/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (1/5)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((1/5):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (54149/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((54149/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (18803/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((18803/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (22943/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((22943/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨27, true, (38221/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((38221/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (68473/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((68473/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (158043/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((158043/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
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
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (363073/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((363073/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (344043/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((344043/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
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
  · have he := p.order.2
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((370523/1000000),(31657/55000)), ((18917/100000),(48971/125000)), ((76029/125000),(429207/500000)), ((454523/1000000),(791449/1000000)), ((733/1250),(429207/500000)), ((151977/250000),(862143/1000000)), ((69201/250000),(232839/500000)), ((134607/1000000),(344337/1000000)), ((527847/1000000),(220/251)), ((6751/12500),(220/251)), ((387173/500000),1), ((134607/1000000),(34629/62500)), ((18917/100000),(473899/1000000)), ((159247/200000),1)]

def box0 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((151977/250000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((45951/250000),(31657/55000)), ((304369/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(370523/1000000)⟩, ⟨0,1,false,(48971/125000)⟩, ⟨0,2,true,(76029/125000)⟩, ⟨1,1,true,(45951/250000)⟩, ⟨1,5,true,(151977/250000)⟩, ⟨2,13,true,(588269/1000000)⟩, ⟨3,13,true,(304369/500000)⟩, ⟨4,12,true,(45951/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(874703/1000000)), ((23343/55000),(791449/1000000)), ((733/1250),(220/251)), ((151977/250000),(865741/1000000)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((387173/500000),1), ((134259/1000000),(31657/55000)), ((45951/250000),(473899/1000000)), ((90119/125000),1)]
def cutGroup1 : List Cut := [⟨5,11,true,(134259/1000000)⟩, ⟨6,4,true,(733/1250)⟩, ⟨6,12,false,(473899/1000000)⟩, ⟨7,2,false,(874703/1000000)⟩, ⟨7,10,true,(387173/500000)⟩, ⟨8,3,false,(791449/1000000)⟩, ⟨9,13,true,(90119/125000)⟩, ⟨10,5,false,(865741/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(874703/1000000)), ((23343/55000),(791449/1000000)), ((733/1250),(220/251)), ((151977/250000),(865741/1000000)), ((37969/200000),(303099/500000)), ((134607/1000000),(273347/500000)), ((290251/1000000),(220/251)), ((99107/250000),(220/251)), ((387173/500000),1), ((134259/1000000),(31657/55000)), ((45951/250000),(473899/1000000)), ((159247/200000),1)]
def cutGroup2 : List Cut := [⟨10,13,true,(159247/200000)⟩, ⟨11,7,true,(134607/1000000)⟩, ⟨12,7,false,(42957/62500)⟩, ⟨13,6,true,(37969/200000)⟩, ⟨14,6,false,(303099/500000)⟩, ⟨14,7,false,(273347/500000)⟩, ⟨15,8,true,(290251/1000000)⟩, ⟨16,9,true,(99107/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(874703/1000000)), ((23343/55000),(791449/1000000)), ((733/1250),(220/251)), ((151977/250000),(865741/1000000)), ((69201/250000),(232839/500000)), ((134607/1000000),(344337/1000000)), ((25907/62500),(220/251)), ((6751/12500),(220/251)), ((387173/500000),1), ((134259/1000000),(31657/55000)), ((45951/250000),(473899/1000000)), ((159247/200000),1)]
def cutGroup3 : List Cut := [⟨17,8,true,(367291/1000000)⟩, ⟨18,9,true,(6751/12500)⟩, ⟨19,6,false,(63571/125000)⟩, ⟨19,7,false,(344337/1000000)⟩, ⟨20,6,false,(232839/500000)⟩, ⟨21,6,true,(5453/25000)⟩, ⟨22,6,true,(69201/250000)⟩, ⟨23,8,true,(25907/62500)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(429207/500000)), ((23343/55000),(791449/1000000)), ((733/1250),(429207/500000)), ((151977/250000),(862143/1000000)), ((69201/250000),(232839/500000)), ((134607/1000000),(344337/1000000)), ((527847/1000000),(220/251)), ((6751/12500),(220/251)), ((387173/500000),1), ((134607/1000000),(34629/62500)), ((45951/250000),(473899/1000000)), ((159247/200000),1)]
def cutGroup4 : List Cut := [⟨24,8,true,(247119/500000)⟩, ⟨25,8,true,(527847/1000000)⟩, ⟨26,4,false,(874703/1000000)⟩, ⟨27,11,true,(134607/1000000)⟩, ⟨28,2,false,(429207/500000)⟩, ⟨28,11,false,(34629/62500)⟩, ⟨29,4,false,(429207/500000)⟩, ⟨30,5,false,(862143/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨31,12,true,(18917/100000)⟩, ⟨32,1,true,(18917/100000)⟩, ⟨33,3,true,(454523/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state46, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  exact hbox

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state46, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor34.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor34 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : False := by
  have hs := signs_hold p hc hEHQ hACP hBFP hBHP hBPS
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
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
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
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  exact coordinate_false p hs hstate46

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmmpmp
