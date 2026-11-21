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

/-! The scalar contradiction of the AB/EF route rmmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmmmpm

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

def facts : List SFact := [Bracket.fact (2,5,6) true, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (6,8,0) true, Bracket.fact (4,6,1) false, Bracket.fact (4,6,9) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,1) false, Bracket.fact (7,2,5) false, Bracket.fact (6,9,3) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (5,6,3) true, Bracket.fact (6,0,9) false, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (5,6,3) true) :: (Bracket.fact (6,0,9) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨2, .central false, .hull 3, .hull 6, false, true⟩, ⟨2, .hull 6, .central true, .hull 3, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨2, .central false, .hull 4, .hull 6, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (6,8,2) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (6,8,0) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (4,6,0) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨0, .hull 4, .central false, .hull 2, false, false⟩, ⟨6, .hull 6, .central false, .hull 4, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨0, .hull 3, .central false, .hull 2, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
  let tb21 := (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: tb16
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩]) ht16 (by rfl)
  have hf21 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,6)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (2,5,6) true
    change 0 < sarea (W 2) (W 5) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb22 := (Bracket.fact (2,5,6) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨459, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨28, false, (31657/55000)⟩, ⟨27, false, (514555822101/759275000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨289, true, (279/1000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (279/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨29, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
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
    cap_seed hs (0,2,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((31657/55000))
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
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,4,7⟩
def clause : Clause := [[(-1,[23, 47]), (1,[24, 37]), (-1,[27, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,6⟩
def clause : Clause := [[(1,[23, 56]), (-1,[25, 36]), (-1,[26, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(-1,[35, 16]), (1,[13, 56]), (-1,[36, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,4,5⟩
def clause : Clause := [[(-1,[23, 245]), (1,[24, 235]), (-1,[25, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [[(-1,[345, 147]), (-1,[134, 457]), (1,[347, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (-1,[45, 357]), (1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,2,3,4,9⟩
def clause : Clause := [[(-1,[235, 459]), (1,[245, 359]), (-1,[259, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 3 2 5 1 6
def clause : Clause := [[(-1,[125, 36]), (1,[156, 23]), (-1,[126, 35]), (-1,[256, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 3 2 5 1 9
def clause : Clause := [[(1,[125, 39]), (-1,[159, 23]), (-1,[129, 35]), (-1,[259, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(-1,[256, 39]), (1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 3 2 6 7 9
def clause : Clause := [[(-1,[267, 39]), (1,[679, 23]), (-1,[279, 36]), (-1,[269, 37])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 6 8 9
def clause : Clause := [[(-1,[268, 39]), (1,[689, 23]), (-1,[289, 36]), (-1,[269, 38])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 9 3 4 1 7
def clause : Clause := [[(-1,[134, 279]), (-1,[147, 239]), (1,[137, 249]), (-1,[347, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [[(-1,[357, 149]), (-1,[579, 134]), (1,[379, 145]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 1 7 0 2 3 6
def clause : Clause := [[(1,[23, 167]), (-1,[236, 17]), (-1,[36, 127]), (-1,[26, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 6 9 3 4 5 1
def clause : Clause := [[(-1,[345, 169]), (-1,[145, 369]), (1,[135, 469]), (-1,[134, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.supportPent (3,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.supportPent (7,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.supportPent (8,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.supportPent (4,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[(2,3,4)]),(-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := earSupportTerms (3,2,0,7,4) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 0 9 3 4 5 1
def clause : Clause := [[(-1,[345, 19]), (-1,[145, 39]), (1,[135, 49]), (-1,[134, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 6 0 2 4 1
def clause : Clause := [[(1,[24, 136]), (-1,[124, 36]), (-1,[14, 236]), (-1,[12, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 3 6 0 2 4 9
def clause : Clause := [[(1,[24, 369]), (-1,[249, 36]), (-1,[49, 236]), (-1,[29, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [[(1,[245, 379]), (-1,[459, 237]), (-1,[259, 347]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(-1,[235, 147]), (1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 1 7 2 3 4 5
def clause : Clause := [[(-1,[234, 157]), (-1,[345, 127]), (1,[245, 137]), (-1,[235, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,4,5,9)
def clause : Clause := [[(-1,[245]), (-1,[259]), (1,[249]), (1,[459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (3,4,5,9)
def clause : Clause := [[(-1,[345]), (-1,[359]), (1,[349]), (1,[459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.quad (2,4,5,9) [6, 7] true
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
def rel : Relation := Relation.plucker ⟨3,2,5,8,9⟩
def clause : Clause := [[(1,[235, 389]), (-1,[238, 359]), (-1,[239, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨4,2,3,5,9⟩
def clause : Clause := [[(-1,[234, 459]), (1,[245, 349]), (-1,[249, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨5,2,4,1,7⟩
def clause : Clause := [[(1,[245, 157]), (-1,[125, 457]), (-1,[257, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (-1,[124, 36]), (1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (1,[136, 24]), (-1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(-1,[36, 249]), (1,[369, 24]), (-1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 3 7 2 4 5 1
def clause : Clause := [[(1,[245, 137]), (-1,[145, 237]), (-1,[125, 347]), (-1,[124, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,2,3) 6
def clause : Clause := [[(1,[23]), (-1,[26]), (-1,[236]), (-1,[36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨2,0,3,4,6⟩
def clause : Clause := [[(-1,[23, 246]), (1,[24, 236]), (-1,[26, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,2,3,6)
def clause : Clause := [[(1,[23]), (-1,[36]), (-1,[26]), (-1,[236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(-1,[25, 457]), (-1,[45, 257]), (1,[57, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 0 6 2 3 1 7
def clause : Clause := [[(1,[123, 67]), (-1,[137, 26]), (-1,[127, 36]), (-1,[237, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [[(-1,[26]), (-1,[67]), (1,[27]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C35.terms (by simpa [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.1) (by decide +kernel),
    signed_clause hs C36.terms (by
      have h := p.upper_area.1
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C37.terms (by
      have h := p.upper_area.2
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 3 2 0 7 4 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,2,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,0,7) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,7,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,7,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (2,4,5,9) [6, 7] true (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,5) [7] true (by decide +kernel),
    quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [15, 65, 43], ⟨56, false, (63/125)⟩⟩, ⟨.polynomial 1, [4, 29, 25], ⟨347, false, (194791/500000)⟩⟩, ⟨.polynomial 2, [70, 58, 66, 64, 18], ⟨37, true, (8699/62500)⟩⟩, ⟨.polynomial 3, [70, 63, 68, 64, 20], ⟨56, true, (75469/500000)⟩⟩, ⟨.polynomial 4, [65, 58, 64, 59, 3], ⟨13, true, (3819/40000)⟩⟩, ⟨.polynomial 5, [73, 51, 72, 56, 21], ⟨235, true, (150417/1000000)⟩⟩, ⟨.polynomial 6, [39, 28, 38, 30, 7], ⟨347, true, (22731/200000)⟩⟩, ⟨.polynomial 7, [68, 31, 65, 35, 10], ⟨57, true, (22731/200000)⟩⟩]
def state0 : List Endpoint := [⟨57, true, (22731/200000)⟩, ⟨347, true, (22731/200000)⟩, ⟨235, true, (150417/1000000)⟩, ⟨13, true, (3819/40000)⟩, ⟨56, true, (75469/500000)⟩, ⟨37, true, (8699/62500)⟩, ⟨347, false, (194791/500000)⟩, ⟨56, false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [2, 31, 50, 41, 16], ⟨359, true, (66543/500000)⟩⟩, ⟨.polynomial 9, [38, 33, 37, 34, 12], ⟨157, true, (22731/200000)⟩⟩, ⟨.polynomial 10, [54, 70, 51, 71, 53, 5, 27], ⟨156, true, (6857/40000)⟩⟩, ⟨.polynomial 11, [31, 79, 50, 72, 53, 6, 16], ⟨39, true, (109677/1000000)⟩⟩, ⟨.polynomial 12, [55, 0, 48, 73, 54, 72, 29], ⟨569, true, (174473/1000000)⟩⟩, ⟨.polynomial 13, [51, 1, 48, 73, 49, 10, 30], ⟨679, true, (28317/250000)⟩⟩, ⟨.polynomial 14, [51, 2, 48, 74, 50, 73, 31], ⟨689, true, (103357/1000000)⟩⟩, ⟨.polynomial 15, [48, 56, 40, 64, 47, 58, 17], ⟨246, true, (104239/1000000)⟩⟩]
def state1 : List Endpoint := [⟨246, true, (104239/1000000)⟩, ⟨689, true, (103357/1000000)⟩, ⟨679, true, (28317/250000)⟩, ⟨569, true, (174473/1000000)⟩, ⟨39, true, (109677/1000000)⟩, ⟨156, true, (6857/40000)⟩, ⟨157, true, (22731/200000)⟩, ⟨359, true, (66543/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [48, 51, 38, 63, 9, 55, 22], ⟨137, true, (4419/25000)⟩⟩, ⟨.polynomial 17, [45, 38, 36, 49, 8, 39, 18], ⟨379, true, (21021/200000)⟩⟩, ⟨.polynomial 18, [67, 71, 78, 58, 83, 1, 35], ⟨167, true, (14719/125000)⟩⟩, ⟨.polynomial 19, [52, 37, 44, 46, 51, 6, 21], ⟨469, true, (14369/100000)⟩⟩, ⟨.polynomial 20, [85, 16, 63], ⟨25, true, (168469/500000)⟩⟩, ⟨.polynomial 21, [77, 13, 45], ⟨45, true, (59931/200000)⟩⟩, ⟨.polynomial 22, [6, 58, 2], ⟨249, true, (340929/1000000)⟩⟩, ⟨.polynomial 23, [66, 64, 12], ⟨125, true, (14297/40000)⟩⟩]
def state2 : List Endpoint := [⟨125, true, (14297/40000)⟩, ⟨249, true, (340929/1000000)⟩, ⟨45, true, (59931/200000)⟩, ⟨25, true, (168469/500000)⟩, ⟨469, true, (14369/100000)⟩, ⟨167, true, (14719/125000)⟩, ⟨379, true, (21021/200000)⟩, ⟨137, true, (4419/25000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [67, 60, 11], ⟨259, true, (360473/1000000)⟩⟩, ⟨.polynomial 25, [66, 63, 6], ⟨127, true, (37969/125000)⟩⟩, ⟨.polynomial 26, [64, 62, 12], ⟨279, true, (74817/250000)⟩⟩, ⟨.polynomial 27, [64, 63, 12], ⟨289, true, (289357/1000000)⟩⟩, ⟨.polynomial 28, [21, 56, 52], ⟨345, true, (59931/200000)⟩⟩, ⟨.polynomial 29, [53, 51, 19], ⟨145, true, (59931/200000)⟩⟩, ⟨.polynomial 30, [77, 47], ⟨39, true, (80399/500000)⟩⟩, ⟨.polynomial 31, [6, 46], ⟨59, true, (58669/500000)⟩⟩]
def state3 : List Endpoint := [⟨59, true, (58669/500000)⟩, ⟨39, true, (80399/500000)⟩, ⟨145, true, (59931/200000)⟩, ⟨345, true, (59931/200000)⟩, ⟨289, true, (289357/1000000)⟩, ⟨279, true, (74817/250000)⟩, ⟨127, true, (37969/125000)⟩, ⟨259, true, (360473/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨59, true, (58669/500000)⟩, ⟨39, true, (80399/500000)⟩, ⟨145, true, (59931/200000)⟩, ⟨345, true, (59931/200000)⟩, ⟨289, true, (289357/1000000)⟩, ⟨279, true, (74817/250000)⟩, ⟨127, true, (37969/125000)⟩, ⟨259, true, (360473/1000000)⟩, ⟨125, true, (14297/40000)⟩, ⟨249, true, (340929/1000000)⟩, ⟨45, true, (59931/200000)⟩, ⟨25, true, (168469/500000)⟩, ⟨379, true, (21021/200000)⟩, ⟨137, true, (4419/25000)⟩, ⟨246, true, (104239/1000000)⟩, ⟨57, true, (22731/200000)⟩, ⟨347, true, (22731/200000)⟩, ⟨13, true, (3819/40000)⟩, ⟨347, false, (194791/500000)⟩, ⟨56, false, (63/125)⟩, ⟨459, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨28, false, (31657/55000)⟩, ⟨27, false, (514555822101/759275000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 24, 25, 27, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 52, 54, 55, 56, 58, 60, 61, 62, 63, 64, 68, 69, 71, 73, 75, 77, 79, 80, 81, 82, 84, 85, 87, 88, 89, 92, 93, 94, 95, 97, 98, 100] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [5, 33], ⟨79, true, (20203/200000)⟩⟩, ⟨.polynomial 33, [5, 33], ⟨89, true, (15819/125000)⟩⟩, ⟨.polynomial 34, [12, 22], ⟨49, true, (77859/500000)⟩⟩, ⟨.polynomial 35, [71], ⟨234, true, (279/1000)⟩⟩, ⟨.polynomial 36, [6], ⟨134, false, (140069/200000)⟩⟩, ⟨.polynomial 37, [8], ⟨135, false, (140069/200000)⟩⟩, ⟨.polynomial 38, [], ⟨458, false, (249/1000)⟩⟩, ⟨.polynomial 39, [], ⟨459, false, (249/1000)⟩⟩]
def state4 : List Endpoint := [⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨135, false, (140069/200000)⟩, ⟨134, false, (140069/200000)⟩, ⟨234, true, (279/1000)⟩, ⟨49, true, (77859/500000)⟩, ⟨89, true, (15819/125000)⟩, ⟨79, true, (20203/200000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [44, 63, 70, 74, 19, 71], ⟨56, true, (163371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,9, false⟩, [45, 64, 71, 75, 10, 62], ⟨369, true, (94371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [46, 65, 72, 76, 71, 62, 56], ⟨146, true, (23523/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [47, 66, 73, 77, 8, 20, 55], ⟨469, true, (199139/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [48, 67, 74, 78, 71, 20, 55], ⟨156, true, (44171/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [49, 68, 75, 79, 71, 19, 26], ⟨167, true, (39049/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [50, 69, 76, 80, 13, 19, 26], ⟨679, true, (144433/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [51, 70, 77, 81, 13, 19, 56], ⟨689, true, (142333/1000000)⟩⟩]
def state5 : List Endpoint := [⟨689, true, (142333/1000000)⟩, ⟨679, true, (144433/1000000)⟩, ⟨167, true, (39049/250000)⟩, ⟨156, true, (44171/200000)⟩, ⟨469, true, (199139/1000000)⟩, ⟨146, true, (23523/100000)⟩, ⟨369, true, (94371/1000000)⟩, ⟨56, true, (163371/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 0,2, true⟩, [47, 56, 31, 76, 51, 50], ⟨27, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [45, 7, 64, 72, 84, 34, 74], ⟨16, true, (18661/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [42, 5, 68, 69, 14, 21, 64], ⟨346, true, (297401/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [41, 59, 61, 35, 82, 29], ⟨57, true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [42, 60, 62, 36, 37, 81, 79], ⟨17, true, (93399/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [43, 61, 63, 37, 76, 35, 72], ⟨267, true, (18963/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [44, 62, 64, 38, 65, 24], ⟨157, true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [44, 0, 61, 63, 87, 86, 40], ⟨37, true, (4507/25000)⟩⟩]
def state6 : List Endpoint := [⟨37, true, (4507/25000)⟩, ⟨157, true, (1828/15625)⟩, ⟨267, true, (18963/200000)⟩, ⟨17, true, (93399/1000000)⟩, ⟨57, true, (1828/15625)⟩, ⟨346, true, (297401/1000000)⟩, ⟨16, true, (18661/200000)⟩, ⟨27, false, (597/1000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [45, 1, 62, 64, 27, 70], ⟨347, true, (1828/15625)⟩⟩, ⟨.polynomial 40, [21, 43], ⟨237, true, (110117/500000)⟩⟩, ⟨.polynomial 0, [92, 17, 77], ⟨25, true, (349371/1000000)⟩⟩, ⟨.polynomial 41, [87, 7, 67], ⟨45, true, (18937/62500)⟩⟩, ⟨.polynomial 42, [42, 78, 17], ⟨124, true, (432469/1000000)⟩⟩, ⟨.polynomial 43, [43, 76, 17], ⟨249, true, (198189/500000)⟩⟩, ⟨.polynomial 44, [81, 80, 17], ⟨125, true, (81371/200000)⟩⟩, ⟨.polynomial 45, [81, 9, 17], ⟨127, true, (344011/1000000)⟩⟩]
def state7 : List Endpoint := [⟨127, true, (344011/1000000)⟩, ⟨125, true, (81371/200000)⟩, ⟨249, true, (198189/500000)⟩, ⟨124, true, (432469/1000000)⟩, ⟨45, true, (18937/62500)⟩, ⟨25, true, (349371/1000000)⟩, ⟨237, true, (110117/500000)⟩, ⟨347, true, (1828/15625)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨127, true, (344011/1000000)⟩, ⟨125, true, (81371/200000)⟩, ⟨249, true, (198189/500000)⟩, ⟨124, true, (432469/1000000)⟩, ⟨45, true, (18937/62500)⟩, ⟨25, true, (349371/1000000)⟩, ⟨237, true, (110117/500000)⟩, ⟨347, true, (1828/15625)⟩, ⟨37, true, (4507/25000)⟩, ⟨157, true, (1828/15625)⟩, ⟨267, true, (18963/200000)⟩, ⟨17, true, (93399/1000000)⟩, ⟨346, true, (297401/1000000)⟩, ⟨16, true, (18661/200000)⟩, ⟨27, false, (597/1000)⟩, ⟨689, true, (142333/1000000)⟩, ⟨679, true, (144433/1000000)⟩, ⟨146, true, (23523/100000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨135, false, (140069/200000)⟩, ⟨134, false, (140069/200000)⟩, ⟨234, true, (279/1000)⟩, ⟨59, true, (58669/500000)⟩, ⟨39, true, (80399/500000)⟩, ⟨259, true, (360473/1000000)⟩, ⟨56, false, (63/125)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 21, 24, 25, 26, 27, 28, 32, 33, 39, 51, 53, 54, 55, 56, 57, 58, 59, 61, 62, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 86, 87, 88, 89, 91, 92, 94, 95, 97, 98, 99, 100] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 46, [10, 49, 16], ⟨279, true, (41531/125000)⟩⟩, ⟨.polynomial 47, [51, 50, 16], ⟨289, true, (328333/1000000)⟩⟩, ⟨.polynomial 1, [9, 47, 45], ⟨345, true, (18937/62500)⟩⟩, ⟨.polynomial 48, [46, 44, 12], ⟨145, true, (18937/62500)⟩⟩, ⟨.polynomial 3, [9, 64, 67, 65, 43], ⟨56, true, (166039/1000000)⟩⟩, ⟨.polynomial 4, [66, 18, 65, 63, 31], ⟨13, true, (23933/250000)⟩⟩, ⟨.polynomial 49, [28, 52, 62, 3, 27], ⟨235, true, (144891/500000)⟩⟩, ⟨.polynomial 6, [4, 48, 55, 50, 34], ⟨347, true, (117531/1000000)⟩⟩]
def state8 : List Endpoint := [⟨347, true, (117531/1000000)⟩, ⟨235, true, (144891/500000)⟩, ⟨13, true, (23933/250000)⟩, ⟨56, true, (166039/1000000)⟩, ⟨145, true, (18937/62500)⟩, ⟨345, true, (18937/62500)⟩, ⟨289, true, (328333/1000000)⟩, ⟨279, true, (41531/125000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 7, [69, 51, 12, 53, 36], ⟨57, true, (117531/1000000)⟩⟩, ⟨.polynomial 8, [2, 51, 34, 6, 42], ⟨359, true, (49337/250000)⟩⟩, ⟨.polynomial 9, [56, 53, 55, 6, 38], ⟨157, true, (117531/1000000)⟩⟩, ⟨.polynomial 50, [5, 7, 69, 59, 31], ⟨14, true, (3911/40000)⟩⟩, ⟨.polynomial 12, [65, 36, 61, 73, 37, 72, 51], ⟨569, true, (8117/40000)⟩⟩, ⟨.polynomial 13, [23, 37, 12, 73, 62, 21, 52], ⟨679, true, (29031/200000)⟩⟩, ⟨.polynomial 51, [11, 71, 10, 38, 62, 37, 34], ⟨49, true, (180909/1000000)⟩⟩, ⟨.polynomial 15, [12, 67, 11, 70, 63, 68, 35], ⟨246, true, (34207/250000)⟩⟩]
def state9 : List Endpoint := [⟨246, true, (34207/250000)⟩, ⟨49, true, (180909/1000000)⟩, ⟨679, true, (29031/200000)⟩, ⟨569, true, (8117/40000)⟩, ⟨14, true, (3911/40000)⟩, ⟨157, true, (117531/1000000)⟩, ⟨359, true, (49337/250000)⟩, ⟨57, true, (117531/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [19, 76, 4, 71, 80, 28, 54], ⟨136, true, (1743/15625)⟩⟩, ⟨.polynomial 53, [19, 77, 2, 72, 79, 29, 55], ⟨369, true, (29473/250000)⟩⟩, ⟨.polynomial 54, [60, 24, 43, 10, 20, 63, 51], ⟨379, true, (144509/1000000)⟩⟩, ⟨.polynomial 55, [12, 60, 20, 11, 75, 62, 39], ⟨247, true, (143807/1000000)⟩⟩, ⟨.polynomial 56, [42, 9, 23, 65, 76, 63, 41], ⟨257, true, (70649/500000)⟩⟩, ⟨.polynomial 57, [43, 10, 18, 21, 14, 62, 54], ⟨137, true, (118821/500000)⟩⟩, ⟨.polynomial 20, [85, 17, 75], ⟨25, true, (352039/1000000)⟩⟩, ⟨.polynomial 21, [82, 14, 66], ⟨45, true, (303531/1000000)⟩⟩]
def state10 : List Endpoint := [⟨45, true, (303531/1000000)⟩, ⟨25, true, (352039/1000000)⟩, ⟨137, true, (118821/500000)⟩, ⟨257, true, (70649/500000)⟩, ⟨247, true, (143807/1000000)⟩, ⟨379, true, (144509/1000000)⟩, ⟨369, true, (29473/250000)⟩, ⟨136, true, (1743/15625)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 58, [79, 76, 7], ⟨123, true, (18597/62500)⟩⟩, ⟨.polynomial 59, [80, 74, 7], ⟨239, true, (75973/250000)⟩⟩, ⟨.polynomial 60, [6, 5, 69], ⟨245, true, (75621/200000)⟩⟩, ⟨.polynomial 61, [0, 58, 45], ⟨259, false, (74739/100000)⟩⟩, ⟨.polynomial 62, [12, 80, 45], ⟨124, true, (232529/500000)⟩⟩, ⟨.polynomial 24, [82, 78, 16], ⟨259, true, (15557/40000)⟩⟩, ⟨.polynomial 26, [40, 79, 16], ⟨279, true, (33297/100000)⟩⟩, ⟨.polynomial 28, [23, 76, 74], ⟨345, true, (303531/1000000)⟩⟩]
def state11 : List Endpoint := [⟨345, true, (303531/1000000)⟩, ⟨279, true, (33297/100000)⟩, ⟨259, true, (15557/40000)⟩, ⟨124, true, (232529/500000)⟩, ⟨259, false, (74739/100000)⟩, ⟨245, true, (75621/200000)⟩, ⟨239, true, (75973/250000)⟩, ⟨123, true, (18597/62500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨345, true, (303531/1000000)⟩, ⟨279, true, (33297/100000)⟩, ⟨259, true, (15557/40000)⟩, ⟨124, true, (232529/500000)⟩, ⟨259, false, (74739/100000)⟩, ⟨239, true, (75973/250000)⟩, ⟨123, true, (18597/62500)⟩, ⟨45, true, (303531/1000000)⟩, ⟨25, true, (352039/1000000)⟩, ⟨137, true, (118821/500000)⟩, ⟨257, true, (70649/500000)⟩, ⟨379, true, (144509/1000000)⟩, ⟨246, true, (34207/250000)⟩, ⟨569, true, (8117/40000)⟩, ⟨14, true, (3911/40000)⟩, ⟨157, true, (117531/1000000)⟩, ⟨359, true, (49337/250000)⟩, ⟨347, true, (117531/1000000)⟩, ⟨235, true, (144891/500000)⟩, ⟨13, true, (23933/250000)⟩, ⟨289, true, (328333/1000000)⟩, ⟨127, true, (344011/1000000)⟩, ⟨125, true, (81371/200000)⟩, ⟨17, true, (93399/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 16, 19, 20, 21, 22, 24, 25, 26, 30, 32, 33, 43, 46, 50, 51, 54, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 95, 96, 97] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [0, 16, 25], ⟨349, true, (251879/1000000)⟩⟩, ⟨.polynomial 29, [45, 43, 16], ⟨145, true, (303531/1000000)⟩⟩, ⟨.polynomial 64, [27], ⟨249, true, (99/200)⟩⟩, ⟨.polynomial 65, [29], ⟨358, true, (1/5)⟩⟩, ⟨.polynomial 66, [29], ⟨149, true, (1/5)⟩⟩, ⟨.polynomial 30, [10, 45], ⟨39, true, (21893/125000)⟩⟩, ⟨.polynomial 31, [8, 44], ⟨59, true, (633/5000)⟩⟩, ⟨.polynomial 32, [8, 31], ⟨79, true, (4333/31250)⟩⟩]
def state12 : List Endpoint := [⟨79, true, (4333/31250)⟩, ⟨59, true, (633/5000)⟩, ⟨39, true, (21893/125000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨249, true, (99/200)⟩, ⟨145, true, (303531/1000000)⟩, ⟨349, true, (251879/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 33, [28, 45], ⟨89, true, (143599/1000000)⟩⟩, ⟨.polynomial 34, [16, 34], ⟨49, true, (229651/1000000)⟩⟩, ⟨.polynomial 36, [8], ⟨134, false, (696469/1000000)⟩⟩, ⟨.polynomial 37, [11], ⟨135, false, (696469/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [52, 68, 72, 74, 20, 73], ⟨56, true, (166611/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [53, 69, 73, 75, 27, 16, 62], ⟨146, true, (246677/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [54, 70, 74, 76, 4, 11, 13], ⟨469, true, (291359/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [55, 71, 75, 77, 73, 37, 62], ⟨156, true, (115731/500000)⟩⟩]
def state13 : List Endpoint := [⟨156, true, (115731/500000)⟩, ⟨469, true, (291359/1000000)⟩, ⟨146, true, (246677/1000000)⟩, ⟨56, true, (166611/1000000)⟩, ⟨135, false, (696469/1000000)⟩, ⟨134, false, (696469/1000000)⟩, ⟨49, true, (229651/1000000)⟩, ⟨89, true, (143599/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [56, 72, 76, 78, 39, 37, 25], ⟨167, true, (89063/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [57, 73, 77, 79, 9, 18, 28], ⟨679, true, (181607/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [58, 74, 78, 80, 9, 38, 63], ⟨689, true, (30871/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [51, 4, 69, 31, 82, 33, 76], ⟨16, true, (46753/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [24, 33, 70, 74, 58, 13], ⟨56, false, (50253/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [50, 65, 67, 38, 82, 28], ⟨57, true, (58809/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [51, 66, 68, 39, 41, 36, 80], ⟨17, true, (23553/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [52, 67, 69, 40, 79, 35, 77], ⟨267, true, (100081/1000000)⟩⟩]
def state14 : List Endpoint := [⟨267, true, (100081/1000000)⟩, ⟨17, true, (23553/250000)⟩, ⟨57, true, (58809/500000)⟩, ⟨56, false, (50253/100000)⟩, ⟨16, true, (46753/500000)⟩, ⟨689, true, (30871/200000)⟩, ⟨679, true, (181607/1000000)⟩, ⟨167, true, (89063/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [53, 68, 70, 41, 71, 22], ⟨157, true, (58809/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [53, 0, 67, 69, 52, 43, 31], ⟨237, true, (283739/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [54, 1, 68, 70, 26, 75], ⟨347, true, (58809/500000)⟩⟩, ⟨.polynomial 0, [89, 14, 81], ⟨25, true, (352611/1000000)⟩⟩, ⟨.polynomial 41, [87, 6, 72], ⟨45, true, (151809/500000)⟩⟩, ⟨.polynomial 42, [41, 82, 15], ⟨124, true, (95301/200000)⟩⟩, ⟨.polynomial 43, [42, 80, 15], ⟨249, true, (521187/1000000)⟩⟩, ⟨.polynomial 44, [85, 84, 15], ⟨125, true, (208731/500000)⟩⟩]
def state15 : List Endpoint := [⟨125, true, (208731/500000)⟩, ⟨249, true, (521187/1000000)⟩, ⟨124, true, (95301/200000)⟩, ⟨45, true, (151809/500000)⟩, ⟨25, true, (352611/1000000)⟩, ⟨347, true, (58809/500000)⟩, ⟨237, true, (283739/1000000)⟩, ⟨157, true, (58809/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 45, [85, 8, 15], ⟨127, true, (371207/1000000)⟩⟩, ⟨.polynomial 46, [9, 83, 15], ⟨279, true, (11709/31250)⟩⟩, ⟨.polynomial 47, [85, 84, 15], ⟨289, true, (68071/200000)⟩⟩, ⟨.polynomial 1, [8, 81, 79], ⟨345, true, (151809/500000)⟩⟩, ⟨.polynomial 48, [80, 78, 11], ⟨145, true, (151809/500000)⟩⟩, ⟨.polynomial 3, [9, 97, 99, 98, 77], ⟨56, true, (83367/500000)⟩⟩, ⟨.polynomial 4, [99, 18, 98, 96, 17], ⟨13, true, (48091/500000)⟩⟩, ⟨.polynomial 49, [66, 86, 45, 3, 28], ⟨235, true, (299733/1000000)⟩⟩]
def state16 : List Endpoint := [⟨235, true, (299733/1000000)⟩, ⟨13, true, (48091/500000)⟩, ⟨56, true, (83367/500000)⟩, ⟨145, true, (151809/500000)⟩, ⟨345, true, (151809/500000)⟩, ⟨289, true, (68071/200000)⟩, ⟨279, true, (11709/31250)⟩, ⟨127, true, (371207/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨235, true, (299733/1000000)⟩, ⟨13, true, (48091/500000)⟩, ⟨56, true, (83367/500000)⟩, ⟨145, true, (151809/500000)⟩, ⟨345, true, (151809/500000)⟩, ⟨289, true, (68071/200000)⟩, ⟨279, true, (11709/31250)⟩, ⟨127, true, (371207/1000000)⟩, ⟨125, true, (208731/500000)⟩, ⟨249, true, (521187/1000000)⟩, ⟨124, true, (95301/200000)⟩, ⟨45, true, (151809/500000)⟩, ⟨237, true, (283739/1000000)⟩, ⟨17, true, (23553/250000)⟩, ⟨16, true, (46753/500000)⟩, ⟨146, true, (246677/1000000)⟩, ⟨135, false, (696469/1000000)⟩, ⟨134, false, (696469/1000000)⟩, ⟨39, true, (21893/125000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨259, true, (15557/40000)⟩, ⟨239, true, (75973/250000)⟩, ⟨123, true, (18597/62500)⟩, ⟨257, true, (70649/500000)⟩, ⟨246, true, (34207/250000)⟩, ⟨359, true, (49337/250000)⟩, ⟨27, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 17, 20, 26, 28, 29, 34, 35, 36, 42, 45, 46, 50, 52, 56, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 67, [56, 26, 22, 20, 38], ⟨389, true, (10509/100000)⟩⟩, ⟨.polynomial 68, [30, 46, 10, 5, 37], ⟨349, true, (13347/50000)⟩⟩, ⟨.polynomial 6, [6, 46, 52, 48, 32], ⟨347, true, (1838/15625)⟩⟩, ⟨.polynomial 7, [65, 49, 14, 50, 34], ⟨57, true, (1838/15625)⟩⟩, ⟨.polynomial 8, [4, 49, 25, 8, 40], ⟨359, true, (42307/200000)⟩⟩, ⟨.polynomial 69, [13, 51, 29, 8, 41], ⟨157, true, (118441/1000000)⟩⟩, ⟨.polynomial 70, [70, 25, 64, 16, 38], ⟨14, true, (54653/500000)⟩⟩, ⟨.polynomial 12, [62, 25, 58, 69, 28, 68, 49], ⟨569, true, (53027/250000)⟩⟩]
def state17 : List Endpoint := [⟨569, true, (53027/250000)⟩, ⟨14, true, (54653/500000)⟩, ⟨157, true, (118441/1000000)⟩, ⟨359, true, (42307/200000)⟩, ⟨57, true, (1838/15625)⟩, ⟨347, true, (1838/15625)⟩, ⟨349, true, (13347/50000)⟩, ⟨389, true, (10509/100000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 71, [37, 22, 58, 71, 18, 69, 45], ⟨46, true, (83239/500000)⟩⟩, ⟨.polynomial 72, [28, 72, 62, 0, 18, 23, 44], ⟨69, true, (47243/500000)⟩⟩, ⟨.polynomial 73, [11, 35, 24, 39, 71, 20, 51], ⟨136, true, (60553/500000)⟩⟩, ⟨.polynomial 74, [72, 20, 1, 40, 29, 36, 52], ⟨369, true, (143183/1000000)⟩⟩, ⟨.polynomial 15, [16, 66, 15, 69, 62, 67, 28], ⟨246, true, (137757/1000000)⟩⟩, ⟨.polynomial 75, [16, 25, 21, 10, 23, 60, 49], ⟨137, true, (130123/500000)⟩⟩, ⟨.polynomial 54, [59, 26, 35, 11, 23, 61, 50], ⟨379, true, (87397/500000)⟩⟩, ⟨.polynomial 55, [15, 59, 23, 12, 38, 61, 31], ⟨247, true, (18783/125000)⟩⟩]
def state18 : List Endpoint := [⟨247, true, (18783/125000)⟩, ⟨379, true, (87397/500000)⟩, ⟨137, true, (130123/500000)⟩, ⟨246, true, (137757/1000000)⟩, ⟨369, true, (143183/1000000)⟩, ⟨136, true, (60553/500000)⟩, ⟨69, true, (47243/500000)⟩, ⟨46, true, (83239/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 56, [45, 10, 26, 63, 39, 62, 33], ⟨257, true, (75403/500000)⟩⟩, ⟨.polynomial 20, [80, 19, 72], ⟨25, true, (176367/500000)⟩⟩, ⟨.polynomial 21, [78, 14, 64], ⟨45, true, (18977/62500)⟩⟩, ⟨.polynomial 58, [76, 73, 8], ⟨123, true, (153553/500000)⟩⟩, ⟨.polynomial 59, [77, 71, 8], ⟨239, true, (329183/1000000)⟩⟩, ⟨.polynomial 60, [5, 4, 67], ⟨245, true, (39407/100000)⟩⟩, ⟨.polynomial 61, [0, 56, 50], ⟨259, false, (29257/40000)⟩⟩, ⟨.polynomial 61, [1, 44, 51], ⟨249, true, (106799/200000)⟩⟩]
def state19 : List Endpoint := [⟨249, true, (106799/200000)⟩, ⟨259, false, (29257/40000)⟩, ⟨245, true, (39407/100000)⟩, ⟨239, true, (329183/1000000)⟩, ⟨123, true, (153553/500000)⟩, ⟨45, true, (18977/62500)⟩, ⟨25, true, (176367/500000)⟩, ⟨257, true, (75403/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 62, [11, 78, 39], ⟨124, true, (238717/500000)⟩⟩, ⟨.polynomial 24, [80, 76, 17], ⟨259, true, (99527/250000)⟩⟩, ⟨.polynomial 28, [23, 73, 72], ⟨345, true, (18977/62500)⟩⟩, ⟨.polynomial 29, [73, 71, 21], ⟨145, true, (304441/1000000)⟩⟩, ⟨.polynomial 30, [7, 70], ⟨39, true, (4743/25000)⟩⟩, ⟨.polynomial 31, [3, 69], ⟨59, true, (129589/1000000)⟩⟩, ⟨.polynomial 32, [36, 57], ⟨79, true, (39007/250000)⟩⟩, ⟨.polynomial 33, [36, 70], ⟨89, true, (148857/1000000)⟩⟩]
def state20 : List Endpoint := [⟨89, true, (148857/1000000)⟩, ⟨79, true, (39007/250000)⟩, ⟨59, true, (129589/1000000)⟩, ⟨39, true, (4743/25000)⟩, ⟨145, true, (304441/1000000)⟩, ⟨345, true, (18977/62500)⟩, ⟨259, true, (99527/250000)⟩, ⟨124, true, (238717/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 34, [13, 60], ⟨49, true, (229727/1000000)⟩⟩, ⟨.polynomial 36, [5], ⟨134, false, (695559/1000000)⟩⟩, ⟨.polynomial 37, [7], ⟨135, false, (43523/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [77, 92, 96, 98, 17, 97], ⟨56, true, (4169/25000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [78, 93, 97, 99, 29, 11, 86], ⟨146, true, (51183/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [79, 94, 98, 100, 97, 21, 34], ⟨467, true, (110573/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [80, 95, 99, 101, 5, 14, 36], ⟨469, true, (303001/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [81, 96, 100, 102, 98, 47, 87], ⟨156, true, (116869/500000)⟩⟩]
def state21 : List Endpoint := [⟨156, true, (116869/500000)⟩, ⟨469, true, (303001/1000000)⟩, ⟨467, true, (110573/1000000)⟩, ⟨146, true, (51183/200000)⟩, ⟨56, true, (4169/25000)⟩, ⟨135, false, (43523/62500)⟩, ⟨134, false, (695559/1000000)⟩, ⟨49, true, (229727/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 5,7, true⟩, [82, 97, 101, 103, 36, 23, 87], ⟨567, true, (110689/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [83, 98, 102, 104, 54, 48, 27], ⟨167, true, (47319/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [84, 99, 103, 105, 11, 48, 27], ⟨679, true, (103487/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [85, 100, 104, 106, 11, 48, 42], ⟨689, true, (41241/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [85, 31, 35, 107, 109, 73], ⟨236, true, (46653/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [81, 91, 28, 29, 53, 17], ⟨157, true, (24561/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [80, 7, 97, 33, 110, 39, 104], ⟨16, true, (9473/100000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [24, 39, 98, 102, 87, 17], ⟨56, false, (249029/500000)⟩⟩]
def state22 : List Endpoint := [⟨56, false, (249029/500000)⟩, ⟨16, true, (9473/100000)⟩, ⟨157, true, (24561/200000)⟩, ⟨236, true, (46653/500000)⟩, ⟨689, true, (41241/250000)⟩, ⟨679, true, (103487/500000)⟩, ⟨167, true, (47319/250000)⟩, ⟨567, true, (110689/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨56, false, (249029/500000)⟩, ⟨16, true, (9473/100000)⟩, ⟨157, true, (24561/200000)⟩, ⟨236, true, (46653/500000)⟩, ⟨689, true, (41241/250000)⟩, ⟨679, true, (103487/500000)⟩, ⟨167, true, (47319/250000)⟩, ⟨567, true, (110689/1000000)⟩, ⟨156, true, (116869/500000)⟩, ⟨467, true, (110573/1000000)⟩, ⟨146, true, (51183/200000)⟩, ⟨56, true, (4169/25000)⟩, ⟨135, false, (43523/62500)⟩, ⟨134, false, (695559/1000000)⟩, ⟨39, true, (4743/25000)⟩, ⟨345, true, (18977/62500)⟩, ⟨259, true, (99527/250000)⟩, ⟨249, true, (106799/200000)⟩, ⟨259, false, (29257/40000)⟩, ⟨123, true, (153553/500000)⟩, ⟨45, true, (18977/62500)⟩, ⟨257, true, (75403/500000)⟩, ⟨246, true, (137757/1000000)⟩, ⟨369, true, (143183/1000000)⟩, ⟨136, true, (60553/500000)⟩, ⟨569, true, (53027/250000)⟩, ⟨14, true, (54653/500000)⟩, ⟨359, true, (42307/200000)⟩, ⟨347, true, (1838/15625)⟩, ⟨235, true, (299733/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨27, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 19, 21, 22, 24, 25, 28, 29, 31, 35, 36, 37, 40, 41, 43, 45, 48, 67, 68, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 4,5, true⟩, [18, 25, 56, 60, 41, 33], ⟨456, false, (109239/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [37, 52, 53, 29, 67, 21], ⟨57, true, (23527/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [38, 53, 54, 30, 5, 24, 62], ⟨267, true, (100281/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [38, 5, 52, 54, 37, 32, 22], ⟨237, true, (286891/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [39, 6, 53, 55, 19, 59], ⟨347, true, (23527/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [4, 12, 14, 56, 31, 68, 6], ⟨17, true, (96599/1000000)⟩⟩, ⟨.polynomial 76, [73, 71, 9], ⟨23, true, (139653/500000)⟩⟩, ⟨.polynomial 0, [74, 18, 67], ⟨25, true, (8819/25000)⟩⟩]
def state23 : List Endpoint := [⟨25, true, (8819/25000)⟩, ⟨23, true, (139653/500000)⟩, ⟨17, true, (96599/1000000)⟩, ⟨347, true, (23527/200000)⟩, ⟨237, true, (286891/1000000)⟩, ⟨267, true, (100281/1000000)⟩, ⟨57, true, (23527/200000)⟩, ⟨456, false, (109239/200000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 41, [72, 6, 59], ⟨45, true, (60727/200000)⟩⟩, ⟨.polynomial 77, [12, 68, 33], ⟨123, true, (76853/250000)⟩⟩, ⟨.polynomial 78, [13, 66, 33], ⟨239, true, (329489/1000000)⟩⟩, ⟨.polynomial 42, [33, 70, 21], ⟨124, true, (30417/62500)⟩⟩, ⟨.polynomial 44, [72, 71, 20], ⟨125, true, (209869/500000)⟩⟩, ⟨.polynomial 45, [72, 10, 19], ⟨127, true, (382557/1000000)⟩⟩, ⟨.polynomial 46, [11, 70, 19], ⟨279, true, (80051/200000)⟩⟩, ⟨.polynomial 47, [72, 71, 19], ⟨289, true, (87741/250000)⟩⟩]
def state24 : List Endpoint := [⟨289, true, (87741/250000)⟩, ⟨279, true, (80051/200000)⟩, ⟨127, true, (382557/1000000)⟩, ⟨125, true, (209869/500000)⟩, ⟨124, true, (30417/62500)⟩, ⟨239, true, (329489/1000000)⟩, ⟨123, true, (76853/250000)⟩, ⟨45, true, (60727/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 1, [11, 68, 67], ⟨345, true, (60727/200000)⟩⟩, ⟨.polynomial 48, [68, 66, 19], ⟨145, true, (61761/200000)⟩⟩, ⟨.polynomial 3, [10, 83, 85, 84, 65], ⟨56, true, (83383/500000)⟩⟩, ⟨.polynomial 4, [85, 20, 84, 82, 19], ⟨13, true, (98089/1000000)⟩⟩, ⟨.polynomial 79, [13, 42, 87, 54, 66], ⟨236, true, (93367/1000000)⟩⟩, ⟨.polynomial 49, [55, 74, 11, 4, 34], ⟨235, true, (76109/250000)⟩⟩, ⟨.polynomial 67, [83, 49, 11, 53, 65], ⟨389, true, (113641/1000000)⟩⟩, ⟨.polynomial 68, [57, 73, 40, 6, 64], ⟨349, true, (272589/1000000)⟩⟩]
def state25 : List Endpoint := [⟨349, true, (272589/1000000)⟩, ⟨389, true, (113641/1000000)⟩, ⟨235, true, (76109/250000)⟩, ⟨236, true, (93367/1000000)⟩, ⟨13, true, (98089/1000000)⟩, ⟨56, true, (83383/500000)⟩, ⟨145, true, (61761/200000)⟩, ⟨345, true, (60727/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 8, [2, 74, 40, 7, 65], ⟨359, true, (10811/50000)⟩⟩, ⟨.polynomial 69, [12, 76, 46, 7, 66], ⟨157, true, (24813/200000)⟩⟩, ⟨.polynomial 70, [94, 56, 88, 14, 63], ⟨14, true, (110949/1000000)⟩⟩, ⟨.polynomial 12, [87, 41, 83, 93, 43, 92, 74], ⟨569, true, (217207/1000000)⟩⟩, ⟨.polynomial 71, [62, 29, 83, 95, 16, 93, 70], ⟨46, true, (42107/250000)⟩⟩, ⟨.polynomial 72, [59, 96, 87, 0, 46, 30, 69], ⟨69, true, (19361/200000)⟩⟩, ⟨.polynomial 73, [10, 52, 31, 64, 95, 18, 76], ⟨136, true, (61741/500000)⟩⟩, ⟨.polynomial 74, [96, 48, 1, 65, 45, 53, 77], ⟨369, true, (148993/1000000)⟩⟩]
def state26 : List Endpoint := [⟨369, true, (148993/1000000)⟩, ⟨136, true, (61741/500000)⟩, ⟨69, true, (19361/200000)⟩, ⟨46, true, (42107/250000)⟩, ⟨569, true, (217207/1000000)⟩, ⟨14, true, (110949/1000000)⟩, ⟨157, true, (24813/200000)⟩, ⟨359, true, (10811/50000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨369, true, (148993/1000000)⟩, ⟨136, true, (61741/500000)⟩, ⟨46, true, (42107/250000)⟩, ⟨569, true, (217207/1000000)⟩, ⟨14, true, (110949/1000000)⟩, ⟨157, true, (24813/200000)⟩, ⟨359, true, (10811/50000)⟩, ⟨349, true, (272589/1000000)⟩, ⟨389, true, (113641/1000000)⟩, ⟨235, true, (76109/250000)⟩, ⟨236, true, (93367/1000000)⟩, ⟨56, true, (83383/500000)⟩, ⟨145, true, (61761/200000)⟩, ⟨345, true, (60727/200000)⟩, ⟨289, true, (87741/250000)⟩, ⟨279, true, (80051/200000)⟩, ⟨127, true, (382557/1000000)⟩, ⟨125, true, (209869/500000)⟩, ⟨124, true, (30417/62500)⟩, ⟨123, true, (76853/250000)⟩, ⟨45, true, (60727/200000)⟩, ⟨17, true, (96599/1000000)⟩, ⟨347, true, (23527/200000)⟩, ⟨237, true, (286891/1000000)⟩, ⟨146, true, (51183/200000)⟩, ⟨135, false, (43523/62500)⟩, ⟨134, false, (695559/1000000)⟩, ⟨259, true, (99527/250000)⟩, ⟨249, true, (106799/200000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨27, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 26, 27, 28, 42, 44, 45, 48, 49, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 15, [13, 58, 12, 10, 54, 59, 25], ⟨246, true, (27727/200000)⟩⟩, ⟨.polynomial 75, [13, 24, 18, 23, 19, 52, 41], ⟨137, true, (5311/20000)⟩⟩, ⟨.polynomial 54, [51, 25, 29, 24, 30, 53, 42], ⟨379, true, (11157/62500)⟩⟩, ⟨.polynomial 55, [12, 51, 20, 25, 22, 53, 28], ⟨247, true, (152617/1000000)⟩⟩, ⟨.polynomial 56, [37, 9, 22, 55, 23, 54, 30], ⟨257, true, (155937/1000000)⟩⟩, ⟨.polynomial 80, [71, 69, 15], ⟨23, true, (279367/1000000)⟩⟩, ⟨.polynomial 20, [72, 17, 65], ⟨25, true, (176383/500000)⟩⟩, ⟨.polynomial 58, [17, 65, 8], ⟨123, true, (309849/1000000)⟩⟩]
def state27 : List Endpoint := [⟨123, true, (309849/1000000)⟩, ⟨25, true, (176383/500000)⟩, ⟨23, true, (279367/1000000)⟩, ⟨257, true, (155937/1000000)⟩, ⟨247, true, (152617/1000000)⟩, ⟨379, true, (11157/62500)⟩, ⟨137, true, (5311/20000)⟩, ⟨246, true, (27727/200000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 59, [18, 63, 8], ⟨239, true, (1048/3125)⟩⟩, ⟨.polynomial 60, [5, 4, 59], ⟨245, true, (200777/500000)⟩⟩, ⟨.polynomial 61, [0, 48, 42], ⟨259, false, (723941/1000000)⟩⟩, ⟨.polynomial 61, [1, 38, 43], ⟨249, true, (275331/500000)⟩⟩, ⟨.polynomial 62, [11, 70, 36], ⟨124, true, (9751/20000)⟩⟩, ⟨.polynomial 24, [72, 68, 16], ⟨259, true, (403207/1000000)⟩⟩, ⟨.polynomial 29, [64, 62, 19], ⟨145, true, (62013/200000)⟩⟩, ⟨.polynomial 30, [6, 61], ⟨39, true, (604/3125)⟩⟩]
def state28 : List Endpoint := [⟨39, true, (604/3125)⟩, ⟨145, true, (62013/200000)⟩, ⟨259, true, (403207/1000000)⟩, ⟨124, true, (9751/20000)⟩, ⟨249, true, (275331/500000)⟩, ⟨259, false, (723941/1000000)⟩, ⟨245, true, (200777/500000)⟩, ⟨239, true, (1048/3125)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 31, [2, 60], ⟨59, true, (131249/1000000)⟩⟩, ⟨.polynomial 32, [32, 48], ⟨79, true, (6667/40000)⟩⟩, ⟨.polynomial 33, [32, 61], ⟨89, true, (153497/1000000)⟩⟩, ⟨.polynomial 34, [39, 51], ⟨49, true, (229729/1000000)⟩⟩, ⟨.polynomial 35, [14], ⟨234, true, (279367/1000000)⟩⟩, ⟨.polynomial 36, [6], ⟨134, false, (137987/200000)⟩⟩, ⟨.polynomial 37, [35], ⟨135, false, (139273/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [69, 33, 87, 89, 16, 88], ⟨56, true, (166767/1000000)⟩⟩]
def state29 : List Endpoint := [⟨56, true, (166767/1000000)⟩, ⟨135, false, (139273/200000)⟩, ⟨134, false, (137987/200000)⟩, ⟨234, true, (279367/1000000)⟩, ⟨49, true, (229729/1000000)⟩, ⟨89, true, (153497/1000000)⟩, ⟨79, true, (6667/40000)⟩, ⟨59, true, (131249/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [70, 34, 88, 90, 28, 11, 78], ⟨146, true, (259023/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [71, 35, 89, 91, 5, 13, 32], ⟨469, true, (307791/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [72, 36, 90, 92, 88, 43, 78], ⟨156, true, (117113/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [73, 37, 91, 93, 48, 43, 25], ⟨167, true, (194213/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [74, 38, 92, 94, 10, 43, 25], ⟨679, true, (27417/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [75, 39, 93, 95, 10, 43, 37], ⟨689, true, (173151/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [75, 29, 32, 96, 24, 9], ⟨236, true, (11723/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [71, 81, 26, 27, 98, 35, 93], ⟨17, true, (3033/31250)⟩⟩]
def state30 : List Endpoint := [⟨17, true, (3033/31250)⟩, ⟨236, true, (11723/125000)⟩, ⟨689, true, (173151/1000000)⟩, ⟨679, true, (27417/125000)⟩, ⟨167, true, (194213/1000000)⟩, ⟨156, true, (117113/500000)⟩, ⟨469, true, (307791/1000000)⟩, ⟨146, true, (259023/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [72, 82, 27, 28, 49, 17], ⟨157, true, (63323/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [71, 7, 88, 32, 100, 37, 94], ⟨16, true, (11863/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [23, 37, 89, 93, 78, 17], ⟨56, false, (24793/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [70, 85, 86, 57, 4, 34, 94], ⟨267, true, (201/2000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [70, 3, 84, 86, 15, 45, 28], ⟨237, true, (144171/500000)⟩⟩, ⟨.polynomial 76, [103, 101, 6], ⟨23, true, (34973/125000)⟩⟩, ⟨.polynomial 0, [104, 14, 97], ⟨25, true, (352767/1000000)⟩⟩, ⟨.polynomial 77, [8, 97, 40], ⟨123, true, (155133/500000)⟩⟩]
def state31 : List Endpoint := [⟨123, true, (155133/500000)⟩, ⟨25, true, (352767/1000000)⟩, ⟨23, true, (34973/125000)⟩, ⟨237, true, (144171/500000)⟩, ⟨267, true, (201/2000)⟩, ⟨56, false, (24793/50000)⟩, ⟨16, true, (11863/125000)⟩, ⟨157, true, (63323/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨123, true, (155133/500000)⟩, ⟨25, true, (352767/1000000)⟩, ⟨23, true, (34973/125000)⟩, ⟨237, true, (144171/500000)⟩, ⟨267, true, (201/2000)⟩, ⟨56, false, (24793/50000)⟩, ⟨16, true, (11863/125000)⟩, ⟨157, true, (63323/500000)⟩, ⟨17, true, (3033/31250)⟩, ⟨236, true, (11723/125000)⟩, ⟨689, true, (173151/1000000)⟩, ⟨679, true, (27417/125000)⟩, ⟨167, true, (194213/1000000)⟩, ⟨156, true, (117113/500000)⟩, ⟨146, true, (259023/1000000)⟩, ⟨135, false, (139273/200000)⟩, ⟨134, false, (137987/200000)⟩, ⟨234, true, (279367/1000000)⟩, ⟨49, true, (229729/1000000)⟩, ⟨39, true, (604/3125)⟩, ⟨259, true, (403207/1000000)⟩, ⟨249, true, (275331/500000)⟩, ⟨257, true, (155937/1000000)⟩, ⟨246, true, (27727/200000)⟩, ⟨369, true, (148993/1000000)⟩, ⟨359, true, (10811/50000)⟩, ⟨345, true, (60727/200000)⟩, ⟨45, true, (60727/200000)⟩, ⟨347, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨27, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 24, 26, 28, 35, 39, 40, 46, 53, 60, 62, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 78, [9, 54, 24], ⟨239, true, (335777/1000000)⟩⟩, ⟨.polynomial 42, [24, 58, 15], ⟨124, true, (245329/500000)⟩⟩, ⟨.polynomial 44, [60, 59, 15], ⟨125, true, (210113/500000)⟩⟩, ⟨.polynomial 45, [60, 7, 15], ⟨127, true, (387713/1000000)⟩⟩, ⟨.polynomial 46, [8, 58, 15], ⟨279, true, (103209/250000)⟩⟩, ⟨.polynomial 47, [60, 59, 15], ⟨289, true, (359151/1000000)⟩⟩, ⟨.polynomial 48, [55, 53, 13], ⟨145, true, (156323/500000)⟩⟩, ⟨.polynomial 4, [71, 13, 70, 68, 12], ⟨13, true, (6167/62500)⟩⟩]
def state32 : List Endpoint := [⟨13, true, (6167/62500)⟩, ⟨145, true, (156323/500000)⟩, ⟨289, true, (359151/1000000)⟩, ⟨279, true, (103209/250000)⟩, ⟨127, true, (387713/1000000)⟩, ⟨125, true, (210113/500000)⟩, ⟨124, true, (245329/500000)⟩, ⟨239, true, (335777/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 79, [10, 31, 73, 25, 52], ⟨236, true, (23467/250000)⟩⟩, ⟨.polynomial 49, [26, 60, 9, 35, 25], ⟨235, true, (771/2500)⟩⟩, ⟨.polynomial 67, [69, 35, 9, 40, 51], ⟨389, true, (11589/100000)⟩⟩, ⟨.polynomial 68, [28, 59, 32, 37, 50], ⟨349, true, (279973/1000000)⟩⟩, ⟨.polynomial 8, [2, 60, 32, 38, 51], ⟨359, true, (109499/500000)⟩⟩, ⟨.polynomial 69, [10, 62, 35, 6, 52], ⟨157, true, (25459/200000)⟩⟩, ⟨.polynomial 70, [80, 43, 74, 12, 49], ⟨14, true, (111593/1000000)⟩⟩, ⟨.polynomial 12, [73, 34, 69, 79, 35, 78, 60], ⟨569, true, (43813/200000)⟩⟩]
def state33 : List Endpoint := [⟨569, true, (43813/200000)⟩, ⟨14, true, (111593/1000000)⟩, ⟨157, true, (25459/200000)⟩, ⟨359, true, (109499/500000)⟩, ⟨349, true, (279973/1000000)⟩, ⟨389, true, (11589/100000)⟩, ⟨235, true, (771/2500)⟩, ⟨236, true, (23467/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 71, [33, 22, 69, 81, 14, 79, 56], ⟨46, true, (42279/250000)⟩⟩, ⟨.polynomial 72, [46, 82, 73, 0, 38, 23, 55], ⟨69, true, (24697/250000)⟩⟩, ⟨.polynomial 73, [10, 41, 24, 35, 81, 16, 62], ⟨136, true, (62191/500000)⟩⟩, ⟨.polynomial 74, [82, 40, 1, 36, 38, 42, 63], ⟨369, true, (3061/20000)⟩⟩, ⟨.polynomial 15, [46, 77, 13, 11, 73, 78, 35], ⟨246, true, (223/1600)⟩⟩, ⟨.polynomial 75, [14, 24, 18, 49, 19, 71, 60], ⟨137, true, (10737/40000)⟩⟩, ⟨.polynomial 54, [70, 25, 42, 50, 43, 72, 61], ⟨379, true, (2841/15625)⟩⟩, ⟨.polynomial 55, [13, 70, 20, 51, 23, 72, 38], ⟨247, true, (15361/100000)⟩⟩]
def state34 : List Endpoint := [⟨247, true, (15361/100000)⟩, ⟨379, true, (2841/15625)⟩, ⟨137, true, (10737/40000)⟩, ⟨246, true, (223/1600)⟩, ⟨369, true, (3061/20000)⟩, ⟨136, true, (62191/500000)⟩, ⟨69, true, (24697/250000)⟩, ⟨46, true, (42279/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 56, [41, 10, 22, 74, 24, 73, 40], ⟨257, true, (9969/62500)⟩⟩, ⟨.polynomial 80, [90, 88, 16], ⟨23, true, (69967/250000)⟩⟩, ⟨.polynomial 58, [17, 83, 7], ⟨123, true, (249/800)⟩⟩, ⟨.polynomial 59, [18, 81, 7], ⟨239, true, (169959/500000)⟩⟩, ⟨.polynomial 60, [4, 3, 77], ⟨245, true, (203057/500000)⟩⟩, ⟨.polynomial 61, [0, 66, 61], ⟨259, false, (719381/1000000)⟩⟩, ⟨.polynomial 61, [1, 50, 62], ⟨249, true, (560321/1000000)⟩⟩, ⟨.polynomial 62, [10, 88, 45], ⟨124, true, (245699/500000)⟩⟩]
def state35 : List Endpoint := [⟨124, true, (245699/500000)⟩, ⟨249, true, (560321/1000000)⟩, ⟨259, false, (719381/1000000)⟩, ⟨245, true, (203057/500000)⟩, ⟨239, true, (169959/500000)⟩, ⟨123, true, (249/800)⟩, ⟨23, true, (69967/250000)⟩, ⟨257, true, (9969/62500)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 24, [90, 86, 16], ⟨259, true, (81013/200000)⟩⟩, ⟨.polynomial 29, [82, 80, 19], ⟨145, true, (62659/200000)⟩⟩, ⟨.polynomial 30, [6, 79], ⟨39, true, (195907/1000000)⟩⟩, ⟨.polynomial 31, [2, 78], ⟨59, true, (65927/500000)⟩⟩, ⟨.polynomial 32, [31, 67], ⟨79, true, (85957/500000)⟩⟩, ⟨.polynomial 33, [31, 79], ⟨89, true, (157077/1000000)⟩⟩, ⟨.polynomial 35, [12], ⟨234, true, (69967/250000)⟩⟩, ⟨.polynomial 36, [5], ⟨134, false, (137341/200000)⟩⟩]
def state36 : List Endpoint := [⟨134, false, (137341/200000)⟩, ⟨234, true, (69967/250000)⟩, ⟨89, true, (157077/1000000)⟩, ⟨79, true, (85957/500000)⟩, ⟨59, true, (65927/500000)⟩, ⟨39, true, (195907/1000000)⟩, ⟨145, true, (62659/200000)⟩, ⟨259, true, (81013/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [85, 31, 103, 105, 25, 8, 93], ⟨146, true, (260217/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [86, 32, 104, 106, 59, 10, 29], ⟨469, true, (38931/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [87, 33, 105, 107, 103, 39, 93], ⟨156, true, (234331/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [88, 34, 106, 108, 51, 39, 21], ⟨167, true, (196197/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [89, 35, 107, 109, 7, 39, 21], ⟨679, true, (225737/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [90, 36, 108, 110, 7, 39, 34], ⟨689, true, (177009/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [90, 25, 29, 111, 20, 7], ⟨236, true, (23563/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,5, true⟩, [86, 96, 22, 23, 48, 74], ⟨57, true, (14717/125000)⟩⟩]
def state37 : List Endpoint := [⟨57, true, (14717/125000)⟩, ⟨236, true, (23563/250000)⟩, ⟨689, true, (177009/1000000)⟩, ⟨679, true, (225737/1000000)⟩, ⟨167, true, (196197/1000000)⟩, ⟨156, true, (234331/1000000)⟩, ⟨469, true, (38931/125000)⟩, ⟨146, true, (260217/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨57, true, (14717/125000)⟩, ⟨236, true, (23563/250000)⟩, ⟨689, true, (177009/1000000)⟩, ⟨679, true, (225737/1000000)⟩, ⟨167, true, (196197/1000000)⟩, ⟨156, true, (234331/1000000)⟩, ⟨469, true, (38931/125000)⟩, ⟨146, true, (260217/1000000)⟩, ⟨134, false, (137341/200000)⟩, ⟨234, true, (69967/250000)⟩, ⟨59, true, (65927/500000)⟩, ⟨39, true, (195907/1000000)⟩, ⟨145, true, (62659/200000)⟩, ⟨259, true, (81013/200000)⟩, ⟨249, true, (560321/1000000)⟩, ⟨259, false, (719381/1000000)⟩, ⟨123, true, (249/800)⟩, ⟨257, true, (9969/62500)⟩, ⟨247, true, (15361/100000)⟩, ⟨246, true, (223/1600)⟩, ⟨369, true, (3061/20000)⟩, ⟨136, true, (62191/500000)⟩, ⟨569, true, (43813/200000)⟩, ⟨14, true, (111593/1000000)⟩, ⟨359, true, (109499/500000)⟩, ⟨235, true, (771/2500)⟩, ⟨125, true, (210113/500000)⟩, ⟨25, true, (352767/1000000)⟩, ⟨135, false, (139273/200000)⟩, ⟨345, true, (60727/200000)⟩, ⟨347, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨27, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 17, 18, 21, 23, 24, 27, 28, 29, 32, 33, 35, 38, 45, 49, 63, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [41, 51, 17, 18, 68, 23, 63], ⟨17, true, (48649/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [42, 52, 18, 19, 27, 13], ⟨157, true, (64531/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [41, 8, 58, 21, 70, 25, 64], ⟨16, true, (23743/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [18, 25, 59, 63, 48, 13], ⟨56, false, (494551/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [40, 55, 56, 34, 5, 23, 64], ⟨267, true, (20139/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [40, 3, 54, 56, 14, 30, 21], ⟨237, true, (72387/250000)⟩⟩, ⟨.polynomial 76, [73, 71, 7], ⟨23, true, (70063/250000)⟩⟩, ⟨.polynomial 41, [71, 7, 58], ⟨45, true, (37967/125000)⟩⟩]
def state38 : List Endpoint := [⟨45, true, (37967/125000)⟩, ⟨23, true, (70063/250000)⟩, ⟨237, true, (72387/250000)⟩, ⟨267, true, (20139/200000)⟩, ⟨56, false, (494551/1000000)⟩, ⟨16, true, (23743/250000)⟩, ⟨157, true, (64531/500000)⟩, ⟨17, true, (48649/500000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 77, [9, 67, 29], ⟨123, true, (155817/500000)⟩⟩, ⟨.polynomial 78, [10, 65, 29], ⟨239, true, (170151/500000)⟩⟩, ⟨.polynomial 42, [29, 69, 17], ⟨124, true, (30787/62500)⟩⟩, ⟨.polynomial 44, [71, 70, 16], ⟨125, true, (420331/1000000)⟩⟩, ⟨.polynomial 45, [71, 7, 16], ⟨127, true, (97473/250000)⟩⟩, ⟨.polynomial 46, [8, 69, 16], ⟨279, true, (52429/125000)⟩⟩, ⟨.polynomial 47, [71, 70, 16], ⟨289, true, (363009/1000000)⟩⟩, ⟨.polynomial 48, [66, 64, 13], ⟨145, true, (157531/500000)⟩⟩]
def state39 : List Endpoint := [⟨145, true, (157531/500000)⟩, ⟨289, true, (363009/1000000)⟩, ⟨279, true, (52429/125000)⟩, ⟨127, true, (97473/250000)⟩, ⟨125, true, (420331/1000000)⟩, ⟨124, true, (30787/62500)⟩, ⟨239, true, (170151/500000)⟩, ⟨123, true, (155817/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 4, [82, 13, 81, 79, 12], ⟨13, true, (6187/62500)⟩⟩, ⟨.polynomial 79, [10, 36, 84, 26, 63], ⟨236, true, (9433/100000)⟩⟩, ⟨.polynomial 49, [27, 71, 9, 47, 26], ⟨235, true, (62153/200000)⟩⟩, ⟨.polynomial 67, [80, 43, 9, 51, 62], ⟨389, true, (23487/200000)⟩⟩, ⟨.polynomial 68, [29, 70, 34, 49, 61], ⟨349, true, (284291/1000000)⟩⟩, ⟨.polynomial 81, [48, 72, 13, 38, 62], ⟨57, true, (368/3125)⟩⟩, ⟨.polynomial 8, [3, 72, 35, 51, 63], ⟨359, true, (110067/500000)⟩⟩, ⟨.polynomial 69, [11, 74, 40, 7, 64], ⟨157, true, (32371/250000)⟩⟩]
def state40 : List Endpoint := [⟨157, true, (32371/250000)⟩, ⟨359, true, (110067/500000)⟩, ⟨57, true, (368/3125)⟩, ⟨349, true, (284291/1000000)⟩, ⟨389, true, (23487/200000)⟩, ⟨235, true, (62153/200000)⟩, ⟨236, true, (9433/100000)⟩, ⟨13, true, (6187/62500)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 70, [92, 55, 86, 13, 61], ⟨14, true, (22381/200000)⟩⟩, ⟨.polynomial 12, [85, 36, 81, 91, 38, 90, 72], ⟨569, true, (220027/1000000)⟩⟩, ⟨.polynomial 71, [35, 23, 81, 93, 15, 91, 68], ⟨46, true, (169489/1000000)⟩⟩, ⟨.polynomial 72, [58, 94, 85, 0, 41, 24, 67], ⟨69, true, (99917/1000000)⟩⟩, ⟨.polynomial 73, [11, 47, 25, 37, 93, 17, 74], ⟨136, true, (124909/1000000)⟩⟩, ⟨.polynomial 74, [94, 43, 1, 38, 40, 48, 75], ⟨369, true, (7781/50000)⟩⟩, ⟨.polynomial 15, [59, 89, 14, 12, 85, 90, 58], ⟨246, true, (13991/100000)⟩⟩, ⟨.polynomial 75, [15, 25, 19, 61, 20, 83, 72], ⟨137, true, (33783/125000)⟩⟩]
def state41 : List Endpoint := [⟨137, true, (33783/125000)⟩, ⟨246, true, (13991/100000)⟩, ⟨369, true, (7781/50000)⟩, ⟨136, true, (124909/1000000)⟩, ⟨69, true, (99917/1000000)⟩, ⟨46, true, (169489/1000000)⟩, ⟨569, true, (220027/1000000)⟩, ⟨14, true, (22381/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨137, true, (33783/125000)⟩, ⟨246, true, (13991/100000)⟩, ⟨369, true, (7781/50000)⟩, ⟨136, true, (124909/1000000)⟩, ⟨46, true, (169489/1000000)⟩, ⟨569, true, (220027/1000000)⟩, ⟨14, true, (22381/200000)⟩, ⟨157, true, (32371/250000)⟩, ⟨359, true, (110067/500000)⟩, ⟨57, true, (368/3125)⟩, ⟨349, true, (284291/1000000)⟩, ⟨389, true, (23487/200000)⟩, ⟨235, true, (62153/200000)⟩, ⟨236, true, (9433/100000)⟩, ⟨289, true, (363009/1000000)⟩, ⟨279, true, (52429/125000)⟩, ⟨127, true, (97473/250000)⟩, ⟨125, true, (420331/1000000)⟩, ⟨124, true, (30787/62500)⟩, ⟨123, true, (155817/500000)⟩, ⟨237, true, (72387/250000)⟩, ⟨17, true, (48649/500000)⟩, ⟨146, true, (260217/1000000)⟩, ⟨134, false, (137341/200000)⟩, ⟨234, true, (69967/250000)⟩, ⟨259, true, (81013/200000)⟩, ⟨249, true, (560321/1000000)⟩, ⟨25, true, (352767/1000000)⟩, ⟨135, false, (139273/200000)⟩, ⟨345, true, (60727/200000)⟩, ⟨347, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨27, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 23, 26, 31, 39, 40, 41, 45, 46, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 54, [50, 20, 25, 30, 26, 52, 41], ⟨379, true, (36721/200000)⟩⟩, ⟨.polynomial 55, [13, 50, 18, 31, 20, 52, 29], ⟨247, true, (154127/1000000)⟩⟩, ⟨.polynomial 56, [26, 9, 20, 54, 21, 53, 25], ⟨257, true, (161687/1000000)⟩⟩, ⟨.polynomial 80, [70, 68, 16], ⟨23, true, (28033/100000)⟩⟩, ⟨.polynomial 21, [68, 13, 55], ⟨45, true, (3797/12500)⟩⟩, ⟨.polynomial 58, [18, 64, 8], ⟨123, true, (312239/1000000)⟩⟩, ⟨.polynomial 59, [19, 62, 8], ⟨239, true, (6859/20000)⟩⟩, ⟨.polynomial 60, [5, 4, 58], ⟨245, true, (204407/500000)⟩⟩]
def state42 : List Endpoint := [⟨245, true, (204407/500000)⟩, ⟨239, true, (6859/20000)⟩, ⟨123, true, (312239/1000000)⟩, ⟨45, true, (3797/12500)⟩, ⟨23, true, (28033/100000)⟩, ⟨257, true, (161687/1000000)⟩, ⟨247, true, (154127/1000000)⟩, ⟨379, true, (36721/200000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 61, [0, 47, 42], ⟨259, false, (716681/1000000)⟩⟩, ⟨.polynomial 61, [1, 34, 43], ⟨249, true, (564879/1000000)⟩⟩, ⟨.polynomial 62, [11, 69, 32], ⟨124, true, (493127/1000000)⟩⟩, ⟨.polynomial 24, [71, 67, 16], ⟨259, true, (406027/1000000)⟩⟩, ⟨.polynomial 29, [63, 61, 19], ⟨145, true, (78871/250000)⟩⟩, ⟨.polynomial 30, [6, 60], ⟨39, true, (39531/200000)⟩⟩, ⟨.polynomial 31, [2, 59], ⟨59, true, (132167/1000000)⟩⟩, ⟨.polynomial 32, [30, 48], ⟨79, true, (8733/50000)⟩⟩]
def state43 : List Endpoint := [⟨79, true, (8733/50000)⟩, ⟨59, true, (132167/1000000)⟩, ⟨39, true, (39531/200000)⟩, ⟨145, true, (78871/250000)⟩, ⟨259, true, (406027/1000000)⟩, ⟨124, true, (493127/1000000)⟩, ⟨249, true, (564879/1000000)⟩, ⟨259, false, (716681/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 33, [30, 60], ⟨89, true, (31753/200000)⟩⟩, ⟨.polynomial 34, [12, 51], ⟨49, true, (3591/15625)⟩⟩, ⟨.polynomial 35, [14], ⟨234, true, (28033/100000)⟩⟩, ⟨.polynomial 36, [6], ⟨134, false, (171129/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [67, 33, 85, 87, 26, 9, 75], ⟨146, true, (130383/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [68, 34, 86, 88, 3, 11, 31], ⟨469, true, (313407/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [69, 35, 87, 89, 85, 39, 75], ⟨156, true, (234353/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [70, 36, 88, 90, 44, 39, 23], ⟨167, true, (197197/1000000)⟩⟩]
def state44 : List Endpoint := [⟨167, true, (197197/1000000)⟩, ⟨156, true, (234353/1000000)⟩, ⟨469, true, (313407/1000000)⟩, ⟨146, true, (130383/500000)⟩, ⟨134, false, (171129/250000)⟩, ⟨234, true, (28033/100000)⟩, ⟨49, true, (3591/15625)⟩, ⟨89, true, (31753/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [71, 37, 89, 91, 8, 39, 23], ⟨679, true, (114551/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [72, 38, 90, 92, 8, 39, 36], ⟨689, true, (1433/8000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [72, 27, 30, 93, 22, 7], ⟨236, true, (757/8000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,5, true⟩, [68, 78, 24, 25, 54, 22], ⟨57, true, (59363/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [69, 79, 25, 26, 96, 34, 91], ⟨17, true, (97429/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [70, 80, 26, 27, 46, 16], ⟨157, true, (6529/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [69, 8, 86, 31, 98, 36, 92], ⟨16, true, (19001/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [22, 36, 87, 91, 76, 16], ⟨56, false, (246887/500000)⟩⟩]
def state45 : List Endpoint := [⟨56, false, (246887/500000)⟩, ⟨16, true, (19001/200000)⟩, ⟨157, true, (6529/50000)⟩, ⟨17, true, (97429/1000000)⟩, ⟨57, true, (59363/500000)⟩, ⟨236, true, (757/8000)⟩, ⟨689, true, (1433/8000)⟩, ⟨679, true, (114551/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨56, false, (246887/500000)⟩, ⟨16, true, (19001/200000)⟩, ⟨157, true, (6529/50000)⟩, ⟨17, true, (97429/1000000)⟩, ⟨57, true, (59363/500000)⟩, ⟨236, true, (757/8000)⟩, ⟨689, true, (1433/8000)⟩, ⟨679, true, (114551/500000)⟩, ⟨167, true, (197197/1000000)⟩, ⟨156, true, (234353/1000000)⟩, ⟨146, true, (130383/500000)⟩, ⟨134, false, (171129/250000)⟩, ⟨234, true, (28033/100000)⟩, ⟨39, true, (39531/200000)⟩, ⟨259, true, (406027/1000000)⟩, ⟨249, true, (564879/1000000)⟩, ⟨123, true, (312239/1000000)⟩, ⟨257, true, (161687/1000000)⟩, ⟨246, true, (13991/100000)⟩, ⟨369, true, (7781/50000)⟩, ⟨136, true, (124909/1000000)⟩, ⟨359, true, (110067/500000)⟩, ⟨235, true, (62153/200000)⟩, ⟨25, true, (352767/1000000)⟩, ⟨135, false, (139273/200000)⟩, ⟨345, true, (60727/200000)⟩, ⟨347, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨27, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 18, 20, 22, 26, 29, 33, 34, 35, 40, 44, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [32, 47, 48, 26, 5, 18, 56], ⟨267, true, (50421/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [32, 3, 46, 48, 13, 23, 17], ⟨237, true, (290403/1000000)⟩⟩, ⟨.polynomial 76, [65, 63, 7], ⟨23, true, (449/1600)⟩⟩, ⟨.polynomial 41, [63, 7, 50], ⟨45, true, (152363/500000)⟩⟩, ⟨.polynomial 77, [9, 59, 24], ⟨123, true, (156267/500000)⟩⟩, ⟨.polynomial 78, [10, 57, 24], ⟨239, true, (68649/200000)⟩⟩, ⟨.polynomial 42, [24, 61, 16], ⟨124, true, (123419/250000)⟩⟩, ⟨.polynomial 44, [63, 62, 16], ⟨125, true, (420353/1000000)⟩⟩]
def state46 : List Endpoint := [⟨125, true, (420353/1000000)⟩, ⟨124, true, (123419/250000)⟩, ⟨239, true, (68649/200000)⟩, ⟨123, true, (156267/500000)⟩, ⟨45, true, (152363/500000)⟩, ⟨23, true, (449/1600)⟩, ⟨237, true, (290403/1000000)⟩, ⟨267, true, (50421/500000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 45, [63, 7, 16], ⟨127, true, (391039/1000000)⟩⟩, ⟨.polynomial 46, [8, 61, 16], ⟨279, true, (13217/31250)⟩⟩, ⟨.polynomial 47, [63, 62, 16], ⟨289, true, (2921/8000)⟩⟩, ⟨.polynomial 48, [58, 56, 13], ⟨145, true, (15829/50000)⟩⟩, ⟨.polynomial 4, [74, 13, 73, 71, 12], ⟨13, true, (12397/125000)⟩⟩, ⟨.polynomial 79, [10, 31, 76, 25, 55], ⟨236, true, (18937/200000)⟩⟩, ⟨.polynomial 49, [26, 63, 9, 39, 25], ⟨235, true, (78111/250000)⟩⟩, ⟨.polynomial 67, [72, 36, 9, 43, 54], ⟨389, true, (118357/1000000)⟩⟩]
def state47 : List Endpoint := [⟨389, true, (118357/1000000)⟩, ⟨235, true, (78111/250000)⟩, ⟨236, true, (18937/200000)⟩, ⟨13, true, (12397/125000)⟩, ⟨145, true, (15829/50000)⟩, ⟨289, true, (2921/8000)⟩, ⟨279, true, (13217/31250)⟩, ⟨127, true, (391039/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 68, [28, 62, 31, 41, 53], ⟨349, true, (286359/1000000)⟩⟩, ⟨.polynomial 81, [40, 64, 13, 34, 54], ⟨57, true, (14869/125000)⟩⟩, ⟨.polynomial 8, [3, 64, 32, 43, 55], ⟨359, true, (13799/62500)⟩⟩, ⟨.polynomial 69, [11, 66, 36, 7, 56], ⟨157, true, (3271/25000)⟩⟩, ⟨.polynomial 70, [84, 47, 78, 13, 53], ⟨14, true, (112081/1000000)⟩⟩, ⟨.polynomial 12, [77, 34, 73, 83, 35, 82, 64], ⟨569, true, (220609/1000000)⟩⟩, ⟨.polynomial 71, [34, 23, 73, 85, 15, 83, 60], ⟨46, true, (169723/1000000)⟩⟩, ⟨.polynomial 72, [50, 86, 77, 0, 38, 24, 59], ⟨69, true, (100457/1000000)⟩⟩]
def state48 : List Endpoint := [⟨69, true, (100457/1000000)⟩, ⟨46, true, (169723/1000000)⟩, ⟨569, true, (220609/1000000)⟩, ⟨14, true, (112081/1000000)⟩, ⟨157, true, (3271/25000)⟩, ⟨359, true, (13799/62500)⟩, ⟨57, true, (14869/125000)⟩, ⟨349, true, (286359/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 73, [11, 42, 25, 36, 85, 17, 66], ⟨136, true, (62623/500000)⟩⟩, ⟨.polynomial 74, [86, 40, 1, 37, 38, 43, 67], ⟨369, true, (157027/1000000)⟩⟩, ⟨.polynomial 15, [51, 81, 14, 12, 77, 82, 50], ⟨246, true, (140277/1000000)⟩⟩, ⟨.polynomial 75, [15, 25, 19, 53, 20, 75, 64], ⟨137, true, (271443/1000000)⟩⟩, ⟨.polynomial 54, [74, 26, 42, 54, 43, 76, 65], ⟨379, true, (92249/500000)⟩⟩, ⟨.polynomial 55, [14, 74, 21, 55, 24, 76, 53], ⟨247, true, (6179/40000)⟩⟩, ⟨.polynomial 56, [42, 10, 23, 78, 25, 77, 41], ⟨257, true, (40779/250000)⟩⟩, ⟨.polynomial 80, [94, 92, 17], ⟨23, true, (56137/200000)⟩⟩]
def state49 : List Endpoint := [⟨23, true, (56137/200000)⟩, ⟨257, true, (40779/250000)⟩, ⟨247, true, (6179/40000)⟩, ⟨379, true, (92249/500000)⟩, ⟨137, true, (271443/1000000)⟩, ⟨246, true, (140277/1000000)⟩, ⟨369, true, (157027/1000000)⟩, ⟨136, true, (62623/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 21, [92, 14, 79], ⟨45, true, (38119/125000)⟩⟩, ⟨.polynomial 58, [19, 88, 8], ⟨123, true, (312931/1000000)⟩⟩, ⟨.polynomial 59, [20, 86, 8], ⟨239, true, (43089/125000)⟩⟩, ⟨.polynomial 60, [5, 4, 82], ⟨245, true, (410591/1000000)⟩⟩, ⟨.polynomial 61, [0, 71, 66], ⟨259, false, (89363/125000)⟩⟩, ⟨.polynomial 61, [1, 51, 67], ⟨249, true, (283809/500000)⟩⟩, ⟨.polynomial 62, [11, 93, 48], ⟨124, true, (494043/1000000)⟩⟩, ⟨.polynomial 24, [95, 91, 17], ⟨259, true, (406609/1000000)⟩⟩]
def state50 : List Endpoint := [⟨259, true, (406609/1000000)⟩, ⟨124, true, (494043/1000000)⟩, ⟨249, true, (283809/500000)⟩, ⟨259, false, (89363/125000)⟩, ⟨245, true, (410591/1000000)⟩, ⟨239, true, (43089/125000)⟩, ⟨123, true, (312931/1000000)⟩, ⟨45, true, (38119/125000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨259, true, (406609/1000000)⟩, ⟨124, true, (494043/1000000)⟩, ⟨249, true, (283809/500000)⟩, ⟨259, false, (89363/125000)⟩, ⟨239, true, (43089/125000)⟩, ⟨123, true, (312931/1000000)⟩, ⟨45, true, (38119/125000)⟩, ⟨23, true, (56137/200000)⟩, ⟨257, true, (40779/250000)⟩, ⟨247, true, (6179/40000)⟩, ⟨379, true, (92249/500000)⟩, ⟨137, true, (271443/1000000)⟩, ⟨246, true, (140277/1000000)⟩, ⟨369, true, (157027/1000000)⟩, ⟨136, true, (62623/500000)⟩, ⟨46, true, (169723/1000000)⟩, ⟨569, true, (220609/1000000)⟩, ⟨14, true, (112081/1000000)⟩, ⟨157, true, (3271/25000)⟩, ⟨359, true, (13799/62500)⟩, ⟨349, true, (286359/1000000)⟩, ⟨389, true, (118357/1000000)⟩, ⟨235, true, (78111/250000)⟩, ⟨236, true, (18937/200000)⟩, ⟨289, true, (2921/8000)⟩, ⟨279, true, (13217/31250)⟩, ⟨127, true, (391039/1000000)⟩, ⟨125, true, (420353/1000000)⟩, ⟨17, true, (97429/1000000)⟩, ⟨25, true, (352767/1000000)⟩, ⟨135, false, (139273/200000)⟩, ⟨345, true, (60727/200000)⟩, ⟨347, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨27, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24, 25, 26, 29, 30, 31, 32, 43, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 29, [53, 51, 18], ⟨145, true, (7921/25000)⟩⟩, ⟨.polynomial 30, [5, 50], ⟨39, true, (19867/100000)⟩⟩, ⟨.polynomial 31, [2, 49], ⟨59, true, (33089/250000)⟩⟩, ⟨.polynomial 32, [28, 38], ⟨79, true, (176123/1000000)⟩⟩, ⟨.polynomial 33, [28, 50], ⟨89, true, (15969/100000)⟩⟩, ⟨.polynomial 34, [11, 41], ⟨49, true, (115363/500000)⟩⟩, ⟨.polynomial 35, [13], ⟨234, true, (56137/200000)⟩⟩, ⟨.polynomial 36, [6], ⟨134, false, (17079/25000)⟩⟩]
def state51 : List Endpoint := [⟨134, false, (17079/25000)⟩, ⟨234, true, (56137/200000)⟩, ⟨49, true, (115363/500000)⟩, ⟨89, true, (15969/100000)⟩, ⟨79, true, (176123/1000000)⟩, ⟨59, true, (33089/250000)⟩, ⟨39, true, (19867/100000)⟩, ⟨145, true, (7921/25000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [57, 31, 75, 77, 25, 9, 65], ⟨146, true, (261063/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [58, 32, 76, 78, 3, 11, 29], ⟨469, true, (314953/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [59, 33, 77, 79, 75, 37, 65], ⟨156, true, (117179/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [60, 34, 78, 80, 39, 37, 22], ⟨167, true, (197771/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [61, 35, 79, 81, 8, 37, 22], ⟨679, true, (115441/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [62, 36, 80, 82, 8, 37, 34], ⟨689, true, (90169/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [62, 26, 29, 83, 21, 7], ⟨236, true, (47447/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,5, true⟩, [58, 68, 23, 24, 44, 21], ⟨57, true, (119637/1000000)⟩⟩]
def state52 : List Endpoint := [⟨57, true, (119637/1000000)⟩, ⟨236, true, (47447/500000)⟩, ⟨689, true, (90169/500000)⟩, ⟨679, true, (115441/500000)⟩, ⟨167, true, (197771/1000000)⟩, ⟨156, true, (117179/500000)⟩, ⟨469, true, (314953/1000000)⟩, ⟨146, true, (261063/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [59, 69, 24, 25, 86, 33, 81], ⟨17, true, (9751/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [60, 70, 25, 26, 44, 16], ⟨157, true, (131557/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [59, 8, 76, 30, 88, 35, 82], ⟨16, true, (5939/62500)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [22, 35, 77, 81, 66, 16], ⟨56, false, (246631/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [58, 73, 74, 52, 5, 32, 82], ⟨267, true, (6309/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [58, 3, 72, 74, 14, 43, 26], ⟨237, true, (145513/500000)⟩⟩, ⟨.polynomial 76, [91, 89, 7], ⟨23, true, (140447/500000)⟩⟩, ⟨.polynomial 41, [89, 7, 76], ⟨45, true, (305637/1000000)⟩⟩]
def state53 : List Endpoint := [⟨45, true, (305637/1000000)⟩, ⟨23, true, (140447/500000)⟩, ⟨237, true, (145513/500000)⟩, ⟨267, true, (6309/62500)⟩, ⟨56, false, (246631/500000)⟩, ⟨16, true, (5939/62500)⟩, ⟨157, true, (131557/1000000)⟩, ⟨17, true, (9751/100000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 77, [9, 85, 38], ⟨123, true, (15657/50000)⟩⟩, ⟨.polynomial 78, [10, 83, 38], ⟨239, true, (344921/1000000)⟩⟩, ⟨.polynomial 42, [38, 87, 17], ⟨124, true, (24717/50000)⟩⟩, ⟨.polynomial 44, [89, 88, 16], ⟨125, true, (210179/500000)⟩⟩, ⟨.polynomial 45, [89, 7, 16], ⟨127, true, (78343/200000)⟩⟩, ⟨.polynomial 46, [8, 87, 16], ⟨279, true, (212413/500000)⟩⟩, ⟨.polynomial 47, [89, 88, 16], ⟨289, true, (183169/500000)⟩⟩, ⟨.polynomial 48, [84, 82, 13], ⟨145, true, (317557/1000000)⟩⟩]
def state54 : List Endpoint := [⟨145, true, (317557/1000000)⟩, ⟨289, true, (183169/500000)⟩, ⟨279, true, (212413/500000)⟩, ⟨127, true, (78343/200000)⟩, ⟨125, true, (210179/500000)⟩, ⟨124, true, (24717/50000)⟩, ⟨239, true, (344921/1000000)⟩, ⟨123, true, (15657/50000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨145, true, (317557/1000000)⟩, ⟨289, true, (183169/500000)⟩, ⟨279, true, (212413/500000)⟩, ⟨127, true, (78343/200000)⟩, ⟨125, true, (210179/500000)⟩, ⟨124, true, (24717/50000)⟩, ⟨239, true, (344921/1000000)⟩, ⟨123, true, (15657/50000)⟩, ⟨45, true, (305637/1000000)⟩, ⟨23, true, (140447/500000)⟩, ⟨237, true, (145513/500000)⟩, ⟨56, false, (246631/500000)⟩, ⟨16, true, (5939/62500)⟩, ⟨17, true, (9751/100000)⟩, ⟨146, true, (261063/1000000)⟩, ⟨134, false, (17079/25000)⟩, ⟨234, true, (56137/200000)⟩, ⟨39, true, (19867/100000)⟩, ⟨259, true, (406609/1000000)⟩, ⟨249, true, (283809/500000)⟩, ⟨257, true, (40779/250000)⟩, ⟨246, true, (140277/1000000)⟩, ⟨359, true, (13799/62500)⟩, ⟨25, true, (352767/1000000)⟩, ⟨135, false, (139273/200000)⟩, ⟨345, true, (60727/200000)⟩, ⟨347, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨27, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 23, 24, 25, 30, 32, 34, 40, 44, 51, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 4, [62, 12, 61, 59, 11], ⟨13, true, (19859/200000)⟩⟩, ⟨.polynomial 79, [10, 22, 64, 17, 43], ⟨236, true, (94937/1000000)⟩⟩, ⟨.polynomial 49, [18, 51, 9, 27, 17], ⟨235, true, (156777/500000)⟩⟩, ⟨.polynomial 67, [60, 25, 9, 31, 42], ⟨389, true, (59441/500000)⟩⟩, ⟨.polynomial 68, [20, 50, 23, 29, 41], ⟨349, true, (71903/250000)⟩⟩, ⟨.polynomial 81, [28, 52, 13, 25, 42], ⟨57, true, (119799/1000000)⟩⟩, ⟨.polynomial 8, [3, 52, 24, 31, 43], ⟨359, true, (22119/100000)⟩⟩, ⟨.polynomial 69, [11, 54, 27, 7, 44], ⟨157, true, (131727/1000000)⟩⟩]
def state55 : List Endpoint := [⟨157, true, (131727/1000000)⟩, ⟨359, true, (22119/100000)⟩, ⟨57, true, (119799/1000000)⟩, ⟨349, true, (71903/250000)⟩, ⟨389, true, (59441/500000)⟩, ⟨235, true, (156777/500000)⟩, ⟨236, true, (94937/1000000)⟩, ⟨13, true, (19859/200000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 70, [72, 35, 66, 13, 41], ⟨14, true, (28047/250000)⟩⟩, ⟨.polynomial 12, [65, 26, 61, 71, 27, 70, 52], ⟨569, true, (220951/1000000)⟩⟩, ⟨.polynomial 71, [26, 22, 61, 73, 15, 71, 48], ⟨46, true, (1359/8000)⟩⟩, ⟨.polynomial 72, [38, 74, 65, 0, 30, 23, 47], ⟨69, true, (100783/1000000)⟩⟩, ⟨.polynomial 73, [11, 33, 24, 28, 73, 17, 54], ⟨136, true, (125469/1000000)⟩⟩, ⟨.polynomial 74, [74, 32, 1, 29, 30, 34, 55], ⟨369, true, (39473/250000)⟩⟩, ⟨.polynomial 15, [39, 69, 14, 12, 65, 70, 38], ⟨246, true, (5621/40000)⟩⟩, ⟨.polynomial 75, [15, 25, 19, 41, 20, 63, 52], ⟨137, true, (272231/1000000)⟩⟩]
def state56 : List Endpoint := [⟨137, true, (272231/1000000)⟩, ⟨246, true, (5621/40000)⟩, ⟨369, true, (39473/250000)⟩, ⟨136, true, (125469/1000000)⟩, ⟨69, true, (100783/1000000)⟩, ⟨46, true, (1359/8000)⟩, ⟨569, true, (220951/1000000)⟩, ⟨14, true, (28047/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 54, [62, 26, 34, 42, 35, 64, 53], ⟨379, true, (185051/1000000)⟩⟩, ⟨.polynomial 55, [14, 62, 21, 43, 24, 64, 41], ⟨247, true, (30941/200000)⟩⟩, ⟨.polynomial 56, [34, 10, 23, 66, 25, 65, 33], ⟨257, true, (32809/200000)⟩⟩, ⟨.polynomial 80, [82, 80, 17], ⟨23, true, (280937/1000000)⟩⟩, ⟨.polynomial 21, [80, 14, 67], ⟨45, true, (305799/1000000)⟩⟩, ⟨.polynomial 58, [19, 76, 8], ⟨123, true, (156703/500000)⟩⟩, ⟨.polynomial 59, [20, 74, 8], ⟨239, true, (345829/1000000)⟩⟩, ⟨.polynomial 60, [5, 4, 70], ⟨245, true, (1647/4000)⟩⟩]
def state57 : List Endpoint := [⟨245, true, (1647/4000)⟩, ⟨239, true, (345829/1000000)⟩, ⟨123, true, (156703/500000)⟩, ⟨45, true, (305799/1000000)⟩, ⟨23, true, (280937/1000000)⟩, ⟨257, true, (32809/200000)⟩, ⟨247, true, (30941/200000)⟩, ⟨379, true, (185051/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 61, [0, 59, 54], ⟨259, false, (142749/200000)⟩⟩, ⟨.polynomial 61, [1, 43, 55], ⟨249, true, (569359/1000000)⟩⟩, ⟨.polynomial 62, [11, 81, 40], ⟨124, true, (123647/250000)⟩⟩, ⟨.polynomial 24, [83, 79, 17], ⟨259, true, (406951/1000000)⟩⟩, ⟨.polynomial 29, [75, 73, 20], ⟨145, true, (317727/1000000)⟩⟩, ⟨.polynomial 30, [6, 72], ⟨39, true, (99657/500000)⟩⟩, ⟨.polynomial 31, [2, 71], ⟨59, true, (132467/1000000)⟩⟩, ⟨.polynomial 32, [33, 60], ⟨79, true, (176907/1000000)⟩⟩]
def state58 : List Endpoint := [⟨79, true, (176907/1000000)⟩, ⟨59, true, (132467/1000000)⟩, ⟨39, true, (99657/500000)⟩, ⟨145, true, (317727/1000000)⟩, ⟨259, true, (406951/1000000)⟩, ⟨124, true, (123647/250000)⟩, ⟨249, true, (569359/1000000)⟩, ⟨259, false, (142749/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 33, [33, 72], ⟨89, true, (160221/1000000)⟩⟩, ⟨.polynomial 34, [12, 63], ⟨49, true, (115683/500000)⟩⟩, ⟨.polynomial 35, [14], ⟨234, true, (280937/1000000)⟩⟩, ⟨.polynomial 36, [6], ⟨134, false, (682273/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [79, 34, 97, 99, 27, 9, 87], ⟨146, true, (261241/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [80, 35, 98, 100, 3, 11, 32], ⟨469, true, (315961/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [81, 36, 99, 101, 97, 42, 87], ⟨156, true, (234359/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [82, 37, 100, 102, 52, 42, 23], ⟨167, true, (198131/1000000)⟩⟩]
def state59 : List Endpoint := [⟨167, true, (198131/1000000)⟩, ⟨156, true, (234359/1000000)⟩, ⟨469, true, (315961/1000000)⟩, ⟨146, true, (261241/1000000)⟩, ⟨134, false, (682273/1000000)⟩, ⟨234, true, (280937/1000000)⟩, ⟨49, true, (115683/500000)⟩, ⟨89, true, (160221/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [83, 38, 101, 103, 8, 42, 23], ⟨679, true, (57963/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [84, 39, 102, 104, 8, 42, 37], ⟨689, true, (45259/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [84, 27, 31, 105, 22, 7], ⟨236, true, (2377/25000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,5, true⟩, [80, 90, 24, 25, 66, 22], ⟨57, true, (120249/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [81, 91, 25, 26, 108, 35, 103], ⟨17, true, (97561/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [82, 92, 26, 27, 49, 16], ⟨157, true, (26439/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [81, 8, 98, 31, 110, 37, 104], ⟨16, true, (19007/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [22, 37, 99, 103, 88, 16], ⟨56, false, (7702/15625)⟩⟩]
def state60 : List Endpoint := [⟨56, false, (7702/15625)⟩, ⟨16, true, (19007/200000)⟩, ⟨157, true, (26439/200000)⟩, ⟨17, true, (97561/1000000)⟩, ⟨57, true, (120249/1000000)⟩, ⟨236, true, (2377/25000)⟩, ⟨689, true, (45259/250000)⟩, ⟨679, true, (57963/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨56, false, (7702/15625)⟩, ⟨16, true, (19007/200000)⟩, ⟨157, true, (26439/200000)⟩, ⟨17, true, (97561/1000000)⟩, ⟨57, true, (120249/1000000)⟩, ⟨236, true, (2377/25000)⟩, ⟨689, true, (45259/250000)⟩, ⟨679, true, (57963/250000)⟩, ⟨167, true, (198131/1000000)⟩, ⟨156, true, (234359/1000000)⟩, ⟨146, true, (261241/1000000)⟩, ⟨134, false, (682273/1000000)⟩, ⟨234, true, (280937/1000000)⟩, ⟨39, true, (99657/500000)⟩, ⟨259, true, (406951/1000000)⟩, ⟨249, true, (569359/1000000)⟩, ⟨123, true, (156703/500000)⟩, ⟨257, true, (32809/200000)⟩, ⟨246, true, (5621/40000)⟩, ⟨369, true, (39473/250000)⟩, ⟨136, true, (125469/1000000)⟩, ⟨359, true, (22119/100000)⟩, ⟨235, true, (156777/500000)⟩, ⟨25, true, (352767/1000000)⟩, ⟨135, false, (139273/200000)⟩, ⟨345, true, (60727/200000)⟩, ⟨347, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨27, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 18, 20, 22, 26, 29, 33, 34, 35, 41, 45, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [32, 47, 48, 26, 5, 18, 56], ⟨267, true, (50507/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [32, 3, 46, 48, 13, 23, 17], ⟨237, true, (291453/1000000)⟩⟩, ⟨.polynomial 76, [65, 63, 7], ⟨23, true, (7027/25000)⟩⟩, ⟨.polynomial 41, [63, 7, 50], ⟨45, true, (306249/1000000)⟩⟩, ⟨.polynomial 77, [9, 59, 24], ⟨123, true, (313549/1000000)⟩⟩, ⟨.polynomial 78, [10, 57, 24], ⟨239, true, (86493/250000)⟩⟩, ⟨.polynomial 42, [24, 61, 16], ⟨124, true, (247383/500000)⟩⟩, ⟨.polynomial 44, [63, 62, 16], ⟨125, true, (420359/1000000)⟩⟩]
def state61 : List Endpoint := [⟨125, true, (420359/1000000)⟩, ⟨124, true, (247383/500000)⟩, ⟨239, true, (86493/250000)⟩, ⟨123, true, (313549/1000000)⟩, ⟨45, true, (306249/1000000)⟩, ⟨23, true, (7027/25000)⟩, ⟨237, true, (291453/1000000)⟩, ⟨267, true, (50507/500000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 45, [63, 7, 16], ⟨127, true, (78429/200000)⟩⟩, ⟨.polynomial 46, [8, 61, 16], ⟨279, true, (212933/500000)⟩⟩, ⟨.polynomial 47, [63, 62, 16], ⟨289, true, (91759/250000)⟩⟩, ⟨.polynomial 48, [58, 56, 13], ⟨145, true, (63639/200000)⟩⟩, ⟨.polynomial 4, [74, 13, 73, 71, 12], ⟨13, true, (24843/250000)⟩⟩, ⟨.polynomial 79, [10, 31, 76, 25, 55], ⟨236, true, (9511/100000)⟩⟩, ⟨.polynomial 49, [26, 63, 9, 39, 25], ⟨235, true, (314301/1000000)⟩⟩, ⟨.polynomial 67, [72, 36, 9, 43, 54], ⟨389, true, (119211/1000000)⟩⟩]
def state62 : List Endpoint := [⟨389, true, (119211/1000000)⟩, ⟨235, true, (314301/1000000)⟩, ⟨236, true, (9511/100000)⟩, ⟨13, true, (24843/250000)⟩, ⟨145, true, (63639/200000)⟩, ⟨289, true, (91759/250000)⟩, ⟨279, true, (212933/500000)⟩, ⟨127, true, (78429/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 68, [28, 62, 31, 41, 53], ⟨349, true, (72103/250000)⟩⟩, ⟨.polynomial 81, [40, 64, 13, 34, 54], ⟨57, true, (30089/250000)⟩⟩, ⟨.polynomial 69, [10, 65, 35, 6, 55], ⟨157, true, (66153/500000)⟩⟩, ⟨.polynomial 70, [83, 46, 77, 12, 52], ⟨14, true, (112257/1000000)⟩⟩, ⟨.polynomial 12, [76, 33, 72, 82, 34, 81, 63], ⟨569, true, (221163/1000000)⟩⟩, ⟨.polynomial 71, [33, 22, 72, 84, 14, 82, 59], ⟨46, true, (21247/125000)⟩⟩, ⟨.polynomial 72, [49, 85, 76, 0, 37, 23, 58], ⟨69, true, (100989/1000000)⟩⟩, ⟨.polynomial 73, [10, 41, 24, 35, 84, 16, 65], ⟨136, true, (125617/1000000)⟩⟩]
def state63 : List Endpoint := [⟨136, true, (125617/1000000)⟩, ⟨69, true, (100989/1000000)⟩, ⟨46, true, (21247/125000)⟩, ⟨569, true, (221163/1000000)⟩, ⟨14, true, (112257/1000000)⟩, ⟨157, true, (66153/500000)⟩, ⟨57, true, (30089/250000)⟩, ⟨349, true, (72103/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 74, [85, 39, 1, 36, 37, 42, 66], ⟨369, true, (3169/20000)⟩⟩, ⟨.polynomial 15, [50, 80, 13, 11, 76, 81, 49], ⟨246, true, (140691/1000000)⟩⟩, ⟨.polynomial 75, [14, 24, 18, 52, 19, 74, 63], ⟨137, true, (54551/200000)⟩⟩, ⟨.polynomial 54, [73, 25, 41, 53, 42, 75, 64], ⟨379, true, (185401/1000000)⟩⟩, ⟨.polynomial 55, [13, 73, 20, 54, 23, 75, 52], ⟨247, true, (154859/1000000)⟩⟩, ⟨.polynomial 56, [41, 10, 22, 77, 24, 76, 40], ⟨257, true, (164659/1000000)⟩⟩, ⟨.polynomial 80, [93, 91, 16], ⟨23, true, (28111/100000)⟩⟩, ⟨.polynomial 21, [91, 13, 78], ⟨45, true, (76589/250000)⟩⟩]
def state64 : List Endpoint := [⟨45, true, (76589/250000)⟩, ⟨23, true, (28111/100000)⟩, ⟨257, true, (164659/1000000)⟩, ⟨247, true, (154859/1000000)⟩, ⟨379, true, (185401/1000000)⟩, ⟨137, true, (54551/200000)⟩, ⟨246, true, (140691/1000000)⟩, ⟨369, true, (3169/20000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨45, true, (76589/250000)⟩, ⟨23, true, (28111/100000)⟩, ⟨257, true, (164659/1000000)⟩, ⟨247, true, (154859/1000000)⟩, ⟨379, true, (185401/1000000)⟩, ⟨137, true, (54551/200000)⟩, ⟨246, true, (140691/1000000)⟩, ⟨369, true, (3169/20000)⟩, ⟨136, true, (125617/1000000)⟩, ⟨46, true, (21247/125000)⟩, ⟨569, true, (221163/1000000)⟩, ⟨14, true, (112257/1000000)⟩, ⟨157, true, (66153/500000)⟩, ⟨349, true, (72103/250000)⟩, ⟨389, true, (119211/1000000)⟩, ⟨235, true, (314301/1000000)⟩, ⟨236, true, (9511/100000)⟩, ⟨289, true, (91759/250000)⟩, ⟨279, true, (212933/500000)⟩, ⟨127, true, (78429/200000)⟩, ⟨125, true, (420359/1000000)⟩, ⟨17, true, (97561/1000000)⟩, ⟨156, true, (234359/1000000)⟩, ⟨146, true, (261241/1000000)⟩, ⟨259, true, (406951/1000000)⟩, ⟨25, true, (352767/1000000)⟩, ⟨135, false, (139273/200000)⟩, ⟨345, true, (60727/200000)⟩, ⟨347, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨27, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 21, 22, 23, 24, 35, 41, 42, 46, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 58, [16, 54, 8], ⟨123, true, (313727/1000000)⟩⟩, ⟨.polynomial 59, [17, 53, 8], ⟨239, true, (1083/3125)⟩⟩, ⟨.polynomial 60, [5, 4, 49], ⟨245, true, (206259/500000)⟩⟩, ⟨.polynomial 61, [0, 40, 35], ⟨259, false, (712977/1000000)⟩⟩, ⟨.polynomial 61, [1, 28, 36], ⟨249, true, (570469/1000000)⟩⟩, ⟨.polynomial 62, [11, 59, 28], ⟨124, true, (123733/250000)⟩⟩, ⟨.polynomial 24, [61, 58, 16], ⟨259, true, (407163/1000000)⟩⟩, ⟨.polynomial 29, [54, 52, 19], ⟨145, true, (159153/500000)⟩⟩]
def state65 : List Endpoint := [⟨145, true, (159153/500000)⟩, ⟨259, true, (407163/1000000)⟩, ⟨124, true, (123733/250000)⟩, ⟨249, true, (570469/1000000)⟩, ⟨259, false, (712977/1000000)⟩, ⟨245, true, (206259/500000)⟩, ⟨239, true, (1083/3125)⟩, ⟨123, true, (313727/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 30, [6, 51], ⟨39, true, (39947/200000)⟩⟩, ⟨.polynomial 31, [2, 50], ⟨59, true, (16567/125000)⟩⟩, ⟨.polynomial 32, [28, 41], ⟨79, true, (8867/50000)⟩⟩, ⟨.polynomial 33, [28, 51], ⟨89, true, (80263/500000)⟩⟩, ⟨.polynomial 34, [12, 44], ⟨49, true, (57947/250000)⟩⟩, ⟨.polynomial 35, [14], ⟨234, true, (28111/100000)⟩⟩, ⟨.polynomial 36, [6], ⟨134, false, (340847/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [58, 31, 75, 77, 26, 9, 66], ⟨146, true, (130677/500000)⟩⟩]
def state66 : List Endpoint := [⟨146, true, (130677/500000)⟩, ⟨134, false, (340847/500000)⟩, ⟨234, true, (28111/100000)⟩, ⟨49, true, (57947/250000)⟩, ⟨89, true, (80263/500000)⟩, ⟨79, true, (8867/50000)⟩, ⟨59, true, (16567/125000)⟩, ⟨39, true, (39947/200000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [59, 32, 76, 78, 3, 11, 29], ⟨469, true, (79153/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [60, 33, 77, 79, 38, 36, 22], ⟨167, true, (39673/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [61, 34, 78, 80, 7, 36, 22], ⟨679, true, (116199/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [62, 35, 79, 81, 7, 36, 33], ⟨689, true, (36291/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [62, 26, 29, 82, 21, 6], ⟨236, true, (95207/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,5, true⟩, [59, 68, 23, 24, 46, 21], ⟨57, true, (60327/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [60, 69, 24, 25, 42, 14], ⟨157, true, (16577/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [60, 6, 75, 29, 86, 34, 80], ⟨16, true, (95043/1000000)⟩⟩]
def state67 : List Endpoint := [⟨16, true, (95043/1000000)⟩, ⟨157, true, (16577/125000)⟩, ⟨57, true, (60327/500000)⟩, ⟨236, true, (95207/1000000)⟩, ⟨689, true, (36291/200000)⟩, ⟨679, true, (116199/500000)⟩, ⟨167, true, (39673/200000)⟩, ⟨469, true, (79153/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [20, 34, 76, 79, 65, 14], ⟨56, false, (492707/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [59, 72, 73, 53, 4, 31, 80], ⟨267, true, (50531/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [59, 3, 71, 73, 12, 41, 25], ⟨237, true, (145871/500000)⟩⟩, ⟨.polynomial 76, [89, 87, 6], ⟨23, true, (281207/1000000)⟩⟩, ⟨.polynomial 41, [87, 6, 75], ⟨45, true, (153327/500000)⟩⟩, ⟨.polynomial 77, [8, 83, 37], ⟨123, true, (9807/31250)⟩⟩, ⟨.polynomial 42, [36, 84, 14], ⟨124, true, (99009/200000)⟩⟩, ⟨.polynomial 45, [85, 5, 13], ⟨127, true, (392427/1000000)⟩⟩]
def state68 : List Endpoint := [⟨127, true, (392427/1000000)⟩, ⟨124, true, (99009/200000)⟩, ⟨123, true, (9807/31250)⟩, ⟨45, true, (153327/500000)⟩, ⟨23, true, (281207/1000000)⟩, ⟨237, true, (145871/500000)⟩, ⟨267, true, (50531/500000)⟩, ⟨56, false, (492707/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨127, true, (392427/1000000)⟩, ⟨124, true, (99009/200000)⟩, ⟨123, true, (9807/31250)⟩, ⟨45, true, (153327/500000)⟩, ⟨23, true, (281207/1000000)⟩, ⟨237, true, (145871/500000)⟩, ⟨267, true, (50531/500000)⟩, ⟨56, false, (492707/1000000)⟩, ⟨16, true, (95043/1000000)⟩, ⟨157, true, (16577/125000)⟩, ⟨689, true, (36291/200000)⟩, ⟨679, true, (116199/500000)⟩, ⟨134, false, (340847/500000)⟩, ⟨234, true, (28111/100000)⟩, ⟨39, true, (39947/200000)⟩, ⟨259, true, (407163/1000000)⟩, ⟨249, true, (570469/1000000)⟩, ⟨257, true, (164659/1000000)⟩, ⟨137, true, (54551/200000)⟩, ⟨246, true, (140691/1000000)⟩, ⟨125, true, (420359/1000000)⟩, ⟨156, true, (234359/1000000)⟩, ⟨25, true, (352767/1000000)⟩, ⟨135, false, (139273/200000)⟩, ⟨345, true, (60727/200000)⟩, ⟨347, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨27, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 17, 18, 23, 25, 27, 34, 37, 38, 52, 54, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 46, [6, 47, 11], ⟨279, true, (21323/50000)⟩⟩, ⟨.polynomial 47, [49, 48, 11], ⟨289, true, (73491/200000)⟩⟩, ⟨.polynomial 48, [44, 42, 11], ⟨145, true, (39827/125000)⟩⟩, ⟨.polynomial 4, [59, 11, 58, 56, 10], ⟨13, true, (3107/31250)⟩⟩, ⟨.polynomial 79, [8, 23, 61, 17, 41], ⟨236, true, (47613/500000)⟩⟩, ⟨.polynomial 49, [18, 49, 7, 29, 17], ⟨235, true, (157399/500000)⟩⟩, ⟨.polynomial 68, [19, 47, 22, 30, 40], ⟨349, true, (72231/250000)⟩⟩, ⟨.polynomial 81, [29, 49, 10, 24, 41], ⟨57, true, (4829/40000)⟩⟩]
def state69 : List Endpoint := [⟨57, true, (4829/40000)⟩, ⟨349, true, (72231/250000)⟩, ⟨235, true, (157399/500000)⟩, ⟨236, true, (47613/500000)⟩, ⟨13, true, (3107/31250)⟩, ⟨145, true, (39827/125000)⟩, ⟨289, true, (73491/200000)⟩, ⟨279, true, (21323/50000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 69, [28, 50, 25, 5, 42], ⟨157, true, (13269/100000)⟩⟩, ⟨.polynomial 70, [67, 35, 61, 10, 40], ⟨14, true, (56151/500000)⟩⟩, ⟨.polynomial 12, [60, 24, 57, 66, 25, 65, 48], ⟨569, true, (221299/1000000)⟩⟩, ⟨.polynomial 71, [24, 19, 57, 68, 12, 66, 46], ⟨46, true, (42511/250000)⟩⟩, ⟨.polynomial 82, [30, 69, 12, 67, 17, 20, 47], ⟨67, true, (2121/15625)⟩⟩, ⟨.polynomial 73, [9, 32, 21, 26, 68, 14, 50], ⟨136, true, (125717/1000000)⟩⟩, ⟨.polynomial 15, [38, 63, 11, 9, 60, 64, 37], ⟨246, true, (140801/1000000)⟩⟩, ⟨.polynomial 54, [56, 20, 30, 40, 31, 58, 49], ⟨379, true, (92813/500000)⟩⟩]
def state70 : List Endpoint := [⟨379, true, (92813/500000)⟩, ⟨246, true, (140801/1000000)⟩, ⟨136, true, (125717/1000000)⟩, ⟨67, true, (2121/15625)⟩, ⟨46, true, (42511/250000)⟩, ⟨569, true, (221299/1000000)⟩, ⟨14, true, (56151/500000)⟩, ⟨157, true, (13269/100000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 55, [10, 56, 36, 41, 18, 58, 39], ⟨247, true, (77481/500000)⟩⟩, ⟨.polynomial 56, [30, 8, 18, 60, 19, 59, 29], ⟨257, true, (165067/1000000)⟩⟩, ⟨.polynomial 80, [75, 73, 13], ⟨23, true, (140613/500000)⟩⟩, ⟨.polynomial 83, [76, 6, 25], ⟨27, true, (164903/500000)⟩⟩, ⟨.polynomial 21, [74, 12, 62], ⟨45, true, (12269/40000)⟩⟩, ⟨.polynomial 58, [16, 70, 7], ⟨123, true, (313943/1000000)⟩⟩, ⟨.polynomial 60, [5, 4, 64], ⟨245, true, (413029/1000000)⟩⟩, ⟨.polynomial 61, [0, 38, 52], ⟨249, true, (71399/125000)⟩⟩]
def state71 : List Endpoint := [⟨249, true, (71399/125000)⟩, ⟨245, true, (413029/1000000)⟩, ⟨123, true, (313943/1000000)⟩, ⟨45, true, (12269/40000)⟩, ⟨27, true, (164903/500000)⟩, ⟨23, true, (140613/500000)⟩, ⟨257, true, (165067/1000000)⟩, ⟨247, true, (77481/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨249, true, (71399/125000)⟩, ⟨245, true, (413029/1000000)⟩, ⟨123, true, (313943/1000000)⟩, ⟨45, true, (12269/40000)⟩, ⟨27, true, (164903/500000)⟩, ⟨23, true, (140613/500000)⟩, ⟨257, true, (165067/1000000)⟩, ⟨247, true, (77481/500000)⟩, ⟨379, true, (92813/500000)⟩, ⟨246, true, (140801/1000000)⟩, ⟨136, true, (125717/1000000)⟩, ⟨46, true, (42511/250000)⟩, ⟨569, true, (221299/1000000)⟩, ⟨14, true, (56151/500000)⟩, ⟨157, true, (13269/100000)⟩, ⟨349, true, (72231/250000)⟩, ⟨235, true, (157399/500000)⟩, ⟨236, true, (47613/500000)⟩, ⟨289, true, (73491/200000)⟩, ⟨279, true, (21323/50000)⟩, ⟨125, true, (420359/1000000)⟩, ⟨156, true, (234359/1000000)⟩, ⟨135, false, (139273/200000)⟩, ⟨345, true, (60727/200000)⟩, ⟨149, true, (1/5)⟩, ⟨358, true, (1/5)⟩, ⟨27, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 22, 23, 44, 45, 47, 48, 50, 51, 52, 53, 54, 56, 57, 58, 60, 61, 62, 63, 64, 66, 67, 69, 70, 71, 73, 74, 75, 76, 79, 81, 82] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 24, [43, 41, 12], ⟨259, true, (407299/1000000)⟩⟩, ⟨.polynomial 29, [38, 37, 15], ⟨145, true, (31869/100000)⟩⟩, ⟨.polynomial 31, [1, 34], ⟨59, true, (132581/1000000)⟩⟩, ⟨.polynomial 32, [22, 29], ⟨79, true, (177587/1000000)⟩⟩, ⟨.polynomial 34, [7, 31], ⟨49, true, (232067/1000000)⟩⟩, ⟨.polynomial 35, [10], ⟨234, true, (140613/500000)⟩⟩, ⟨.polynomial 36, [4], ⟨134, false, (68131/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [41, 24, 53, 54, 10, 8, 30], ⟨456, true, (327787/1000000)⟩⟩]
def state72 : List Endpoint := [⟨456, true, (327787/1000000)⟩, ⟨134, false, (68131/100000)⟩, ⟨234, true, (140613/500000)⟩, ⟨49, true, (232067/1000000)⟩, ⟨79, true, (177587/1000000)⟩, ⟨59, true, (132581/1000000)⟩, ⟨145, true, (31869/100000)⟩, ⟨259, true, (407299/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [42, 25, 54, 55, 3, 8, 23], ⟨469, true, (79259/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [43, 26, 55, 56, 5, 28, 17], ⟨679, true, (116357/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [43, 19, 21, 57, 15, 4], ⟨236, true, (95291/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [42, 48, 17, 18, 31, 9], ⟨157, true, (4153/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [42, 3, 53, 21, 60, 25, 57], ⟨16, true, (11881/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [42, 34, 55, 56, 7, 36, 53], ⟨346, true, (11983/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [42, 2, 50, 51, 8, 30, 16], ⟨237, true, (9123/31250)⟩⟩]
def state73 : List Endpoint := [⟨237, true, (9123/31250)⟩, ⟨346, true, (11983/40000)⟩, ⟨16, true, (11881/125000)⟩, ⟨157, true, (4153/31250)⟩, ⟨236, true, (95291/1000000)⟩, ⟨679, true, (116357/500000)⟩, ⟨469, true, (79259/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-140613/500000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-232067/1000000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-132581/1000000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-73491/200000),[])]
def factor7 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-71399/125000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-407299/1000000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-1/5),[])]
def factor11 : Polynomial := [((139273/200000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor12 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((68131/100000),[])]
def factor13 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((139273/200000),[])]
def factor14 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-1/5),[])]
def factor15 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-95291/1000000),[])]
def factor17 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((672213/1000000),[]), (1,[3, 6])]
def factor18 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-221299/1000000),[])]
def factor19 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-11881/125000),[])]
def factor20 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-125717/1000000),[])]
def factor21 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-164903/500000),[])]
def factor22 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-9123/31250),[])]
def factor23 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-11983/40000),[])]
def factor24 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-116357/500000),[])]
def factor25 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[3]), (-1,[0]), ((-21/250),[])]
def factor36 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor37 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation38
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation38
def factor38 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation39
def rel : Relation := Relation.quad (3,8,4,5) [7] false
end CoordinateRelation39
def factor39 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
namespace CoordinateRelation40
def terms : SignedPoly := earSupportTerms (1,0,2,3,4) true (7458361/4000000)
end CoordinateRelation40
def factor40 : Polynomial := [((-4733121/4000000),[5]), ((4733121/4000000),[0]), ((7458361/4000000),[2, 5]), ((-7458361/4000000),[0, 2])]
def factor41 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-140613/500000),[])]
def factor42 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((68131/100000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state73, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (140613/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((140613/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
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
  · have he := hb (⟨49, true, (232067/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((232067/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (132581/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((132581/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨289, true, (73491/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((73491/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (71399/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((71399/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (407299/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((407299/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨358, true, (1/5)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((1/5):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (60727/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((60727/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (68131/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((68131/100000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (139273/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((139273/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (1/5)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((1/5):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (95291/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((95291/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨456, true, (327787/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((327787/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (221299/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((221299/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (11881/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((11881/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (125717/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((125717/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨27, true, (164903/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((164903/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (9123/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((9123/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (11983/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((11983/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (116357/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((116357/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_bounds.overlap_rational.1
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation39.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation39.rel.index facts true).getD [] = (CoordinateRelation39.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation39.rel.terms) hs (by decide +kernel) hr
    unfold factor39
    norm_num [CoordinateRelation39.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 1 0 2 3 4 true (3049/10000) (5303/10000) (5303/10000) (7458361/4000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (1,0,2) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨12, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,3) true (5303/10000) (140613/500000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨23, true, (140613/500000)⟩) (by decide +kernel)))
      (square_floor hs (2,3,4) true (5303/10000) (140613/500000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨234, true, (140613/500000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation40.terms) hs (by decide +kernel) hr
    have hU := hb (⟨134, false, (68131/100000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((68131/100000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,4,1)) :=
      Bracket.read_sound (b := (0,4,1)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,4,1)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor40
    norm_num [CoordinateRelation40.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨234, true, (140613/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((140613/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (31869/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((31869/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((453723/1000000),(481483/1000000)), ((243731/1000000),(52571/200000)), ((30389/40000),(407779/500000)), ((116583/200000),(619777/1000000)), ((65103/100000),(336133/500000)), ((80753/100000),(83529/100000)), ((55577/200000),(415613/1000000)), ((69073/500000),(166909/500000)), ((687643/1000000),(220/251)), ((540737/1000000),(220/251)), ((941511/1000000),1), ((161047/1000000),(337397/1000000)), ((243731/1000000),(342213/1000000)), ((930663/1000000),1)]

def box0 : Box := [((9337/25000),(31657/55000)), ((36977/200000),(3879/10000)), ((6121/10000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((38327/62500),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((36977/200000),(31657/55000)), ((24521/40000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(9337/25000)⟩, ⟨0,1,false,(3879/10000)⟩, ⟨0,2,true,(6121/10000)⟩, ⟨1,1,true,(36977/200000)⟩, ⟨1,5,true,(38327/62500)⟩, ⟨2,13,true,(305919/500000)⟩, ⟨3,13,true,(24521/40000)⟩, ⟨4,12,true,(36977/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((9337/25000),(31657/55000)), ((36977/200000),(3879/10000)), ((6121/10000),(218667/250000)), ((23343/55000),(220/251)), ((74023/125000),(220/251)), ((38327/62500),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((200159/250000),1), ((134469/1000000),(31657/55000)), ((36977/200000),(117299/250000)), ((642461/1000000),1)]
def cutGroup1 : List Cut := [⟨5,11,true,(134469/1000000)⟩, ⟨6,10,true,(27617/50000)⟩, ⟨7,13,true,(642461/1000000)⟩, ⟨8,4,true,(74023/125000)⟩, ⟨8,12,false,(117299/250000)⟩, ⟨9,2,false,(218667/250000)⟩, ⟨9,10,true,(388857/500000)⟩, ⟨10,10,true,(200159/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((9337/25000),(31657/55000)), ((36977/200000),(3879/10000)), ((6121/10000),(218667/250000)), ((23343/55000),(724453/1000000)), ((74023/125000),(93689/125000)), ((38327/62500),(83529/100000)), ((31/251),(339081/500000)), ((69073/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((200159/250000),1), ((134469/1000000),(31657/55000)), ((36977/200000),(117299/250000)), ((416359/500000),1)]
def cutGroup2 : List Cut := [⟨11,4,false,(810643/1000000)⟩, ⟨12,3,false,(724453/1000000)⟩, ⟨13,4,false,(93689/125000)⟩, ⟨14,13,true,(724641/1000000)⟩, ⟨15,5,false,(83529/100000)⟩, ⟨15,13,true,(416359/500000)⟩, ⟨16,7,true,(69073/500000)⟩, ⟨17,6,false,(339081/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((9337/25000),(31657/55000)), ((36977/200000),(3879/10000)), ((6121/10000),(218667/250000)), ((23343/55000),(724453/1000000)), ((74023/125000),(93689/125000)), ((38327/62500),(83529/100000)), ((25727/125000),(546787/1000000)), ((69073/500000),(495009/1000000)), ((4579/10000),(220/251)), ((105807/250000),(220/251)), ((200159/250000),1), ((134469/1000000),(31657/55000)), ((36977/200000),(117299/250000)), ((416359/500000),1)]
def cutGroup3 : List Cut := [⟨18,7,false,(304031/500000)⟩, ⟨19,6,true,(25727/125000)⟩, ⟨20,6,false,(579503/1000000)⟩, ⟨20,7,false,(495009/1000000)⟩, ⟨21,8,true,(180313/500000)⟩, ⟨22,9,true,(105807/250000)⟩, ⟨23,6,false,(546787/1000000)⟩, ⟨24,8,true,(4579/10000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((9337/25000),(31657/55000)), ((36977/200000),(3879/10000)), ((6121/10000),(218667/250000)), ((23343/55000),(724453/1000000)), ((74023/125000),(93689/125000)), ((38327/62500),(83529/100000)), ((55577/200000),(415613/1000000)), ((69073/500000),(166909/500000)), ((687643/1000000),(220/251)), ((540737/1000000),(220/251)), ((200159/250000),1), ((5393/40000),(31657/55000)), ((36977/200000),(117299/250000)), ((416359/500000),1)]
def cutGroup4 : List Cut := [⟨25,9,true,(540737/1000000)⟩, ⟨26,6,false,(503163/1000000)⟩, ⟨26,7,false,(166909/500000)⟩, ⟨27,6,true,(44467/200000)⟩, ⟨28,6,true,(55577/200000)⟩, ⟨29,8,true,(687643/1000000)⟩, ⟨30,6,false,(415613/1000000)⟩, ⟨31,11,true,(5393/40000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((9337/25000),(251839/500000)), ((201381/1000000),(3879/10000)), ((6121/10000),(421137/500000)), ((116451/250000),(724453/1000000)), ((118751/200000),(93689/125000)), ((38327/62500),(83529/100000)), ((55577/200000),(415613/1000000)), ((69073/500000),(166909/500000)), ((687643/1000000),(220/251)), ((540737/1000000),(220/251)), ((200159/250000),1), ((5393/40000),(484701/1000000)), ((201381/1000000),(117299/250000)), ((416359/500000),1)]
def cutGroup5 : List Cut := [⟨32,2,false,(421137/500000)⟩, ⟨32,11,false,(484701/1000000)⟩, ⟨33,12,true,(201381/1000000)⟩, ⟨34,1,true,(201381/1000000)⟩, ⟨35,3,true,(11437/25000)⟩, ⟨36,3,true,(116451/250000)⟩, ⟨37,0,false,(251839/500000)⟩, ⟨37,4,true,(118751/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((453723/1000000),(481483/1000000)), ((201381/1000000),(52571/200000)), ((30389/40000),(821199/1000000)), ((116451/250000),(724453/1000000)), ((118751/200000),(93689/125000)), ((77797/125000),(83529/100000)), ((55577/200000),(415613/1000000)), ((69073/500000),(166909/500000)), ((687643/1000000),(220/251)), ((540737/1000000),(220/251)), ((200159/250000),1), ((5393/40000),(484701/1000000)), ((201381/1000000),(117299/250000)), ((416359/500000),1)]
def cutGroup6 : List Cut := [⟨38,2,true,(31379/50000)⟩, ⟨38,5,true,(77797/125000)⟩, ⟨39,2,false,(821199/1000000)⟩, ⟨40,2,true,(317303/500000)⟩, ⟨0,0,true,(453723/1000000)⟩, ⟨0,1,false,(52571/200000)⟩, ⟨0,2,true,(30389/40000)⟩, ⟨1,0,false,(481483/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((453723/1000000),(481483/1000000)), ((243731/1000000),(52571/200000)), ((30389/40000),(821199/1000000)), ((548103/1000000),(724453/1000000)), ((65103/100000),(93689/125000)), ((80753/100000),(83529/100000)), ((55577/200000),(415613/1000000)), ((69073/500000),(166909/500000)), ((687643/1000000),(220/251)), ((540737/1000000),(220/251)), ((200159/250000),1), ((161047/1000000),(484701/1000000)), ((243731/1000000),(342213/1000000)), ((416359/500000),1)]
def cutGroup7 : List Cut := [⟨1,1,true,(243731/1000000)⟩, ⟨1,5,true,(80753/100000)⟩, ⟨4,12,true,(243731/1000000)⟩, ⟨5,11,true,(161047/1000000)⟩, ⟨41,3,true,(243499/500000)⟩, ⟨8,4,true,(65103/100000)⟩, ⟨8,12,false,(342213/1000000)⟩, ⟨9,3,true,(548103/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨9,10,true,(941511/1000000)⟩, ⟨9,11,false,(337397/1000000)⟩, ⟨11,2,false,(407779/500000)⟩, ⟨11,3,true,(116583/200000)⟩, ⟨11,4,false,(336133/500000)⟩, ⟨12,3,false,(130553/200000)⟩, ⟨42,3,false,(619777/1000000)⟩, ⟨14,13,true,(930663/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state73, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state73, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor15.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor15 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hEHQ hACP hBHP hBPS hCFQ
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
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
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
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  exact coordinate_false p hs hstate73

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmmmpm
