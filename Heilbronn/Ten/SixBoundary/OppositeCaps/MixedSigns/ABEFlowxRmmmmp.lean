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

/-! The scalar contradiction of the AB/EF route rmmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rmmmmp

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

def facts : List SFact := [Bracket.fact (2,9,7) false, Bracket.fact (2,5,7) false, Bracket.fact (7,9,0) true, Bracket.fact (5,6,2) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (6,8,0) true, Bracket.fact (4,6,1) false, Bracket.fact (4,6,0) false, Bracket.fact (4,6,9) false, Bracket.fact (7,2,1) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (5,6,3) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (4,6,1) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (5,6,3) true) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨2, .central false, .hull 3, .hull 6, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central false, .hull 3, false, false⟩, ⟨0, .hull 4, .central false, .hull 2, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (6,8,0) true) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨0, .hull 3, .central false, .hull 2, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 2, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩]) ht8 (by rfl)
  let tb20 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,2) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,2) false) :: tb16
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht16 (by rfl)
  have hf20 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb21 := (Bracket.fact (2,5,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (2,9,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 9) (W 0) := ⟨Bracket.read_sound (b := (2,9,6)) (sg := true) ht21 (by decide), Bracket.read_sound (b := (9,0,6)) (sg := true) ht21 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht21 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 9) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 6) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.abs_small
      rw [sarea_cycle (V 0) (V 1) (V 6)] at hc
      exact hcap.not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,7)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (2,9,7) false
    exact h
  let tb22 := (Bracket.fact (2,9,7) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (279/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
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
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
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
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,6,9⟩
def clause : Clause := [[(1,[23, 69]), (-1,[26, 39]), (-1,[29, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(-1,[35, 16]), (1,[13, 56]), (-1,[36, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (1,[124, 137]), (-1,[127, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 3 2 5 1 6
def clause : Clause := [[(-1,[125, 36]), (1,[156, 23]), (-1,[126, 35]), (-1,[256, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 3 2 1 6 9
def clause : Clause := [[(-1,[126, 39]), (1,[169, 23]), (-1,[269, 13]), (-1,[129, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (-1,[147, 235]), (-1,[127, 345]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 1 0 2 3 6
def clause : Clause := [[(1,[23, 146]), (-1,[236, 14]), (-1,[36, 124]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 5 7 0 2 3 9
def clause : Clause := [[(-1,[23, 579]), (1,[239, 57]), (-1,[39, 257]), (-1,[29, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 1 7 0 2 3 6
def clause : Clause := [[(1,[23, 167]), (-1,[236, 17]), (-1,[36, 127]), (-1,[26, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def terms : SignedPoly := [(1,[(2,3,4)]),(-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := [((249/1000),[]), (-1,[(2,3,8)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := earSupportTerms (4,2,0,9,5) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨2,0,3,5,6⟩
def clause : Clause := [[(-1,[23, 256]), (1,[25, 236]), (-1,[26, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨2,0,3,5,9⟩
def clause : Clause := [[(-1,[23, 259]), (1,[25, 239]), (-1,[29, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 0 6 2 3 5 1
def clause : Clause := [[(-1,[235, 16]), (-1,[135, 26]), (-1,[125, 36]), (1,[123, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 0 6 2 3 1 9
def clause : Clause := [[(1,[123, 69]), (-1,[139, 26]), (-1,[129, 36]), (-1,[239, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 0 9 2 3 5 1
def clause : Clause := [[(-1,[235, 19]), (-1,[135, 29]), (1,[125, 39]), (-1,[123, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (1,[136, 25]), (-1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [[(-1,[134, 269]), (-1,[149, 236]), (1,[139, 246]), (-1,[349, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 5 7 2 3 1 9
def clause : Clause := [[(-1,[123, 579]), (-1,[139, 257]), (-1,[129, 357]), (1,[239, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,2,3,6)
def clause : Clause := [[(1,[23]), (-1,[36]), (-1,[26]), (-1,[236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.quad (4,5,9,1) [7] false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (4,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (3,5,9,6,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def terms : SignedPoly := earSupportTerms (3,2,0,9,5) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨1,0,4,6,9⟩
def clause : Clause := [[(1,[14, 169]), (-1,[16, 149]), (-1,[19, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 0 9 2 3 4 1
def clause : Clause := [[(-1,[234, 19]), (-1,[134, 29]), (1,[124, 39]), (-1,[123, 49])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [[(1,[23]), (1,[35]), (-1,[25]), (-1,[235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,3,4,8)
def clause : Clause := [[(-1,[234]), (1,[248]), (1,[238]), (-1,[348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.supportPent (2,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 0 6 2 3 1 7
def clause : Clause := [[(1,[123, 67]), (-1,[137, 26]), (-1,[127, 36]), (-1,[237, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [[(-1,[26]), (-1,[67]), (1,[27]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C69

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    signed_clause hs C26.terms (by simpa [C26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.1) (by decide +kernel),
    signed_clause hs C27.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 1) (by decide) hO
      change sarea (W 2) (W 3) (W 8) < 249/1000 at hcap
      norm_num [C27.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C28.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C28.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 4 2 0 9 5 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,2,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,2,0) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,0,9) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel),
    support_pent_clause p.domain hs (4,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,5,9,6,2) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 3 2 0 9 5 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,2,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,0,9) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    signed_clause hs C69.terms (by
      have h := p.upper_area.1
      norm_num [C69.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 56, 53], ⟨236, false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [13, 57, 40], ⟨56, false, (63/125)⟩⟩, ⟨.polynomial 2, [5, 38, 34], ⟨169, false, (194791/500000)⟩⟩, ⟨.polynomial 3, [3, 25, 23], ⟨157, false, (194791/500000)⟩⟩, ⟨.polynomial 4, [62, 53, 59, 58, 16], ⟨39, true, (3269/15625)⟩⟩, ⟨.polynomial 5, [61, 0, 60, 58, 19], ⟨69, true, (104761/1000000)⟩⟩, ⟨.polynomial 6, [60, 54, 59, 56, 4], ⟨13, true, (3819/40000)⟩⟩, ⟨.polynomial 7, [51, 27, 42, 37, 12], ⟨137, true, (164701/1000000)⟩⟩]
def state0 : List Endpoint := [⟨137, true, (164701/1000000)⟩, ⟨13, true, (3819/40000)⟩, ⟨69, true, (104761/1000000)⟩, ⟨39, true, (3269/15625)⟩, ⟨157, false, (194791/500000)⟩, ⟨169, false, (194791/500000)⟩, ⟨56, false, (63/125)⟩, ⟨236, false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [52, 26, 42, 35, 12], ⟨139, true, (85997/500000)⟩⟩, ⟨.polynomial 9, [50, 27, 43, 32, 13], ⟨149, true, (17471/125000)⟩⟩, ⟨.polynomial 10, [50, 63, 46, 64, 49, 3, 24], ⟨156, true, (6857/40000)⟩⟩, ⟨.polynomial 11, [47, 6, 43, 4, 45, 64, 25], ⟨169, true, (125247/1000000)⟩⟩, ⟨.polynomial 12, [53, 37, 32, 57, 47, 43, 14], ⟨247, true, (113949/1000000)⟩⟩, ⟨.polynomial 13, [56, 65, 66, 54, 69, 43, 27], ⟨146, true, (101049/500000)⟩⟩, ⟨.polynomial 14, [59, 34, 39, 55, 52, 44, 14], ⟨237, true, (18223/100000)⟩⟩, ⟨.polynomial 15, [41, 35, 32, 45, 40, 1, 15], ⟨367, true, (146309/1000000)⟩⟩]
def state1 : List Endpoint := [⟨367, true, (146309/1000000)⟩, ⟨237, true, (18223/100000)⟩, ⟨146, true, (101049/500000)⟩, ⟨247, true, (113949/1000000)⟩, ⟨169, true, (125247/1000000)⟩, ⟨156, true, (6857/40000)⟩, ⟨149, true, (17471/125000)⟩, ⟨139, true, (85997/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [74, 31, 11, 54, 71, 41, 23], ⟨57, true, (94757/1000000)⟩⟩, ⟨.polynomial 17, [58, 32, 7, 55, 51, 39, 13], ⟨249, true, (201283/1000000)⟩⟩, ⟨.polynomial 18, [61, 65, 71, 53, 74, 10, 32], ⟨167, true, (28791/250000)⟩⟩, ⟨.polynomial 19, [75, 13, 51], ⟨29, true, (290761/1000000)⟩⟩, ⟨.polynomial 20, [5, 58, 45], ⟨235, true, (36823/100000)⟩⟩, ⟨.polynomial 21, [8, 59, 43], ⟨245, true, (299949/1000000)⟩⟩, ⟨.polynomial 22, [61, 58, 11], ⟨125, true, (14297/40000)⟩⟩, ⟨.polynomial 23, [59, 56, 4], ⟨127, true, (75291/250000)⟩⟩]
def state2 : List Endpoint := [⟨127, true, (75291/250000)⟩, ⟨125, true, (14297/40000)⟩, ⟨245, true, (299949/1000000)⟩, ⟨235, true, (36823/100000)⟩, ⟨29, true, (290761/1000000)⟩, ⟨167, true, (28791/250000)⟩, ⟨249, true, (201283/1000000)⟩, ⟨57, true, (94757/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [60, 56, 12], ⟨129, true, (311247/1000000)⟩⟩, ⟨.polynomial 25, [50, 9, 42], ⟨356, true, (332309/1000000)⟩⟩, ⟨.polynomial 26, [84], ⟨234, true, (279/1000)⟩⟩, ⟨.polynomial 27, [], ⟨238, false, (249/1000)⟩⟩, ⟨.polynomial 28, [], ⟨459, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,9, true⟩, [43, 72, 82, 85, 9, 24], ⟨69, true, (26821/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,4, true⟩, [44, 73, 83, 86, 43, 3], ⟨246, false, (334013/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,5, true⟩, [45, 74, 84, 87, 42, 40], ⟨356, false, (132383/200000)⟩⟩]
def state3 : List Endpoint := [⟨356, false, (132383/200000)⟩, ⟨246, false, (334013/1000000)⟩, ⟨69, true, (26821/250000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨356, true, (332309/1000000)⟩, ⟨129, true, (311247/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [46, 75, 85, 88, 84, 73, 62], ⟨146, true, (23523/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [47, 76, 86, 89, 83, 10, 60], ⟨156, true, (44171/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [48, 77, 87, 90, 81, 10, 26], ⟨167, true, (153053/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [49, 78, 88, 91, 81, 10, 26], ⟨169, true, (156781/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [46, 58, 19, 87, 94, 9, 15], ⟨237, true, (145513/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [46, 62, 75, 0, 14, 64], ⟨157, true, (96563/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,5, false⟩, [41, 2, 70, 74, 50, 88, 87], ⟨56, false, (436973/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [42, 3, 71, 75, 80, 21], ⟨246, true, (50549/500000)⟩⟩]
def state4 : List Endpoint := [⟨246, true, (50549/500000)⟩, ⟨56, false, (436973/1000000)⟩, ⟨157, true, (96563/1000000)⟩, ⟨237, true, (145513/500000)⟩, ⟨169, true, (156781/1000000)⟩, ⟨167, true, (153053/1000000)⟩, ⟨156, true, (44171/200000)⟩, ⟨146, true, (23523/100000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨246, true, (50549/500000)⟩, ⟨56, false, (436973/1000000)⟩, ⟨157, true, (96563/1000000)⟩, ⟨169, true, (156781/1000000)⟩, ⟨167, true, (153053/1000000)⟩, ⟨156, true, (44171/200000)⟩, ⟨146, true, (23523/100000)⟩, ⟨356, false, (132383/200000)⟩, ⟨246, false, (334013/1000000)⟩, ⟨69, true, (26821/250000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨356, true, (332309/1000000)⟩, ⟨245, true, (299949/1000000)⟩, ⟨235, true, (36823/100000)⟩, ⟨367, true, (146309/1000000)⟩, ⟨149, true, (17471/125000)⟩, ⟨13, true, (3819/40000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 24, 30, 33, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 52, 54, 55, 56, 58, 59, 60, 61, 62, 64, 65, 67, 68, 69, 70, 71, 72, 73, 76, 77, 78, 79, 82, 84, 86, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [24, 3, 47, 49, 12, 45, 43], ⟨346, true, (242419/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [25, 4, 48, 50, 52, 3, 34], ⟨567, true, (3743/40000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [9, 0, 18, 43, 20, 60, 58], ⟨17, true, (93349/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [24, 5, 40, 42, 15, 18, 57], ⟨237, true, (293417/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [25, 6, 41, 43, 3, 17, 44], ⟨367, true, (156733/1000000)⟩⟩, ⟨.polynomial 29, [19, 15], ⟨249, true, (16223/62500)⟩⟩, ⟨.polynomial 30, [69, 15, 53], ⟨29, true, (73321/250000)⟩⟩, ⟨.polynomial 31, [3, 58, 48], ⟨235, true, (479417/1000000)⟩⟩]
def state5 : List Endpoint := [⟨235, true, (479417/1000000)⟩, ⟨29, true, (73321/250000)⟩, ⟨249, true, (16223/62500)⟩, ⟨367, true, (156733/1000000)⟩, ⟨237, true, (293417/1000000)⟩, ⟨17, true, (93349/1000000)⟩, ⟨567, true, (3743/40000)⟩, ⟨346, true, (242419/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 32, [8, 57, 14], ⟨124, true, (26833/62500)⟩⟩, ⟨.polynomial 33, [61, 58, 14], ⟨125, true, (81371/200000)⟩⟩, ⟨.polynomial 34, [59, 58, 14], ⟨127, true, (339053/1000000)⟩⟩, ⟨.polynomial 2, [60, 58, 14], ⟨129, true, (342781/1000000)⟩⟩, ⟨.polynomial 35, [53, 7, 10], ⟨356, true, (85827/250000)⟩⟩, ⟨.polynomial 3, [52, 50, 15], ⟨145, true, (282563/1000000)⟩⟩, ⟨.polynomial 6, [76, 70, 75, 72, 15], ⟨13, true, (2753/25000)⟩⟩, ⟨.polynomial 36, [80, 67, 78, 7, 46], ⟨236, true, (102221/1000000)⟩⟩]
def state6 : List Endpoint := [⟨236, true, (102221/1000000)⟩, ⟨13, true, (2753/25000)⟩, ⟨145, true, (282563/1000000)⟩, ⟨356, true, (85827/250000)⟩, ⟨129, true, (342781/1000000)⟩, ⟨127, true, (339053/1000000)⟩, ⟨125, true, (81371/200000)⟩, ⟨124, true, (26833/62500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 37, [81, 66, 9, 8, 47], ⟨239, true, (12069/50000)⟩⟩, ⟨.polynomial 38, [8, 64, 11, 66, 41], ⟨246, true, (27827/250000)⟩⟩, ⟨.polynomial 7, [72, 55, 7, 63, 44], ⟨137, true, (9689/50000)⟩⟩, ⟨.polynomial 39, [73, 36, 7, 64, 45], ⟨139, true, (26309/125000)⟩⟩, ⟨.polynomial 9, [11, 55, 8, 6, 45], ⟨149, true, (162969/1000000)⟩⟩, ⟨.polynomial 40, [13, 77, 63, 84, 11, 82, 50], ⟨56, true, (184691/1000000)⟩⟩, ⟨.polynomial 41, [2, 85, 10, 83, 5, 78, 51], ⟨69, true, (27993/250000)⟩⟩, ⟨.polynomial 42, [15, 78, 65, 16, 77, 80, 48], ⟨39, true, (232337/1000000)⟩⟩]
def state7 : List Endpoint := [⟨39, true, (232337/1000000)⟩, ⟨69, true, (27993/250000)⟩, ⟨56, true, (184691/1000000)⟩, ⟨149, true, (162969/1000000)⟩, ⟨139, true, (26309/125000)⟩, ⟨137, true, (9689/50000)⟩, ⟨246, true, (27827/250000)⟩, ⟨239, true, (12069/50000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 43, [9, 76, 80, 16, 85, 14, 55], ⟨136, true, (16787/125000)⟩⟩, ⟨.polynomial 44, [70, 72, 4, 9, 68, 74, 33], ⟨139, true, (216177/1000000)⟩⟩, ⟨.polynomial 12, [17, 67, 63, 18, 15, 72, 49], ⟨247, true, (144197/1000000)⟩⟩, ⟨.polynomial 15, [14, 64, 25, 72, 68, 33, 48], ⟨367, true, (162477/1000000)⟩⟩, ⟨.polynomial 16, [93, 61, 4, 79, 21, 69, 56], ⟨57, true, (99377/1000000)⟩⟩, ⟨.polynomial 45, [83, 62, 3, 80, 17, 70, 57], ⟨157, true, (51747/500000)⟩⟩, ⟨.polynomial 46, [93, 91, 14], ⟨23, true, (288221/1000000)⟩⟩, ⟨.polynomial 47, [94, 9, 83], ⟨25, true, (370691/1000000)⟩⟩]
def state8 : List Endpoint := [⟨25, true, (370691/1000000)⟩, ⟨23, true, (288221/1000000)⟩, ⟨157, true, (51747/500000)⟩, ⟨57, true, (99377/1000000)⟩, ⟨367, true, (162477/1000000)⟩, ⟨247, true, (144197/1000000)⟩, ⟨139, true, (216177/1000000)⟩, ⟨136, true, (16787/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 19, [95, 9, 79], ⟨29, true, (74493/250000)⟩⟩, ⟨.polynomial 48, [92, 4, 72], ⟨45, true, (285377/1000000)⟩⟩, ⟨.polynomial 49, [18, 83, 9], ⟨123, true, (329517/1000000)⟩⟩, ⟨.polynomial 21, [8, 86, 74], ⟨245, true, (330197/1000000)⟩⟩, ⟨.polynomial 50, [18, 85, 42], ⟨124, true, (219769/500000)⟩⟩, ⟨.polynomial 51, [47], ⟨149, true, (1/5)⟩⟩, ⟨.polynomial 52, [4, 48], ⟨49, true, (43183/200000)⟩⟩, ⟨.polynomial 53, [31, 59], ⟨356, true, (22717/62500)⟩⟩]
def state9 : List Endpoint := [⟨356, true, (22717/62500)⟩, ⟨49, true, (43183/200000)⟩, ⟨149, true, (1/5)⟩, ⟨124, true, (219769/500000)⟩, ⟨245, true, (330197/1000000)⟩, ⟨123, true, (329517/1000000)⟩, ⟨45, true, (285377/1000000)⟩, ⟨29, true, (74493/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨356, true, (22717/62500)⟩, ⟨49, true, (43183/200000)⟩, ⟨149, true, (1/5)⟩, ⟨124, true, (219769/500000)⟩, ⟨245, true, (330197/1000000)⟩, ⟨123, true, (329517/1000000)⟩, ⟨29, true, (74493/250000)⟩, ⟨25, true, (370691/1000000)⟩, ⟨23, true, (288221/1000000)⟩, ⟨157, true, (51747/500000)⟩, ⟨367, true, (162477/1000000)⟩, ⟨139, true, (216177/1000000)⟩, ⟨136, true, (16787/125000)⟩, ⟨39, true, (232337/1000000)⟩, ⟨56, true, (184691/1000000)⟩, ⟨137, true, (9689/50000)⟩, ⟨236, true, (102221/1000000)⟩, ⟨13, true, (2753/25000)⟩, ⟨129, true, (342781/1000000)⟩, ⟨127, true, (339053/1000000)⟩, ⟨125, true, (81371/200000)⟩, ⟨235, true, (479417/1000000)⟩, ⟨249, true, (16223/62500)⟩, ⟨17, true, (93349/1000000)⟩, ⟨56, false, (436973/1000000)⟩, ⟨356, false, (132383/200000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 14, 15, 16, 18, 21, 24, 25, 28, 29, 30, 32, 34, 37, 41, 47, 50, 51, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 103, 104] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 26, [8], ⟨234, true, (288221/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,9, true⟩, [41, 17, 67, 68, 7, 14], ⟨69, true, (113793/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [42, 18, 68, 69, 67, 5, 54], ⟨146, true, (9539/40000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [43, 19, 69, 70, 66, 23, 52], ⟨156, true, (115731/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [44, 20, 70, 71, 27, 23, 19], ⟨167, true, (83811/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [45, 21, 71, 72, 65, 23, 16], ⟨169, true, (173029/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,3, false⟩, [45, 64, 20, 73, 14, 27], ⟨236, true, (12933/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [40, 1, 61, 63, 10, 29], ⟨246, true, (56479/500000)⟩⟩]
def state10 : List Endpoint := [⟨246, true, (56479/500000)⟩, ⟨236, true, (12933/125000)⟩, ⟨169, true, (173029/1000000)⟩, ⟨167, true, (83811/500000)⟩, ⟨156, true, (115731/500000)⟩, ⟨146, true, (9539/40000)⟩, ⟨69, true, (113793/1000000)⟩, ⟨234, true, (288221/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [41, 2, 62, 64, 7, 60, 58], ⟨346, true, (248187/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [42, 3, 63, 65, 66, 18, 50], ⟨567, true, (18939/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [35, 0, 20, 58, 27, 73, 71], ⟨17, true, (95449/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [41, 20, 56, 58, 10, 32, 16], ⟨237, true, (162893/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [42, 21, 57, 59, 3, 12, 24], ⟨367, true, (191803/1000000)⟩⟩, ⟨.polynomial 54, [34, 44], ⟨239, true, (142121/500000)⟩⟩, ⟨.polynomial 29, [18, 40], ⟨249, true, (17859/62500)⟩⟩, ⟨.polynomial 0, [82, 81, 8], ⟨23, true, (36183/125000)⟩⟩]
def state11 : List Endpoint := [⟨23, true, (36183/125000)⟩, ⟨249, true, (17859/62500)⟩, ⟨239, true, (142121/500000)⟩, ⟨367, true, (191803/1000000)⟩, ⟨237, true, (162893/500000)⟩, ⟨17, true, (95449/1000000)⟩, ⟨567, true, (18939/200000)⟩, ⟨346, true, (248187/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 30, [83, 14, 70], ⟨29, true, (299793/1000000)⟩⟩, ⟨.polynomial 31, [5, 74, 65], ⟨235, true, (255893/500000)⟩⟩, ⟨.polynomial 55, [11, 74, 30], ⟨123, true, (8269/25000)⟩⟩, ⟨.polynomial 32, [11, 75, 16], ⟨124, true, (444433/1000000)⟩⟩, ⟨.polynomial 33, [78, 76, 16], ⟨125, true, (208731/500000)⟩⟩, ⟨.polynomial 34, [77, 76, 16], ⟨127, true, (176811/500000)⟩⟩, ⟨.polynomial 2, [78, 76, 16], ⟨129, true, (359029/1000000)⟩⟩, ⟨.polynomial 36, [7, 81, 90, 5, 62], ⟨236, true, (53997/500000)⟩⟩]
def state12 : List Endpoint := [⟨236, true, (53997/500000)⟩, ⟨129, true, (359029/1000000)⟩, ⟨127, true, (176811/500000)⟩, ⟨125, true, (208731/500000)⟩, ⟨124, true, (444433/1000000)⟩, ⟨123, true, (8269/25000)⟩, ⟨235, true, (255893/500000)⟩, ⟨29, true, (299793/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 38, [4, 78, 9, 80, 57], ⟨246, true, (58989/500000)⟩⟩, ⟨.polynomial 56, [86, 27, 85, 22, 53], ⟨14, true, (104671/1000000)⟩⟩, ⟨.polynomial 7, [7, 71, 4, 78, 60], ⟨137, true, (103163/500000)⟩⟩, ⟨.polynomial 39, [8, 29, 4, 79, 61], ⟨139, true, (249323/1000000)⟩⟩, ⟨.polynomial 40, [10, 89, 77, 95, 7, 94, 65], ⟨56, true, (95373/500000)⟩⟩, ⟨.polynomial 41, [1, 96, 6, 95, 15, 90, 66], ⟨69, true, (7861/62500)⟩⟩, ⟨.polynomial 57, [29, 90, 82, 13, 11, 31, 64], ⟨39, true, (257227/1000000)⟩⟩, ⟨.polynomial 43, [48, 89, 92, 13, 97, 10, 70], ⟨136, true, (17511/125000)⟩⟩]
def state13 : List Endpoint := [⟨136, true, (17511/125000)⟩, ⟨39, true, (257227/1000000)⟩, ⟨69, true, (7861/62500)⟩, ⟨56, true, (95373/500000)⟩, ⟨139, true, (249323/1000000)⟩, ⟨137, true, (103163/500000)⟩, ⟨14, true, (104671/1000000)⟩, ⟨246, true, (58989/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨136, true, (17511/125000)⟩, ⟨39, true, (257227/1000000)⟩, ⟨69, true, (7861/62500)⟩, ⟨56, true, (95373/500000)⟩, ⟨139, true, (249323/1000000)⟩, ⟨137, true, (103163/500000)⟩, ⟨14, true, (104671/1000000)⟩, ⟨246, true, (58989/500000)⟩, ⟨236, true, (53997/500000)⟩, ⟨129, true, (359029/1000000)⟩, ⟨127, true, (176811/500000)⟩, ⟨125, true, (208731/500000)⟩, ⟨124, true, (444433/1000000)⟩, ⟨123, true, (8269/25000)⟩, ⟨235, true, (255893/500000)⟩, ⟨29, true, (299793/1000000)⟩, ⟨23, true, (36183/125000)⟩, ⟨249, true, (17859/62500)⟩, ⟨367, true, (191803/1000000)⟩, ⟨17, true, (95449/1000000)⟩, ⟨146, true, (9539/40000)⟩, ⟨149, true, (1/5)⟩, ⟨25, true, (370691/1000000)⟩, ⟨13, true, (2753/25000)⟩, ⟨56, false, (436973/1000000)⟩, ⟨356, false, (132383/200000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 29, 34, 39, 49, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 12, [12, 48, 45, 14, 10, 53, 32], ⟨247, true, (151287/1000000)⟩⟩, ⟨.polynomial 16, [17, 42, 2, 58, 16, 49, 37], ⟨57, true, (104547/1000000)⟩⟩, ⟨.polynomial 45, [15, 43, 6, 59, 11, 50, 38], ⟨157, true, (115987/1000000)⟩⟩, ⟨.polynomial 58, [43, 25, 17], ⟨35, true, (44907/100000)⟩⟩, ⟨.polynomial 46, [70, 69, 12], ⟨23, true, (146997/500000)⟩⟩, ⟨.polynomial 47, [71, 8, 63], ⟨25, true, (188373/500000)⟩⟩, ⟨.polynomial 19, [72, 8, 60], ⟨29, true, (9743/31250)⟩⟩, ⟨.polynomial 48, [71, 5, 54], ⟨45, true, (290547/1000000)⟩⟩]
def state14 : List Endpoint := [⟨45, true, (290547/1000000)⟩, ⟨29, true, (9743/31250)⟩, ⟨25, true, (188373/500000)⟩, ⟨23, true, (146997/500000)⟩, ⟨35, true, (44907/100000)⟩, ⟨157, true, (115987/1000000)⟩, ⟨57, true, (104547/1000000)⟩, ⟨247, true, (151287/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 49, [16, 64, 8], ⟨123, true, (170541/500000)⟩⟩, ⟨.polynomial 21, [8, 66, 56], ⟨245, true, (337287/1000000)⟩⟩, ⟨.polynomial 50, [17, 66, 30], ⟨124, true, (449453/1000000)⟩⟩, ⟨.polynomial 52, [3, 37], ⟨49, true, (219827/1000000)⟩⟩, ⟨.polynomial 53, [26, 41], ⟨356, true, (388013/1000000)⟩⟩, ⟨.polynomial 26, [8], ⟨234, true, (146997/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [54, 22, 79, 80, 20, 3, 66], ⟨146, true, (49453/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [55, 23, 80, 81, 78, 26, 64], ⟨156, true, (116869/500000)⟩⟩]
def state15 : List Endpoint := [⟨156, true, (116869/500000)⟩, ⟨146, true, (49453/200000)⟩, ⟨234, true, (146997/500000)⟩, ⟨356, true, (388013/1000000)⟩, ⟨49, true, (219827/1000000)⟩, ⟨124, true, (449453/1000000)⟩, ⟨245, true, (337287/1000000)⟩, ⟨123, true, (170541/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [56, 24, 81, 82, 35, 26, 21], ⟨167, true, (174639/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [57, 25, 82, 83, 77, 26, 21], ⟨169, true, (183627/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,3, false⟩, [57, 76, 21, 84, 13, 32], ⟨236, true, (21721/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [52, 1, 73, 75, 8, 36], ⟨246, true, (118789/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [53, 2, 74, 76, 6, 72, 70], ⟨346, true, (252153/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [54, 3, 75, 77, 78, 18, 62], ⟨567, true, (48357/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [47, 0, 40, 70, 45, 85, 83], ⟨17, true, (95501/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [53, 20, 68, 70, 9, 37, 14], ⟨237, true, (42099/125000)⟩⟩]
def state16 : List Endpoint := [⟨237, true, (42099/125000)⟩, ⟨17, true, (95501/1000000)⟩, ⟨567, true, (48357/500000)⟩, ⟨346, true, (252153/1000000)⟩, ⟨246, true, (118789/1000000)⟩, ⟨236, true, (21721/200000)⟩, ⟨169, true, (183627/1000000)⟩, ⟨167, true, (174639/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [54, 21, 69, 71, 3, 11, 24], ⟨367, true, (202729/1000000)⟩⟩, ⟨.polynomial 54, [39, 56], ⟨239, true, (303433/1000000)⟩⟩, ⟨.polynomial 29, [16, 52], ⟨249, true, (7297/25000)⟩⟩, ⟨.polynomial 0, [93, 92, 8], ⟨23, true, (58921/200000)⟩⟩, ⟨.polynomial 31, [4, 85, 76], ⟨235, true, (65349/125000)⟩⟩, ⟨.polynomial 55, [10, 85, 29], ⟨123, true, (341693/1000000)⟩⟩, ⟨.polynomial 32, [10, 86, 15], ⟨124, true, (229527/500000)⟩⟩, ⟨.polynomial 33, [89, 87, 15], ⟨125, true, (209869/500000)⟩⟩]
def state17 : List Endpoint := [⟨125, true, (209869/500000)⟩, ⟨124, true, (229527/500000)⟩, ⟨123, true, (341693/1000000)⟩, ⟨235, true, (65349/125000)⟩, ⟨23, true, (58921/200000)⟩, ⟨249, true, (7297/25000)⟩, ⟨239, true, (303433/1000000)⟩, ⟨367, true, (202729/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨125, true, (209869/500000)⟩, ⟨124, true, (229527/500000)⟩, ⟨123, true, (341693/1000000)⟩, ⟨235, true, (65349/125000)⟩, ⟨23, true, (58921/200000)⟩, ⟨249, true, (7297/25000)⟩, ⟨239, true, (303433/1000000)⟩, ⟨367, true, (202729/1000000)⟩, ⟨17, true, (95501/1000000)⟩, ⟨169, true, (183627/1000000)⟩, ⟨167, true, (174639/1000000)⟩, ⟨146, true, (49453/200000)⟩, ⟨234, true, (146997/500000)⟩, ⟨49, true, (219827/1000000)⟩, ⟨29, true, (9743/31250)⟩, ⟨25, true, (188373/500000)⟩, ⟨35, true, (44907/100000)⟩, ⟨149, true, (1/5)⟩, ⟨56, false, (436973/1000000)⟩, ⟨356, false, (132383/200000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 9, 14, 15, 17, 18, 20, 25, 26, 28, 53, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 34, [50, 49, 10], ⟨127, true, (360639/1000000)⟩⟩, ⟨.polynomial 2, [51, 49, 10], ⟨129, true, (369627/1000000)⟩⟩, ⟨.polynomial 6, [18, 57, 61, 59, 20], ⟨13, true, (115367/1000000)⟩⟩, ⟨.polynomial 36, [7, 55, 63, 6, 36], ⟨236, true, (11017/100000)⟩⟩, ⟨.polynomial 38, [5, 52, 9, 54, 31], ⟨246, true, (30333/250000)⟩⟩, ⟨.polynomial 56, [60, 22, 59, 16, 27], ⟨14, true, (106769/1000000)⟩⟩, ⟨.polynomial 7, [8, 45, 5, 52, 34], ⟨137, true, (52721/250000)⟩⟩, ⟨.polynomial 39, [9, 24, 5, 53, 35], ⟨139, true, (256949/1000000)⟩⟩]
def state18 : List Endpoint := [⟨139, true, (256949/1000000)⟩, ⟨137, true, (52721/250000)⟩, ⟨14, true, (106769/1000000)⟩, ⟨246, true, (30333/250000)⟩, ⟨236, true, (11017/100000)⟩, ⟨13, true, (115367/1000000)⟩, ⟨129, true, (369627/1000000)⟩, ⟨127, true, (360639/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 40, [11, 63, 51, 68, 8, 67, 39], ⟨56, true, (96309/500000)⟩⟩, ⟨.polynomial 41, [1, 69, 7, 68, 15, 64, 40], ⟨69, true, (16381/125000)⟩⟩, ⟨.polynomial 57, [22, 64, 56, 24, 12, 23, 38], ⟨39, true, (13393/50000)⟩⟩, ⟨.polynomial 43, [8, 63, 66, 14, 70, 11, 44], ⟨136, true, (71293/500000)⟩⟩, ⟨.polynomial 12, [13, 54, 51, 15, 11, 59, 38], ⟨247, true, (30999/200000)⟩⟩, ⟨.polynomial 16, [17, 48, 2, 64, 27, 55, 43], ⟨57, true, (4319/40000)⟩⟩, ⟨.polynomial 45, [16, 49, 6, 65, 12, 56, 44], ⟨157, true, (29897/250000)⟩⟩, ⟨.polynomial 58, [49, 30, 18], ⟨35, true, (466131/1000000)⟩⟩]
def state19 : List Endpoint := [⟨35, true, (466131/1000000)⟩, ⟨157, true, (29897/250000)⟩, ⟨57, true, (4319/40000)⟩, ⟨247, true, (30999/200000)⟩, ⟨136, true, (71293/500000)⟩, ⟨39, true, (13393/50000)⟩, ⟨69, true, (16381/125000)⟩, ⟨56, true, (96309/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 46, [76, 75, 12], ⟨23, true, (29617/100000)⟩⟩, ⟨.polynomial 47, [77, 8, 69], ⟨25, true, (189309/500000)⟩⟩, ⟨.polynomial 19, [78, 8, 66], ⟨29, true, (39631/125000)⟩⟩, ⟨.polynomial 48, [77, 5, 60], ⟨45, true, (11759/40000)⟩⟩, ⟨.polynomial 49, [16, 70, 8], ⟨123, true, (86439/250000)⟩⟩, ⟨.polynomial 21, [8, 72, 62], ⟨245, true, (68199/200000)⟩⟩, ⟨.polynomial 50, [17, 72, 33], ⟨124, true, (461597/1000000)⟩⟩, ⟨.polynomial 52, [3, 43], ⟨49, true, (11121/50000)⟩⟩]
def state20 : List Endpoint := [⟨49, true, (11121/50000)⟩, ⟨124, true, (461597/1000000)⟩, ⟨245, true, (68199/200000)⟩, ⟨123, true, (86439/250000)⟩, ⟨45, true, (11759/40000)⟩, ⟨29, true, (39631/125000)⟩, ⟨25, true, (189309/500000)⟩, ⟨23, true, (29617/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 53, [27, 47], ⟨356, true, (396357/1000000)⟩⟩, ⟨.polynomial 26, [8], ⟨234, true, (29617/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [60, 22, 85, 86, 20, 3, 72], ⟨146, true, (62767/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [61, 23, 86, 87, 84, 27, 70], ⟨156, true, (117113/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [62, 24, 87, 88, 36, 27, 21], ⟨167, true, (2768/15625)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [63, 25, 88, 89, 83, 27, 21], ⟨169, true, (93769/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,3, false⟩, [63, 82, 21, 90, 13, 33], ⟨236, true, (110381/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [58, 1, 79, 81, 8, 36], ⟨246, true, (121743/1000000)⟩⟩]
def state21 : List Endpoint := [⟨246, true, (121743/1000000)⟩, ⟨236, true, (110381/1000000)⟩, ⟨169, true, (93769/500000)⟩, ⟨167, true, (2768/15625)⟩, ⟨156, true, (117113/500000)⟩, ⟨146, true, (62767/250000)⟩, ⟨234, true, (29617/100000)⟩, ⟨356, true, (396357/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [59, 2, 80, 82, 6, 78, 76], ⟨346, true, (50737/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [60, 3, 81, 83, 84, 18, 68], ⟨567, true, (19459/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [53, 0, 41, 76, 31, 91, 89], ⟨17, true, (96287/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [59, 20, 74, 76, 9, 38, 14], ⟨237, true, (170399/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [60, 21, 75, 77, 3, 11, 24], ⟨367, true, (12917/62500)⟩⟩, ⟨.polynomial 54, [40, 62], ⟨239, true, (154979/500000)⟩⟩, ⟨.polynomial 29, [16, 58], ⟨249, true, (18443/62500)⟩⟩, ⟨.polynomial 0, [99, 98, 8], ⟨23, true, (296381/1000000)⟩⟩]
def state22 : List Endpoint := [⟨23, true, (296381/1000000)⟩, ⟨249, true, (18443/62500)⟩, ⟨239, true, (154979/500000)⟩, ⟨367, true, (12917/62500)⟩, ⟨237, true, (170399/500000)⟩, ⟨17, true, (96287/1000000)⟩, ⟨567, true, (19459/200000)⟩, ⟨346, true, (50737/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨23, true, (296381/1000000)⟩, ⟨249, true, (18443/62500)⟩, ⟨239, true, (154979/500000)⟩, ⟨367, true, (12917/62500)⟩, ⟨237, true, (170399/500000)⟩, ⟨17, true, (96287/1000000)⟩, ⟨246, true, (121743/1000000)⟩, ⟨236, true, (110381/1000000)⟩, ⟨169, true, (93769/500000)⟩, ⟨167, true, (2768/15625)⟩, ⟨156, true, (117113/500000)⟩, ⟨146, true, (62767/250000)⟩, ⟨234, true, (29617/100000)⟩, ⟨49, true, (11121/50000)⟩, ⟨29, true, (39631/125000)⟩, ⟨25, true, (189309/500000)⟩, ⟨35, true, (466131/1000000)⟩, ⟨136, true, (71293/500000)⟩, ⟨149, true, (1/5)⟩, ⟨56, false, (436973/1000000)⟩, ⟨356, false, (132383/200000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 16, 21, 22, 24, 28, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 31, [4, 52, 43], ⟨235, true, (263399/500000)⟩⟩, ⟨.polynomial 55, [8, 52, 18], ⟨123, true, (345967/1000000)⟩⟩, ⟨.polynomial 32, [8, 53, 13], ⟨124, true, (465811/1000000)⟩⟩, ⟨.polynomial 33, [56, 54, 13], ⟨125, true, (210113/500000)⟩⟩, ⟨.polynomial 34, [55, 54, 13], ⟨127, true, (22697/62500)⟩⟩, ⟨.polynomial 2, [56, 54, 13], ⟨129, true, (186769/500000)⟩⟩, ⟨.polynomial 6, [22, 62, 66, 64, 25], ⟨13, true, (59499/500000)⟩⟩, ⟨.polynomial 36, [7, 60, 68, 6, 41], ⟨236, true, (2219/20000)⟩⟩]
def state23 : List Endpoint := [⟨236, true, (2219/20000)⟩, ⟨13, true, (59499/500000)⟩, ⟨129, true, (186769/500000)⟩, ⟨127, true, (22697/62500)⟩, ⟨125, true, (210113/500000)⟩, ⟨124, true, (465811/1000000)⟩, ⟨123, true, (345967/1000000)⟩, ⟨235, true, (263399/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 38, [5, 57, 9, 59, 36], ⟨246, true, (61471/500000)⟩⟩, ⟨.polynomial 56, [65, 27, 64, 20, 32], ⟨14, true, (107677/1000000)⟩⟩, ⟨.polynomial 7, [8, 50, 5, 57, 39], ⟨137, true, (42511/200000)⟩⟩, ⟨.polynomial 39, [9, 29, 5, 58, 40], ⟨139, true, (129909/500000)⟩⟩, ⟨.polynomial 40, [11, 68, 56, 73, 8, 72, 44], ⟨56, true, (193251/1000000)⟩⟩, ⟨.polynomial 41, [1, 74, 7, 73, 15, 69, 45], ⟨69, true, (132923/1000000)⟩⟩, ⟨.polynomial 57, [26, 69, 61, 28, 12, 27, 43], ⟨39, true, (272739/1000000)⟩⟩, ⟨.polynomial 43, [8, 68, 71, 14, 75, 11, 49], ⟨136, true, (143681/1000000)⟩⟩]
def state24 : List Endpoint := [⟨136, true, (143681/1000000)⟩, ⟨39, true, (272739/1000000)⟩, ⟨69, true, (132923/1000000)⟩, ⟨56, true, (193251/1000000)⟩, ⟨139, true, (129909/500000)⟩, ⟨137, true, (42511/200000)⟩, ⟨14, true, (107677/1000000)⟩, ⟨246, true, (61471/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 12, [13, 59, 56, 15, 11, 64, 43], ⟨247, true, (156491/1000000)⟩⟩, ⟨.polynomial 16, [17, 53, 2, 69, 31, 60, 48], ⟨57, true, (13681/125000)⟩⟩, ⟨.polynomial 45, [16, 54, 6, 70, 12, 61, 49], ⟨157, true, (60477/500000)⟩⟩, ⟨.polynomial 58, [54, 34, 18], ⟨35, true, (472009/1000000)⟩⟩, ⟨.polynomial 46, [81, 80, 12], ⟨23, true, (5939/20000)⟩⟩, ⟨.polynomial 47, [82, 8, 74], ⟨25, true, (379251/1000000)⟩⟩, ⟨.polynomial 19, [83, 8, 71], ⟨29, true, (318923/1000000)⟩⟩, ⟨.polynomial 48, [82, 5, 65], ⟨45, true, (36931/125000)⟩⟩]
def state25 : List Endpoint := [⟨45, true, (36931/125000)⟩, ⟨29, true, (318923/1000000)⟩, ⟨25, true, (379251/1000000)⟩, ⟨23, true, (5939/20000)⟩, ⟨35, true, (472009/1000000)⟩, ⟨157, true, (60477/500000)⟩, ⟨57, true, (13681/125000)⟩, ⟨247, true, (156491/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 49, [16, 75, 8], ⟨123, true, (347631/1000000)⟩⟩, ⟨.polynomial 21, [8, 77, 67], ⟨245, true, (342491/1000000)⟩⟩, ⟨.polynomial 50, [17, 77, 37], ⟨124, true, (46701/100000)⟩⟩, ⟨.polynomial 59, [70, 16, 8], ⟨135, true, (426509/1000000)⟩⟩, ⟨.polynomial 52, [4, 49], ⟨49, true, (44707/200000)⟩⟩, ⟨.polynomial 53, [28, 53], ⟨356, true, (199697/500000)⟩⟩, ⟨.polynomial 26, [9], ⟨234, true, (5939/20000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [66, 23, 91, 92, 21, 4, 78], ⟨146, true, (63187/250000)⟩⟩]
def state26 : List Endpoint := [⟨146, true, (63187/250000)⟩, ⟨234, true, (5939/20000)⟩, ⟨356, true, (199697/500000)⟩, ⟨49, true, (44707/200000)⟩, ⟨135, true, (426509/1000000)⟩, ⟨124, true, (46701/100000)⟩, ⟨245, true, (342491/1000000)⟩, ⟨123, true, (347631/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [67, 24, 92, 93, 90, 28, 4], ⟨156, true, (11739/50000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [68, 25, 93, 94, 38, 28, 22], ⟨167, true, (178499/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [69, 26, 94, 95, 89, 28, 22], ⟨169, true, (188993/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,3, false⟩, [69, 88, 22, 96, 14, 34], ⟨236, true, (55513/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [64, 1, 85, 87, 9, 37], ⟨246, true, (1924/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [65, 2, 86, 88, 6, 84, 82], ⟨346, true, (254253/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [66, 3, 87, 89, 90, 19, 74], ⟨567, true, (24379/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [59, 0, 42, 82, 32, 97, 95], ⟨17, true, (9683/100000)⟩⟩]
def state27 : List Endpoint := [⟨17, true, (9683/100000)⟩, ⟨567, true, (24379/250000)⟩, ⟨346, true, (254253/1000000)⟩, ⟨246, true, (1924/15625)⟩, ⟨236, true, (55513/500000)⟩, ⟨169, true, (188993/1000000)⟩, ⟨167, true, (178499/1000000)⟩, ⟨156, true, (11739/50000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨17, true, (9683/100000)⟩, ⟨346, true, (254253/1000000)⟩, ⟨246, true, (1924/15625)⟩, ⟨236, true, (55513/500000)⟩, ⟨169, true, (188993/1000000)⟩, ⟨167, true, (178499/1000000)⟩, ⟨156, true, (11739/50000)⟩, ⟨146, true, (63187/250000)⟩, ⟨234, true, (5939/20000)⟩, ⟨356, true, (199697/500000)⟩, ⟨49, true, (44707/200000)⟩, ⟨135, true, (426509/1000000)⟩, ⟨245, true, (342491/1000000)⟩, ⟨123, true, (347631/1000000)⟩, ⟨29, true, (318923/1000000)⟩, ⟨25, true, (379251/1000000)⟩, ⟨35, true, (472009/1000000)⟩, ⟨157, true, (60477/500000)⟩, ⟨136, true, (143681/1000000)⟩, ⟨235, true, (263399/500000)⟩, ⟨149, true, (1/5)⟩, ⟨56, false, (436973/1000000)⟩, ⟨356, false, (132383/200000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 20, 21, 24, 39, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [27, 17, 42, 44, 8, 19, 13], ⟨237, true, (85569/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [28, 18, 43, 45, 2, 10, 19], ⟨367, true, (208233/1000000)⟩⟩, ⟨.polynomial 54, [21, 30], ⟨239, true, (156167/500000)⟩⟩, ⟨.polynomial 29, [15, 26], ⟨249, true, (296383/1000000)⟩⟩, ⟨.polynomial 0, [66, 65, 7], ⟨23, true, (148513/500000)⟩⟩, ⟨.polynomial 31, [4, 58, 50], ⟨235, true, (132069/250000)⟩⟩, ⟨.polynomial 55, [9, 58, 24], ⟨123, true, (347707/1000000)⟩⟩, ⟨.polynomial 32, [9, 59, 14], ⟨124, true, (117221/250000)⟩⟩]
def state28 : List Endpoint := [⟨124, true, (117221/250000)⟩, ⟨123, true, (347707/1000000)⟩, ⟨235, true, (132069/250000)⟩, ⟨23, true, (148513/500000)⟩, ⟨249, true, (296383/1000000)⟩, ⟨239, true, (156167/500000)⟩, ⟨367, true, (208233/1000000)⟩, ⟨237, true, (85569/250000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 33, [62, 60, 14], ⟨125, true, (21039/50000)⟩⟩, ⟨.polynomial 34, [61, 60, 14], ⟨127, true, (364499/1000000)⟩⟩, ⟨.polynomial 2, [62, 60, 14], ⟨129, true, (374993/1000000)⟩⟩, ⟨.polynomial 6, [27, 68, 72, 70, 32], ⟨13, true, (120249/1000000)⟩⟩, ⟨.polynomial 36, [7, 66, 74, 6, 48], ⟨236, true, (27809/250000)⟩⟩, ⟨.polynomial 38, [5, 63, 9, 65, 43], ⟨246, true, (1932/15625)⟩⟩, ⟨.polynomial 56, [71, 34, 70, 21, 39], ⟨14, true, (54039/500000)⟩⟩, ⟨.polynomial 7, [8, 57, 5, 63, 46], ⟨137, true, (213391/1000000)⟩⟩]
def state29 : List Endpoint := [⟨137, true, (213391/1000000)⟩, ⟨14, true, (54039/500000)⟩, ⟨246, true, (1932/15625)⟩, ⟨236, true, (27809/250000)⟩, ⟨13, true, (120249/1000000)⟩, ⟨129, true, (374993/1000000)⟩, ⟨127, true, (364499/1000000)⟩, ⟨125, true, (21039/50000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 39, [9, 36, 5, 64, 47], ⟨139, true, (6523/25000)⟩⟩, ⟨.polynomial 40, [11, 74, 28, 79, 8, 78, 51], ⟨56, true, (24229/125000)⟩⟩, ⟨.polynomial 41, [1, 80, 7, 79, 15, 75, 52], ⟨69, true, (66809/500000)⟩⟩, ⟨.polynomial 57, [27, 75, 67, 33, 12, 29, 50], ⟨39, true, (137307/500000)⟩⟩, ⟨.polynomial 43, [8, 74, 77, 14, 81, 11, 56], ⟨136, true, (144123/1000000)⟩⟩, ⟨.polynomial 12, [13, 66, 63, 15, 11, 70, 50], ⟨247, true, (39291/250000)⟩⟩, ⟨.polynomial 16, [17, 60, 2, 75, 36, 67, 55], ⟨57, true, (109991/1000000)⟩⟩, ⟨.polynomial 45, [16, 61, 6, 76, 12, 68, 56], ⟨157, true, (30371/250000)⟩⟩]
def state30 : List Endpoint := [⟨157, true, (30371/250000)⟩, ⟨57, true, (109991/1000000)⟩, ⟨247, true, (39291/250000)⟩, ⟨136, true, (144123/1000000)⟩, ⟨39, true, (137307/500000)⟩, ⟨69, true, (66809/500000)⟩, ⟨56, true, (24229/125000)⟩, ⟨139, true, (6523/25000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 58, [61, 39, 18], ⟨35, true, (11853/25000)⟩⟩, ⟨.polynomial 46, [87, 86, 12], ⟨23, true, (74309/250000)⟩⟩, ⟨.polynomial 47, [88, 8, 80], ⟨25, true, (47479/125000)⟩⟩, ⟨.polynomial 19, [89, 8, 77], ⟨29, true, (159809/500000)⟩⟩, ⟨.polynomial 48, [88, 5, 72], ⟨45, true, (295991/1000000)⟩⟩, ⟨.polynomial 49, [16, 81, 8], ⟨123, true, (348359/1000000)⟩⟩, ⟨.polynomial 21, [8, 83, 74], ⟨245, true, (85791/250000)⟩⟩, ⟨.polynomial 50, [17, 83, 38], ⟨124, true, (117349/250000)⟩⟩]
def state31 : List Endpoint := [⟨124, true, (117349/250000)⟩, ⟨245, true, (85791/250000)⟩, ⟨123, true, (348359/1000000)⟩, ⟨45, true, (295991/1000000)⟩, ⟨29, true, (159809/500000)⟩, ⟨25, true, (47479/125000)⟩, ⟨23, true, (74309/250000)⟩, ⟨35, true, (11853/25000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 59, [77, 16, 8], ⟨135, true, (3423/8000)⟩⟩, ⟨.polynomial 52, [4, 56], ⟨49, true, (111973/500000)⟩⟩, ⟨.polynomial 53, [28, 60], ⟨356, true, (80103/200000)⟩⟩, ⟨.polynomial 26, [9], ⟨234, true, (74309/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [73, 23, 97, 98, 21, 4, 84], ⟨146, true, (253489/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [74, 24, 98, 99, 96, 28, 4], ⟨156, true, (29399/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [75, 25, 99, 100, 38, 28, 22], ⟨167, true, (179277/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [76, 26, 100, 101, 95, 28, 22], ⟨169, true, (94771/500000)⟩⟩]
def state32 : List Endpoint := [⟨169, true, (94771/500000)⟩, ⟨167, true, (179277/1000000)⟩, ⟨156, true, (29399/125000)⟩, ⟨146, true, (253489/1000000)⟩, ⟨234, true, (74309/250000)⟩, ⟨356, true, (80103/200000)⟩, ⟨49, true, (111973/500000)⟩, ⟨135, true, (3423/8000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨169, true, (94771/500000)⟩, ⟨167, true, (179277/1000000)⟩, ⟨156, true, (29399/125000)⟩, ⟨146, true, (253489/1000000)⟩, ⟨234, true, (74309/250000)⟩, ⟨356, true, (80103/200000)⟩, ⟨49, true, (111973/500000)⟩, ⟨135, true, (3423/8000)⟩, ⟨124, true, (117349/250000)⟩, ⟨245, true, (85791/250000)⟩, ⟨123, true, (348359/1000000)⟩, ⟨29, true, (159809/500000)⟩, ⟨25, true, (47479/125000)⟩, ⟨23, true, (74309/250000)⟩, ⟨35, true, (11853/25000)⟩, ⟨157, true, (30371/250000)⟩, ⟨136, true, (144123/1000000)⟩, ⟨56, true, (24229/125000)⟩, ⟨13, true, (120249/1000000)⟩, ⟨235, true, (132069/250000)⟩, ⟨249, true, (296383/1000000)⟩, ⟨367, true, (208233/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨56, false, (436973/1000000)⟩, ⟨356, false, (132383/200000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 19, 22, 28, 34, 36, 38, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 2,3, false⟩, [37, 55, 17, 63, 13, 19], ⟨236, true, (3477/31250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [32, 1, 52, 54, 9, 21], ⟨246, true, (123731/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [33, 2, 53, 55, 6, 51, 49], ⟨346, true, (50893/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [34, 3, 54, 56, 57, 18, 42], ⟨567, true, (48801/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [28, 0, 25, 50, 22, 64, 62], ⟨17, true, (97017/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [33, 20, 48, 50, 9, 24, 15], ⟨237, true, (171413/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [34, 21, 49, 51, 3, 11, 22], ⟨367, true, (104419/500000)⟩⟩, ⟨.polynomial 54, [26, 36], ⟨239, true, (31321/100000)⟩⟩]
def state33 : List Endpoint := [⟨239, true, (31321/100000)⟩, ⟨367, true, (104419/500000)⟩, ⟨237, true, (171413/500000)⟩, ⟨17, true, (97017/1000000)⟩, ⟨567, true, (48801/500000)⟩, ⟨346, true, (50893/200000)⟩, ⟨246, true, (123731/1000000)⟩, ⟨236, true, (3477/31250)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 29, [17, 33], ⟨249, true, (59393/200000)⟩⟩, ⟨.polynomial 0, [72, 71, 8], ⟨23, true, (18579/62500)⟩⟩, ⟨.polynomial 31, [4, 64, 56], ⟨235, true, (264413/500000)⟩⟩, ⟨.polynomial 55, [10, 64, 27], ⟨123, true, (348387/1000000)⟩⟩, ⟨.polynomial 32, [10, 65, 15], ⟨124, true, (23511/50000)⟩⟩, ⟨.polynomial 33, [68, 66, 15], ⟨125, true, (52649/125000)⟩⟩, ⟨.polynomial 34, [67, 66, 15], ⟨127, true, (365277/1000000)⟩⟩, ⟨.polynomial 2, [68, 66, 15], ⟨129, true, (187771/500000)⟩⟩]
def state34 : List Endpoint := [⟨129, true, (187771/500000)⟩, ⟨127, true, (365277/1000000)⟩, ⟨125, true, (52649/125000)⟩, ⟨124, true, (23511/50000)⟩, ⟨123, true, (348387/1000000)⟩, ⟨235, true, (264413/500000)⟩, ⟨23, true, (18579/62500)⟩, ⟨249, true, (59393/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 6, [30, 74, 78, 76, 39], ⟨13, true, (60349/500000)⟩⟩, ⟨.polynomial 36, [7, 72, 80, 6, 54], ⟨236, true, (55671/500000)⟩⟩, ⟨.polynomial 38, [5, 69, 9, 71, 49], ⟨246, true, (61979/500000)⟩⟩, ⟨.polynomial 60, [83, 41, 76, 6, 50], ⟨14, true, (108291/1000000)⟩⟩, ⟨.polynomial 7, [8, 63, 5, 69, 52], ⟨137, true, (2673/12500)⟩⟩, ⟨.polynomial 39, [9, 43, 5, 70, 53], ⟨139, true, (261341/1000000)⟩⟩, ⟨.polynomial 40, [11, 80, 29, 85, 8, 84, 57], ⟨56, true, (2427/12500)⟩⟩, ⟨.polynomial 41, [1, 86, 7, 85, 15, 81, 58], ⟨69, true, (66939/500000)⟩⟩]
def state35 : List Endpoint := [⟨69, true, (66939/500000)⟩, ⟨56, true, (2427/12500)⟩, ⟨139, true, (261341/1000000)⟩, ⟨137, true, (2673/12500)⟩, ⟨14, true, (108291/1000000)⟩, ⟨246, true, (61979/500000)⟩, ⟨236, true, (55671/500000)⟩, ⟨13, true, (60349/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 57, [28, 81, 73, 35, 12, 30, 56], ⟨39, true, (275317/1000000)⟩⟩, ⟨.polynomial 43, [8, 80, 83, 14, 87, 11, 62], ⟨136, true, (144313/1000000)⟩⟩, ⟨.polynomial 12, [13, 72, 69, 15, 11, 76, 56], ⟨247, true, (78737/500000)⟩⟩, ⟨.polynomial 16, [17, 66, 2, 81, 38, 73, 61], ⟨57, true, (110193/1000000)⟩⟩, ⟨.polynomial 45, [16, 67, 6, 82, 12, 74, 62], ⟨157, true, (15211/125000)⟩⟩, ⟨.polynomial 58, [67, 41, 18], ⟨35, true, (475251/1000000)⟩⟩, ⟨.polynomial 46, [93, 92, 12], ⟨23, true, (148671/500000)⟩⟩, ⟨.polynomial 47, [94, 8, 86], ⟨25, true, (1188/3125)⟩⟩]
def state36 : List Endpoint := [⟨25, true, (1188/3125)⟩, ⟨23, true, (148671/500000)⟩, ⟨35, true, (475251/1000000)⟩, ⟨157, true, (15211/125000)⟩, ⟨57, true, (110193/1000000)⟩, ⟨247, true, (78737/500000)⟩, ⟨136, true, (144313/1000000)⟩, ⟨39, true, (275317/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 19, [95, 8, 83], ⟨29, true, (159939/500000)⟩⟩, ⟨.polynomial 48, [94, 5, 78], ⟨45, true, (296193/1000000)⟩⟩, ⟨.polynomial 49, [16, 87, 8], ⟨123, true, (69731/200000)⟩⟩, ⟨.polynomial 21, [8, 89, 80], ⟨245, true, (171737/500000)⟩⟩, ⟨.polynomial 50, [17, 89, 39], ⟨124, true, (470447/1000000)⟩⟩, ⟨.polynomial 59, [83, 16, 8], ⟨135, true, (26783/62500)⟩⟩, ⟨.polynomial 52, [4, 63], ⟨49, true, (224099/1000000)⟩⟩, ⟨.polynomial 53, [28, 66], ⟨356, true, (100233/250000)⟩⟩]
def state37 : List Endpoint := [⟨356, true, (100233/250000)⟩, ⟨49, true, (224099/1000000)⟩, ⟨135, true, (26783/62500)⟩, ⟨124, true, (470447/1000000)⟩, ⟨245, true, (171737/500000)⟩, ⟨123, true, (69731/200000)⟩, ⟨45, true, (296193/1000000)⟩, ⟨29, true, (159939/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨356, true, (100233/250000)⟩, ⟨49, true, (224099/1000000)⟩, ⟨135, true, (26783/62500)⟩, ⟨124, true, (470447/1000000)⟩, ⟨245, true, (171737/500000)⟩, ⟨123, true, (69731/200000)⟩, ⟨29, true, (159939/500000)⟩, ⟨25, true, (1188/3125)⟩, ⟨23, true, (148671/500000)⟩, ⟨35, true, (475251/1000000)⟩, ⟨157, true, (15211/125000)⟩, ⟨136, true, (144313/1000000)⟩, ⟨56, true, (2427/12500)⟩, ⟨139, true, (261341/1000000)⟩, ⟨137, true, (2673/12500)⟩, ⟨14, true, (108291/1000000)⟩, ⟨236, true, (55671/500000)⟩, ⟨13, true, (60349/500000)⟩, ⟨129, true, (187771/500000)⟩, ⟨127, true, (365277/1000000)⟩, ⟨125, true, (52649/125000)⟩, ⟨235, true, (264413/500000)⟩, ⟨249, true, (59393/200000)⟩, ⟨367, true, (104419/500000)⟩, ⟨17, true, (97017/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨56, false, (436973/1000000)⟩, ⟨356, false, (132383/200000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 14, 17, 18, 19, 20, 22, 23, 24, 25, 26, 29, 31, 33, 35, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 26, [8], ⟨234, true, (148671/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [42, 17, 66, 67, 16, 4, 53], ⟨146, true, (63459/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [43, 18, 67, 68, 65, 22, 4], ⟨156, true, (11771/50000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [44, 19, 68, 69, 27, 22, 17], ⟨167, true, (179647/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [45, 20, 69, 70, 64, 22, 17], ⟨169, true, (759/4000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,3, false⟩, [45, 63, 17, 71, 13, 26], ⟨236, true, (111353/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [40, 1, 60, 62, 9, 28], ⟨246, true, (24799/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [41, 2, 61, 63, 6, 59, 57], ⟨346, true, (50909/200000)⟩⟩]
def state38 : List Endpoint := [⟨346, true, (50909/200000)⟩, ⟨246, true, (24799/200000)⟩, ⟨236, true, (111353/1000000)⟩, ⟨169, true, (759/4000)⟩, ⟨167, true, (179647/1000000)⟩, ⟨156, true, (11771/50000)⟩, ⟨146, true, (63459/250000)⟩, ⟨234, true, (148671/500000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [42, 3, 62, 64, 65, 18, 50], ⟨567, true, (19527/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [36, 0, 32, 58, 26, 72, 70], ⟨17, true, (19417/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [41, 20, 56, 58, 9, 31, 15], ⟨237, true, (68607/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [42, 21, 57, 59, 3, 11, 22], ⟨367, true, (209081/1000000)⟩⟩, ⟨.polynomial 54, [33, 44], ⟨239, true, (4899/15625)⟩⟩, ⟨.polynomial 29, [17, 41], ⟨249, true, (148617/500000)⟩⟩, ⟨.polynomial 0, [80, 79, 8], ⟨23, true, (297353/1000000)⟩⟩, ⟨.polynomial 31, [4, 72, 64], ⟨235, true, (105807/200000)⟩⟩]
def state39 : List Endpoint := [⟨235, true, (105807/200000)⟩, ⟨23, true, (297353/1000000)⟩, ⟨249, true, (148617/500000)⟩, ⟨239, true, (4899/15625)⟩, ⟨367, true, (209081/1000000)⟩, ⟨237, true, (68607/200000)⟩, ⟨17, true, (19417/200000)⟩, ⟨567, true, (19527/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 55, [10, 72, 27], ⟨123, true, (174333/500000)⟩⟩, ⟨.polynomial 32, [10, 73, 15], ⟨124, true, (470831/1000000)⟩⟩, ⟨.polynomial 33, [76, 74, 15], ⟨125, true, (21071/50000)⟩⟩, ⟨.polynomial 34, [75, 74, 15], ⟨127, true, (365647/1000000)⟩⟩, ⟨.polynomial 2, [76, 74, 15], ⟨129, true, (1503/4000)⟩⟩, ⟨.polynomial 6, [30, 82, 86, 84, 47], ⟨13, true, (120939/1000000)⟩⟩, ⟨.polynomial 36, [7, 80, 88, 6, 62], ⟨236, true, (55691/500000)⟩⟩, ⟨.polynomial 38, [5, 77, 9, 79, 57], ⟨246, true, (1241/10000)⟩⟩]
def state40 : List Endpoint := [⟨246, true, (1241/10000)⟩, ⟨236, true, (55691/500000)⟩, ⟨13, true, (120939/1000000)⟩, ⟨129, true, (1503/4000)⟩, ⟨127, true, (365647/1000000)⟩, ⟨125, true, (21071/50000)⟩, ⟨124, true, (470831/1000000)⟩, ⟨123, true, (174333/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 60, [91, 49, 84, 6, 58], ⟨14, true, (108389/1000000)⟩⟩, ⟨.polynomial 7, [8, 71, 5, 77, 60], ⟨137, true, (214049/1000000)⟩⟩, ⟨.polynomial 39, [9, 51, 5, 78, 61], ⟨139, true, (52301/200000)⟩⟩, ⟨.polynomial 40, [11, 88, 29, 93, 8, 92, 65], ⟨56, true, (97157/500000)⟩⟩, ⟨.polynomial 41, [1, 94, 7, 93, 15, 89, 66], ⟨69, true, (133977/1000000)⟩⟩, ⟨.polynomial 57, [28, 89, 81, 35, 12, 30, 64], ⟨39, true, (275587/1000000)⟩⟩, ⟨.polynomial 43, [8, 88, 91, 14, 95, 11, 70], ⟨136, true, (28881/200000)⟩⟩, ⟨.polynomial 12, [13, 80, 77, 15, 11, 84, 64], ⟨247, true, (157613/1000000)⟩⟩]
def state41 : List Endpoint := [⟨247, true, (157613/1000000)⟩, ⟨136, true, (28881/200000)⟩, ⟨39, true, (275587/1000000)⟩, ⟨69, true, (133977/1000000)⟩, ⟨56, true, (97157/500000)⟩, ⟨139, true, (52301/200000)⟩, ⟨137, true, (214049/1000000)⟩, ⟨14, true, (108389/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨247, true, (157613/1000000)⟩, ⟨136, true, (28881/200000)⟩, ⟨39, true, (275587/1000000)⟩, ⟨69, true, (133977/1000000)⟩, ⟨56, true, (97157/500000)⟩, ⟨139, true, (52301/200000)⟩, ⟨137, true, (214049/1000000)⟩, ⟨14, true, (108389/1000000)⟩, ⟨246, true, (1241/10000)⟩, ⟨236, true, (55691/500000)⟩, ⟨13, true, (120939/1000000)⟩, ⟨129, true, (1503/4000)⟩, ⟨127, true, (365647/1000000)⟩, ⟨125, true, (21071/50000)⟩, ⟨123, true, (174333/500000)⟩, ⟨235, true, (105807/200000)⟩, ⟨23, true, (297353/1000000)⟩, ⟨249, true, (148617/500000)⟩, ⟨367, true, (209081/1000000)⟩, ⟨17, true, (19417/200000)⟩, ⟨146, true, (63459/250000)⟩, ⟨29, true, (159939/500000)⟩, ⟨25, true, (1188/3125)⟩, ⟨149, true, (1/5)⟩, ⟨56, false, (436973/1000000)⟩, ⟨356, false, (132383/200000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 22, 30, 38, 39, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 16, [16, 40, 2, 54, 21, 47, 35], ⟨57, true, (11027/100000)⟩⟩, ⟨.polynomial 45, [15, 41, 6, 55, 12, 48, 36], ⟨157, true, (121769/1000000)⟩⟩, ⟨.polynomial 58, [41, 24, 17], ⟨35, true, (118947/250000)⟩⟩, ⟨.polynomial 46, [66, 65, 12], ⟨23, true, (148691/500000)⟩⟩, ⟨.polynomial 47, [67, 8, 59], ⟨25, true, (190157/500000)⟩⟩, ⟨.polynomial 19, [68, 8, 56], ⟨29, true, (319977/1000000)⟩⟩, ⟨.polynomial 48, [67, 5, 52], ⟨45, true, (29627/100000)⟩⟩, ⟨.polynomial 49, [16, 60, 8], ⟨123, true, (348787/1000000)⟩⟩]
def state42 : List Endpoint := [⟨123, true, (348787/1000000)⟩, ⟨45, true, (29627/100000)⟩, ⟨29, true, (319977/1000000)⟩, ⟨25, true, (190157/500000)⟩, ⟨23, true, (148691/500000)⟩, ⟨35, true, (118947/250000)⟩, ⟨157, true, (121769/1000000)⟩, ⟨57, true, (11027/100000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 21, [8, 62, 54], ⟨245, true, (343613/1000000)⟩⟩, ⟨.polynomial 50, [17, 62, 29], ⟨124, true, (58867/125000)⟩⟩, ⟨.polynomial 59, [57, 16, 8], ⟨135, true, (214409/500000)⟩⟩, ⟨.polynomial 52, [4, 37], ⟨49, true, (224157/1000000)⟩⟩, ⟨.polynomial 26, [8], ⟨234, true, (148691/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [52, 22, 75, 76, 20, 3, 62], ⟨146, true, (253997/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [53, 23, 76, 77, 74, 27, 3], ⟨156, true, (235531/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [54, 24, 77, 78, 34, 27, 21], ⟨167, true, (17981/100000)⟩⟩]
def state43 : List Endpoint := [⟨167, true, (17981/100000)⟩, ⟨156, true, (235531/1000000)⟩, ⟨146, true, (253997/1000000)⟩, ⟨234, true, (148691/500000)⟩, ⟨49, true, (224157/1000000)⟩, ⟨135, true, (214409/500000)⟩, ⟨124, true, (58867/125000)⟩, ⟨245, true, (343613/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [55, 25, 78, 79, 73, 27, 21], ⟨169, true, (189829/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,3, false⟩, [55, 72, 21, 80, 13, 32], ⟨236, true, (55693/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [50, 1, 69, 71, 8, 35], ⟨246, true, (124117/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [51, 2, 70, 72, 73, 17, 59], ⟨567, true, (6103/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [45, 0, 38, 67, 30, 80, 78], ⟨17, true, (97121/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [50, 19, 65, 67, 8, 36, 13], ⟨237, true, (343117/1000000)⟩⟩, ⟨.polynomial 54, [37, 52], ⟨239, true, (15683/50000)⟩⟩, ⟨.polynomial 29, [14, 49], ⟨249, true, (148677/500000)⟩⟩]
def state44 : List Endpoint := [⟨249, true, (148677/500000)⟩, ⟨239, true, (15683/50000)⟩, ⟨237, true, (343117/1000000)⟩, ⟨17, true, (97121/1000000)⟩, ⟨567, true, (6103/62500)⟩, ⟨246, true, (124117/1000000)⟩, ⟨236, true, (55693/500000)⟩, ⟨169, true, (189829/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 0, [87, 86, 6], ⟨23, true, (148693/500000)⟩⟩, ⟨.polynomial 31, [3, 79, 72], ⟨235, true, (529117/1000000)⟩⟩, ⟨.polynomial 55, [8, 79, 27], ⟨123, true, (348791/1000000)⟩⟩, ⟨.polynomial 32, [8, 80, 13], ⟨124, true, (235557/500000)⟩⟩, ⟨.polynomial 33, [83, 81, 13], ⟨125, true, (421531/1000000)⟩⟩, ⟨.polynomial 34, [82, 81, 13], ⟨127, true, (36581/100000)⟩⟩, ⟨.polynomial 2, [83, 81, 13], ⟨129, true, (375829/1000000)⟩⟩, ⟨.polynomial 6, [28, 89, 93, 91, 55], ⟨13, true, (121053/1000000)⟩⟩]
def state45 : List Endpoint := [⟨13, true, (121053/1000000)⟩, ⟨129, true, (375829/1000000)⟩, ⟨127, true, (36581/100000)⟩, ⟨125, true, (421531/1000000)⟩, ⟨124, true, (235557/500000)⟩, ⟨123, true, (348791/1000000)⟩, ⟨235, true, (529117/1000000)⟩, ⟨23, true, (148693/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨13, true, (121053/1000000)⟩, ⟨129, true, (375829/1000000)⟩, ⟨127, true, (36581/100000)⟩, ⟨125, true, (421531/1000000)⟩, ⟨124, true, (235557/500000)⟩, ⟨123, true, (348791/1000000)⟩, ⟨235, true, (529117/1000000)⟩, ⟨23, true, (148693/500000)⟩, ⟨249, true, (148677/500000)⟩, ⟨239, true, (15683/50000)⟩, ⟨237, true, (343117/1000000)⟩, ⟨17, true, (97121/1000000)⟩, ⟨146, true, (253997/1000000)⟩, ⟨234, true, (148691/500000)⟩, ⟨49, true, (224157/1000000)⟩, ⟨135, true, (214409/500000)⟩, ⟨29, true, (319977/1000000)⟩, ⟨25, true, (190157/500000)⟩, ⟨149, true, (1/5)⟩, ⟨56, false, (436973/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19, 20, 21, 26, 27, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 36, [7, 49, 57, 6, 32], ⟨236, true, (55699/500000)⟩⟩, ⟨.polynomial 38, [5, 46, 9, 48, 27], ⟨246, true, (24833/200000)⟩⟩, ⟨.polynomial 60, [60, 20, 53, 6, 28], ⟨14, true, (21687/200000)⟩⟩, ⟨.polynomial 7, [8, 41, 5, 46, 30], ⟨137, true, (214141/1000000)⟩⟩, ⟨.polynomial 39, [9, 22, 5, 47, 31], ⟨139, true, (65393/250000)⟩⟩, ⟨.polynomial 40, [11, 57, 20, 62, 8, 61, 35], ⟨56, true, (97191/500000)⟩⟩, ⟨.polynomial 41, [1, 63, 7, 62, 15, 58, 36], ⟨69, true, (26803/200000)⟩⟩, ⟨.polynomial 57, [20, 58, 50, 23, 12, 21, 34], ⟨39, true, (137847/500000)⟩⟩]
def state46 : List Endpoint := [⟨39, true, (137847/500000)⟩, ⟨69, true, (26803/200000)⟩, ⟨56, true, (97191/500000)⟩, ⟨139, true, (65393/250000)⟩, ⟨137, true, (214141/1000000)⟩, ⟨14, true, (21687/200000)⟩, ⟨246, true, (24833/200000)⟩, ⟨236, true, (55699/500000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 43, [8, 57, 60, 14, 64, 11, 40], ⟨136, true, (72223/500000)⟩⟩, ⟨.polynomial 12, [13, 50, 47, 15, 11, 53, 34], ⟨247, true, (6307/40000)⟩⟩, ⟨.polynomial 16, [17, 44, 2, 58, 26, 51, 39], ⟨57, true, (110299/1000000)⟩⟩, ⟨.polynomial 45, [16, 45, 6, 59, 12, 52, 40], ⟨157, true, (60901/500000)⟩⟩, ⟨.polynomial 58, [45, 29, 18], ⟨35, true, (59503/125000)⟩⟩, ⟨.polynomial 46, [70, 69, 12], ⟨23, true, (148699/500000)⟩⟩, ⟨.polynomial 19, [71, 7, 59], ⟨29, true, (64003/200000)⟩⟩, ⟨.polynomial 48, [70, 4, 55], ⟨45, true, (296299/1000000)⟩⟩]
def state47 : List Endpoint := [⟨45, true, (296299/1000000)⟩, ⟨29, true, (64003/200000)⟩, ⟨23, true, (148699/500000)⟩, ⟨35, true, (59503/125000)⟩, ⟨157, true, (60901/500000)⟩, ⟨57, true, (110299/1000000)⟩, ⟨247, true, (6307/40000)⟩, ⟨136, true, (72223/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 61, [29, 37, 58], ⟨248, true, (70691/500000)⟩⟩, ⟨.polynomial 49, [16, 64, 8], ⟨123, true, (87211/250000)⟩⟩, ⟨.polynomial 50, [16, 65, 30], ⟨124, true, (235581/500000)⟩⟩, ⟨.polynomial 59, [60, 15, 7], ⟨135, true, (428943/1000000)⟩⟩, ⟨.polynomial 62, [60, 58, 8], ⟨145, true, (153901/500000)⟩⟩, ⟨.polynomial 52, [5, 41], ⟨49, true, (224179/1000000)⟩⟩, ⟨.polynomial 63, [32, 43], ⟨278, true, (259601/1000000)⟩⟩, ⟨.polynomial 26, [9], ⟨234, true, (148699/500000)⟩⟩]
def state48 : List Endpoint := [⟨234, true, (148699/500000)⟩, ⟨278, true, (259601/1000000)⟩, ⟨49, true, (224179/1000000)⟩, ⟨145, true, (153901/500000)⟩, ⟨135, true, (428943/1000000)⟩, ⟨124, true, (235581/500000)⟩, ⟨123, true, (87211/250000)⟩, ⟨248, true, (70691/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [57, 23, 80, 81, 21, 5, 67], ⟨146, true, (31759/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [58, 24, 81, 82, 79, 28, 5], ⟨156, true, (117791/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [59, 25, 82, 83, 37, 28, 22], ⟨167, true, (89943/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [60, 26, 83, 84, 78, 28, 22], ⟨169, true, (189861/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,3, false⟩, [60, 77, 22, 85, 14, 34], ⟨236, true, (111399/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,4, false⟩, [60, 70, 77, 39, 5, 73], ⟨347, true, (93009/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [60, 21, 77, 1, 20, 0, 68], ⟨467, true, (26789/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [57, 3, 76, 78, 12, 39], ⟨246, true, (124173/1000000)⟩⟩]
def state49 : List Endpoint := [⟨246, true, (124173/1000000)⟩, ⟨467, true, (26789/250000)⟩, ⟨347, true, (93009/1000000)⟩, ⟨236, true, (111399/1000000)⟩, ⟨169, true, (189861/1000000)⟩, ⟨167, true, (89943/500000)⟩, ⟨156, true, (117791/500000)⟩, ⟨146, true, (31759/125000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨246, true, (124173/1000000)⟩, ⟨467, true, (26789/250000)⟩, ⟨236, true, (111399/1000000)⟩, ⟨169, true, (189861/1000000)⟩, ⟨167, true, (89943/500000)⟩, ⟨156, true, (117791/500000)⟩, ⟨146, true, (31759/125000)⟩, ⟨234, true, (148699/500000)⟩, ⟨278, true, (259601/1000000)⟩, ⟨49, true, (224179/1000000)⟩, ⟨145, true, (153901/500000)⟩, ⟨135, true, (428943/1000000)⟩, ⟨123, true, (87211/250000)⟩, ⟨248, true, (70691/500000)⟩, ⟨29, true, (64003/200000)⟩, ⟨35, true, (59503/125000)⟩, ⟨157, true, (60901/500000)⟩, ⟨136, true, (72223/500000)⟩, ⟨235, true, (529117/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨56, false, (436973/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 19, 20, 23, 38, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [26, 3, 44, 46, 47, 16, 34], ⟨567, true, (97653/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [25, 17, 39, 41, 8, 19, 13], ⟨237, true, (6863/20000)⟩⟩, ⟨.polynomial 54, [20, 27], ⟨239, true, (78427/250000)⟩⟩, ⟨.polynomial 0, [59, 58, 5], ⟨23, true, (297399/1000000)⟩⟩, ⟨.polynomial 31, [2, 51, 45], ⟨235, true, (10583/20000)⟩⟩, ⟨.polynomial 55, [7, 51, 22], ⟨123, true, (69769/200000)⟩⟩, ⟨.polynomial 32, [6, 52, 12], ⟨124, true, (94249/200000)⟩⟩, ⟨.polynomial 33, [55, 53, 12], ⟨125, true, (210791/500000)⟩⟩]
def state50 : List Endpoint := [⟨125, true, (210791/500000)⟩, ⟨124, true, (94249/200000)⟩, ⟨123, true, (69769/200000)⟩, ⟨235, true, (10583/20000)⟩, ⟨23, true, (297399/1000000)⟩, ⟨239, true, (78427/250000)⟩, ⟨237, true, (6863/20000)⟩, ⟨567, true, (97653/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 64, [55, 16, 43], ⟨258, true, (445601/1000000)⟩⟩, ⟨.polynomial 34, [55, 54, 13], ⟨127, true, (182943/500000)⟩⟩, ⟨.polynomial 2, [56, 54, 13], ⟨129, true, (375861/1000000)⟩⟩, ⟨.polynomial 65, [51, 12, 10], ⟨456, true, (297809/1000000)⟩⟩, ⟨.polynomial 6, [27, 63, 67, 65, 32], ⟨13, true, (7569/62500)⟩⟩, ⟨.polynomial 36, [9, 61, 69, 8, 45], ⟨236, true, (27851/250000)⟩⟩, ⟨.polynomial 66, [7, 53, 27, 24, 42], ⟨148, true, (15823/125000)⟩⟩, ⟨.polynomial 7, [9, 53, 5, 58, 42], ⟨137, true, (26773/125000)⟩⟩]
def state51 : List Endpoint := [⟨137, true, (26773/125000)⟩, ⟨148, true, (15823/125000)⟩, ⟨236, true, (27851/250000)⟩, ⟨13, true, (7569/62500)⟩, ⟨456, true, (297809/1000000)⟩, ⟨129, true, (375861/1000000)⟩, ⟨127, true, (182943/500000)⟩, ⟨258, true, (445601/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 39, [10, 35, 5, 59, 43], ⟨139, true, (327/1250)⟩⟩, ⟨.polynomial 40, [12, 68, 28, 73, 9, 72, 47], ⟨56, true, (194411/1000000)⟩⟩, ⟨.polynomial 67, [2, 74, 8, 73, 16, 69, 48], ⟨67, true, (32523/250000)⟩⟩, ⟨.polynomial 41, [2, 75, 8, 74, 16, 70, 49], ⟨69, true, (13403/100000)⟩⟩, ⟨.polynomial 57, [27, 70, 63, 34, 14, 29, 47], ⟨39, true, (275737/1000000)⟩⟩, ⟨.polynomial 43, [8, 69, 72, 16, 76, 13, 53], ⟨136, true, (9029/62500)⟩⟩, ⟨.polynomial 16, [18, 56, 1, 69, 36, 63, 51], ⟨57, true, (110311/1000000)⟩⟩, ⟨.polynomial 45, [17, 57, 6, 70, 12, 64, 52], ⟨157, true, (15227/125000)⟩⟩]
def state52 : List Endpoint := [⟨157, true, (15227/125000)⟩, ⟨57, true, (110311/1000000)⟩, ⟨136, true, (9029/62500)⟩, ⟨39, true, (275737/1000000)⟩, ⟨69, true, (13403/100000)⟩, ⟨67, true, (32523/250000)⟩, ⟨56, true, (194411/1000000)⟩, ⟨139, true, (327/1250)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨157, true, (15227/125000)⟩, ⟨57, true, (110311/1000000)⟩, ⟨136, true, (9029/62500)⟩, ⟨69, true, (13403/100000)⟩, ⟨67, true, (32523/250000)⟩, ⟨56, true, (194411/1000000)⟩, ⟨139, true, (327/1250)⟩, ⟨148, true, (15823/125000)⟩, ⟨236, true, (27851/250000)⟩, ⟨456, true, (297809/1000000)⟩, ⟨129, true, (375861/1000000)⟩, ⟨127, true, (182943/500000)⟩, ⟨258, true, (445601/1000000)⟩, ⟨125, true, (210791/500000)⟩, ⟨235, true, (10583/20000)⟩, ⟨237, true, (6863/20000)⟩, ⟨234, true, (148699/500000)⟩, ⟨149, true, (1/5)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨235, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 19, 22, 31, 43, 45, 46, 47, 48, 50, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 46, [45, 44, 8], ⟨23, true, (74351/250000)⟩⟩, ⟨.polynomial 46, [26, 45, 9], ⟨26, false, (229003/1000000)⟩⟩, ⟨.polynomial 68, [47, 6, 37], ⟨27, true, (79023/250000)⟩⟩, ⟨.polynomial 19, [48, 6, 37], ⟨29, true, (32003/100000)⟩⟩, ⟨.polynomial 48, [47, 5, 35], ⟨45, true, (296311/1000000)⟩⟩, ⟨.polynomial 61, [21, 24, 38], ⟨248, true, (70699/500000)⟩⟩, ⟨.polynomial 49, [14, 42, 8], ⟨123, true, (87217/250000)⟩⟩, ⟨.polynomial 62, [38, 36, 7], ⟨145, true, (38477/125000)⟩⟩]
def state53 : List Endpoint := [⟨145, true, (38477/125000)⟩, ⟨123, true, (87217/250000)⟩, ⟨248, true, (70699/500000)⟩, ⟨45, true, (296311/1000000)⟩, ⟨29, true, (32003/100000)⟩, ⟨27, true, (79023/250000)⟩, ⟨26, false, (229003/1000000)⟩, ⟨23, true, (74351/250000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 52, [3, 26], ⟨49, true, (56047/250000)⟩⟩, ⟨.polynomial 26, [8], ⟨234, true, (74351/250000)⟩⟩, ⟨.polynomial 69, [2], ⟨134, false, (86523/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [36, 19, 55, 56, 51, 21, 17], ⟨169, true, (94937/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,3, false⟩, [36, 50, 17, 57, 11, 26], ⟨236, true, (22281/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [36, 45, 50, 28, 7, 46, 43], ⟨478, true, (98977/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,8, true⟩, [36, 2, 48, 50, 8, 21, 42], ⟨468, true, (114391/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [37, 3, 49, 51, 52, 15, 41], ⟨567, true, (19531/200000)⟩⟩]
def state54 : List Endpoint := [⟨567, true, (19531/200000)⟩, ⟨468, true, (114391/1000000)⟩, ⟨478, true, (98977/1000000)⟩, ⟨236, true, (22281/200000)⟩, ⟨169, true, (94937/500000)⟩, ⟨134, false, (86523/125000)⟩, ⟨234, true, (74351/250000)⟩, ⟨49, true, (56047/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [37, 16, 45, 47, 6, 30, 9], ⟨237, true, (343163/1000000)⟩⟩]
def state55 : List Endpoint := [⟨237, true, (343163/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-74351/250000),[])]
def factor1 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-32003/100000),[])]
def factor2 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-56047/250000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-74351/250000),[])]
def factor7 : Polynomial := [(1,[2]), (-1,[1]), ((-10583/20000),[])]
def factor8 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-445601/1000000),[])]
def factor9 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-210791/500000),[])]
def factor10 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-375861/1000000),[])]
def factor11 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((86523/125000),[])]
def factor13 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-1/5),[])]
def factor14 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6]), ((229003/1000000),[])]
def factor16 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-22281/200000),[])]
def factor17 : Polynomial := [(-1,[2, 7]), (1,[1, 7]), ((247407/1000000),[])]
def factor18 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-114391/1000000),[])]
def factor19 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((702191/1000000),[]), (1,[3, 6])]
def factor20 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-9029/62500),[])]
def factor22 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-79023/250000),[])]
def factor23 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-343163/1000000),[])]
def factor24 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-98977/1000000),[])]
def factor25 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-19531/200000),[])]
def factor27 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-182943/500000),[])]
def factor33 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[2]),(-1,[4])]
def factor35 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[3]), (-1,[0]), ((-21/250),[])]
def factor41 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state55, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (74351/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((74351/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (32003/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((32003/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (56047/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((56047/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨234, true, (74351/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((74351/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (10583/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((10583/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨258, true, (445601/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((445601/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨125, true, (210791/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((210791/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (375861/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((375861/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (86523/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((86523/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (1/5)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((1/5):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨26, false, (229003/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,6)) ≤ (((229003/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (22281/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((22281/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, false, (247407/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,3,6)) ≤ (((247407/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (114391/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((114391/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨456, true, (297809/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((297809/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (9029/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((9029/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨27, true, (79023/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((79023/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (343163/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((343163/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (98977/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((98977/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (19531/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((19531/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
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
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (182943/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((182943/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_bounds.overlap_rational.1
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]

def terminalBox : Box := [((245813/500000),(264319/500000)), ((115839/500000),(17127/62500)), ((794263/1000000),(836617/1000000)), ((121043/250000),(707079/1000000)), ((129647/200000),(836617/1000000)), ((66271/100000),(796383/1000000)), ((230881/1000000),(163997/500000)), ((20441/125000),(161343/500000)), ((556777/1000000),(783101/1000000)), ((3679/6250),(812733/1000000)), ((871509/1000000),1), ((68933/500000),(74441/200000)), ((379879/1000000),(568261/1000000)), ((909749/1000000),1)]

def box0 : Box := [((78993/200000),(31657/55000)), ((96567/500000),(359793/1000000)), ((640207/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((326723/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((129559/500000),(31657/55000)), ((10624/15625),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(78993/200000)⟩, ⟨0,1,false,(359793/1000000)⟩, ⟨0,2,true,(640207/1000000)⟩, ⟨1,12,true,(129559/500000)⟩, ⟨2,1,true,(96567/500000)⟩, ⟨2,5,true,(326723/500000)⟩, ⟨3,13,true,(19587/31250)⟩, ⟨4,13,true,(10624/15625)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((78993/200000),(31657/55000)), ((96567/500000),(69469/200000)), ((180571/250000),(874393/1000000)), ((54401/125000),(220/251)), ((216021/500000),(220/251)), ((326723/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((67021/100000),1), ((34023/250000),(31657/55000)), ((379879/1000000),(31657/55000)), ((10624/15625),1)]
def cutGroup1 : List Cut := [⟨5,11,true,(34023/250000)⟩, ⟨6,3,true,(54401/125000)⟩, ⟨7,1,false,(69469/200000)⟩, ⟨7,2,true,(180571/250000)⟩, ⟨8,10,true,(67021/100000)⟩, ⟨9,4,true,(216021/500000)⟩, ⟨10,12,true,(379879/1000000)⟩, ⟨11,2,false,(874393/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((78993/200000),(31657/55000)), ((96567/500000),(69469/200000)), ((180571/250000),(874393/1000000)), ((235483/500000),(707079/1000000)), ((129647/200000),(220/251)), ((326723/500000),(812733/1000000)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((871509/1000000),1), ((34023/250000),(27081/50000)), ((379879/1000000),(31657/55000)), ((909749/1000000),1)]
def cutGroup2 : List Cut := [⟨11,3,true,(235483/500000)⟩, ⟨11,10,true,(871509/1000000)⟩, ⟨11,11,false,(27081/50000)⟩, ⟨12,3,false,(707079/1000000)⟩, ⟨13,13,true,(748413/1000000)⟩, ⟨14,4,true,(129647/200000)⟩, ⟨14,5,false,(812733/1000000)⟩, ⟨14,13,true,(909749/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((78993/200000),(31657/55000)), ((96567/500000),(69469/200000)), ((180571/250000),(874393/1000000)), ((235483/500000),(707079/1000000)), ((129647/200000),(220/251)), ((326723/500000),(812733/1000000)), ((222611/1000000),(130177/250000)), ((20441/125000),(110151/250000)), ((31/251),(220/251)), ((31/251),(220/251)), ((871509/1000000),1), ((34023/250000),(27081/50000)), ((379879/1000000),(31657/55000)), ((909749/1000000),1)]
def cutGroup3 : List Cut := [⟨15,6,false,(102317/125000)⟩, ⟨16,7,true,(20441/125000)⟩, ⟨17,7,false,(32993/50000)⟩, ⟨18,6,false,(799661/1000000)⟩, ⟨19,6,false,(160373/250000)⟩, ⟨20,6,true,(222611/1000000)⟩, ⟨21,6,false,(130177/250000)⟩, ⟨21,7,false,(110151/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((78993/200000),(31657/55000)), ((96567/500000),(69469/200000)), ((180571/250000),(874393/1000000)), ((235483/500000),(707079/1000000)), ((129647/200000),(220/251)), ((326723/500000),(812733/1000000)), ((222611/1000000),(92879/200000)), ((20441/125000),(161343/500000)), ((111301/250000),(864781/1000000)), ((3679/6250),(812733/1000000)), ((871509/1000000),1), ((34023/250000),(27081/50000)), ((379879/1000000),(31657/55000)), ((909749/1000000),1)]
def cutGroup4 : List Cut := [⟨22,8,true,(183789/500000)⟩, ⟨23,9,true,(251859/500000)⟩, ⟨24,8,false,(864781/1000000)⟩, ⟨25,9,false,(812733/1000000)⟩, ⟨26,8,true,(111301/250000)⟩, ⟨27,9,true,(3679/6250)⟩, ⟨28,6,false,(92879/200000)⟩, ⟨28,7,false,(161343/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((78993/200000),(31657/55000)), ((199827/1000000),(69469/200000)), ((180571/250000),(874393/1000000)), ((235483/500000),(707079/1000000)), ((129647/200000),(874393/1000000)), ((326723/500000),(812733/1000000)), ((230881/1000000),(163997/500000)), ((20441/125000),(161343/500000)), ((556777/1000000),(783101/1000000)), ((3679/6250),(812733/1000000)), ((871509/1000000),1), ((68933/500000),(27081/50000)), ((379879/1000000),(31657/55000)), ((909749/1000000),1)]
def cutGroup5 : List Cut := [⟨29,6,true,(230881/1000000)⟩, ⟨30,1,true,(199827/1000000)⟩, ⟨30,6,false,(163997/500000)⟩, ⟨31,8,false,(783101/1000000)⟩, ⟨32,8,true,(28137/62500)⟩, ⟨33,8,true,(556777/1000000)⟩, ⟨34,4,false,(874393/1000000)⟩, ⟨35,11,true,(68933/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((78993/200000),(264319/500000)), ((115839/500000),(69469/200000)), ((180571/250000),(836617/1000000)), ((23637/50000),(707079/1000000)), ((129647/200000),(836617/1000000)), ((326723/500000),(796383/1000000)), ((230881/1000000),(163997/500000)), ((20441/125000),(161343/500000)), ((556777/1000000),(783101/1000000)), ((3679/6250),(812733/1000000)), ((871509/1000000),1), ((68933/500000),(74441/200000)), ((379879/1000000),(568261/1000000)), ((909749/1000000),1)]
def cutGroup6 : List Cut := [⟨36,2,false,(836617/1000000)⟩, ⟨36,3,true,(23637/50000)⟩, ⟨36,11,false,(74441/200000)⟩, ⟨37,4,false,(836617/1000000)⟩, ⟨38,5,false,(796383/1000000)⟩, ⟨38,12,false,(568261/1000000)⟩, ⟨39,0,false,(264319/500000)⟩, ⟨39,1,true,(115839/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨39,5,true,(66271/100000)⟩, ⟨40,3,true,(95793/200000)⟩, ⟨41,3,true,(121043/250000)⟩, ⟨0,0,true,(245813/500000)⟩, ⟨0,1,false,(17127/62500)⟩, ⟨0,2,true,(794263/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state55, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state55, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor2.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor2 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hEHQ hACP hBHP hBPS hCFQ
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
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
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
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  exact coordinate_false p hs hstate55

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rmmmmp
