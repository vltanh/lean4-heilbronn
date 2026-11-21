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

/-! The scalar contradiction of the AB/EF route rmmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmmpmm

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

def facts : List SFact := [Bracket.fact (2,9,7) false, Bracket.fact (2,5,7) false, Bracket.fact (7,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (6,8,0) true, Bracket.fact (4,6,1) false, Bracket.fact (4,6,0) false, Bracket.fact (4,6,9) false, Bracket.fact (7,2,1) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (5,6,3) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (4,6,1) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (5,6,3) true) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨2, .central false, .hull 3, .hull 6, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central false, .hull 3, false, false⟩, ⟨0, .hull 4, .central false, .hull 2, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (6,8,0) true) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨0, .hull 3, .central false, .hull 2, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 2, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
  let tb18 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (7,8,1) false) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht16 (by rfl)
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
  have hf19 : SFact.Holds W (Bracket.fact (2,9,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 9) (W 0) := ⟨Bracket.read_sound (b := (2,9,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (9,0,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 9) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 6) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.abs_small
      rw [sarea_cycle (V 0) (V 1) (V 6)] at hc
      exact hcap.not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,9,7) false
    exact h
  let tb20 := (Bracket.fact (2,9,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (279/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,6⟩
def clause : Clause := [[(1,[23, 56]), (-1,[25, 36]), (-1,[26, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (1,[124, 137]), (-1,[127, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 3 2 5 1 6
def clause : Clause := [[(-1,[125, 36]), (1,[156, 23]), (-1,[126, 35]), (-1,[256, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 3 2 1 6 9
def clause : Clause := [[(-1,[126, 39]), (1,[169, 23]), (-1,[269, 13]), (-1,[129, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (-1,[124, 36]), (1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 9 2 4 5 1
def clause : Clause := [[(-1,[245, 19]), (-1,[145, 29]), (1,[125, 49]), (-1,[124, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [[(-1,[134, 269]), (-1,[149, 236]), (1,[139, 246]), (-1,[349, 126])]]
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
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def terms : SignedPoly := [(1,[(2,3,4)]),(-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := earSupportTerms (4,2,0,9,5) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 0 9 2 3 4 1
def clause : Clause := [[(-1,[234, 19]), (-1,[134, 29]), (1,[124, 39]), (-1,[123, 49])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (1,[136, 24]), (-1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.quad (4,5,9,1) [7] false
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.supportPent (4,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [[(-1,[23, 249]), (1,[24, 239]), (-1,[29, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨1,0,4,6,9⟩
def clause : Clause := [[(1,[14, 169]), (-1,[16, 149]), (-1,[19, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 0 6 2 3 1 9
def clause : Clause := [[(1,[123, 69]), (-1,[139, 26]), (-1,[129, 36]), (-1,[239, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (1,[249, 57]), (-1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨5,2,1,7,9⟩
def clause : Clause := [[(-1,[125, 579]), (-1,[257, 159]), (1,[259, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨2,0,3,4,5⟩
def clause : Clause := [[(-1,[23, 245]), (1,[24, 235]), (-1,[25, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 0 6 2 3 1 7
def clause : Clause := [[(1,[123, 67]), (-1,[137, 26]), (-1,[127, 36]), (-1,[237, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [[(-1,[26]), (-1,[67]), (1,[27]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.supportPent (4,6,0,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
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
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    signed_clause hs C25.terms (by simpa [C25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.1) (by decide +kernel),
    signed_clause hs C26.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C26.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 4 2 0 9 5 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,2,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,2,0) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,0,9) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel),
    support_pent_clause p.domain hs (4,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,6,0,9,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C54.terms (by
      have h := p.upper_area.1
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 49, 31], ⟨56, false, (63/125)⟩⟩, ⟨.polynomial 1, [4, 30, 26], ⟨169, false, (194791/500000)⟩⟩, ⟨.polynomial 2, [2, 20, 18], ⟨157, false, (194791/500000)⟩⟩, ⟨.polynomial 3, [54, 49, 52, 50, 15], ⟨56, true, (75469/500000)⟩⟩, ⟨.polynomial 4, [56, 45, 52, 51, 14], ⟨39, true, (3269/15625)⟩⟩, ⟨.polynomial 5, [54, 0, 53, 51, 17], ⟨69, true, (104761/1000000)⟩⟩, ⟨.polynomial 6, [53, 46, 52, 48, 5], ⟨13, true, (3819/40000)⟩⟩, ⟨.polynomial 7, [44, 29, 42, 31, 9], ⟨234, true, (11851/125000)⟩⟩]
def state0 : List Endpoint := [⟨234, true, (11851/125000)⟩, ⟨13, true, (3819/40000)⟩, ⟨69, true, (104761/1000000)⟩, ⟨39, true, (3269/15625)⟩, ⟨56, true, (75469/500000)⟩, ⟨157, false, (194791/500000)⟩, ⟨169, false, (194791/500000)⟩, ⟨56, false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [42, 24, 41, 26, 8], ⟨247, true, (22731/200000)⟩⟩, ⟨.polynomial 9, [46, 25, 37, 33, 15], ⟨137, true, (164701/1000000)⟩⟩, ⟨.polynomial 10, [47, 24, 37, 30, 14], ⟨139, true, (85997/500000)⟩⟩, ⟨.polynomial 11, [44, 25, 38, 30, 15], ⟨149, true, (17471/125000)⟩⟩, ⟨.polynomial 12, [44, 58, 41, 59, 43, 5, 24], ⟨156, true, (6857/40000)⟩⟩, ⟨.polynomial 13, [42, 8, 38, 6, 40, 59, 25], ⟨169, true, (125247/1000000)⟩⟩, ⟨.polynomial 14, [6, 54, 38, 63, 47, 60, 22], ⟨46, true, (13297/100000)⟩⟩, ⟨.polynomial 15, [49, 53, 34, 63, 48, 56, 19], ⟨49, true, (85341/500000)⟩⟩]
def state1 : List Endpoint := [⟨49, true, (85341/500000)⟩, ⟨46, true, (13297/100000)⟩, ⟨169, true, (125247/1000000)⟩, ⟨156, true, (6857/40000)⟩, ⟨149, true, (17471/125000)⟩, ⟨139, true, (85997/500000)⟩, ⟨137, true, (164701/1000000)⟩, ⟨247, true, (22731/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [40, 41, 4, 52, 37, 45, 17], ⟨246, true, (99341/1000000)⟩⟩, ⟨.polynomial 17, [50, 30, 5, 47, 44, 35, 14], ⟨249, true, (201283/1000000)⟩⟩, ⟨.polynomial 18, [54, 57, 64, 46, 67, 8, 30], ⟨167, true, (28791/250000)⟩⟩, ⟨.polynomial 19, [68, 15, 50], ⟨25, true, (168469/500000)⟩⟩, ⟨.polynomial 20, [69, 14, 45], ⟨29, true, (290761/1000000)⟩⟩, ⟨.polynomial 21, [12, 51, 39], ⟨245, true, (59931/200000)⟩⟩, ⟨.polynomial 22, [53, 51, 9], ⟨125, true, (14297/40000)⟩⟩, ⟨.polynomial 23, [52, 49, 4], ⟨127, true, (75291/250000)⟩⟩]
def state2 : List Endpoint := [⟨127, true, (75291/250000)⟩, ⟨125, true, (14297/40000)⟩, ⟨245, true, (59931/200000)⟩, ⟨29, true, (290761/1000000)⟩, ⟨25, true, (168469/500000)⟩, ⟨167, true, (28791/250000)⟩, ⟨249, true, (201283/1000000)⟩, ⟨246, true, (99341/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [53, 49, 10], ⟨129, true, (311247/1000000)⟩⟩, ⟨.polynomial 25, [77], ⟨234, true, (279/1000)⟩⟩, ⟨.polynomial 26, [], ⟨459, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [39, 63, 73, 76, 7, 74], ⟨56, true, (163371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,9, true⟩, [40, 64, 74, 77, 7, 23], ⟨69, true, (26821/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,4, true⟩, [41, 65, 75, 78, 40, 3], ⟨246, false, (334013/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [42, 66, 76, 79, 74, 63, 54], ⟨146, true, (23523/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [43, 67, 77, 80, 73, 8, 51], ⟨156, true, (44171/200000)⟩⟩]
def state3 : List Endpoint := [⟨156, true, (44171/200000)⟩, ⟨146, true, (23523/100000)⟩, ⟨246, false, (334013/1000000)⟩, ⟨69, true, (26821/250000)⟩, ⟨56, true, (163371/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨129, true, (311247/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [44, 68, 78, 81, 71, 8, 22], ⟨167, true, (153053/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [45, 69, 79, 82, 71, 8, 22], ⟨169, true, (156781/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, true⟩, [45, 17, 19, 83, 43, 41], ⟨456, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,5, false⟩, [38, 1, 60, 64, 45, 77, 76], ⟨56, false, (436973/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [39, 2, 61, 65, 69, 18], ⟨246, true, (50549/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [37, 52, 53, 55, 15, 70], ⟨247, true, (1828/15625)⟩⟩, ⟨.polynomial 27, [16, 11], ⟨249, true, (129657/500000)⟩⟩, ⟨.polynomial 0, [88, 11, 70], ⟨25, true, (349371/1000000)⟩⟩]
def state4 : List Endpoint := [⟨25, true, (349371/1000000)⟩, ⟨249, true, (129657/500000)⟩, ⟨247, true, (1828/15625)⟩, ⟨246, true, (50549/500000)⟩, ⟨56, false, (436973/1000000)⟩, ⟨456, false, (597/1000)⟩, ⟨169, true, (156781/1000000)⟩, ⟨167, true, (153053/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨25, true, (349371/1000000)⟩, ⟨249, true, (129657/500000)⟩, ⟨247, true, (1828/15625)⟩, ⟨246, true, (50549/500000)⟩, ⟨56, false, (436973/1000000)⟩, ⟨456, false, (597/1000)⟩, ⟨169, true, (156781/1000000)⟩, ⟨167, true, (153053/1000000)⟩, ⟨156, true, (44171/200000)⟩, ⟨146, true, (23523/100000)⟩, ⟨246, false, (334013/1000000)⟩, ⟨69, true, (26821/250000)⟩, ⟨459, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨49, true, (85341/500000)⟩, ⟨157, false, (194791/500000)⟩, ⟨169, false, (194791/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 24, 37, 38, 40, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 69, 70, 71, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 92] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 28, [56, 11, 38], ⟨29, true, (73321/250000)⟩⟩, ⟨.polynomial 29, [3, 42, 32], ⟨245, true, (18937/62500)⟩⟩, ⟨.polynomial 30, [5, 42, 11], ⟨124, true, (26833/62500)⟩⟩, ⟨.polynomial 31, [45, 43, 11], ⟨125, true, (81371/200000)⟩⟩, ⟨.polynomial 32, [44, 43, 11], ⟨127, true, (339053/1000000)⟩⟩, ⟨.polynomial 1, [45, 43, 11], ⟨129, true, (342781/1000000)⟩⟩, ⟨.polynomial 3, [6, 60, 62, 61, 32], ⟨56, true, (166039/1000000)⟩⟩, ⟨.polynomial 4, [65, 56, 6, 62, 31], ⟨39, true, (109001/500000)⟩⟩]
def state5 : List Endpoint := [⟨39, true, (109001/500000)⟩, ⟨56, true, (166039/1000000)⟩, ⟨129, true, (342781/1000000)⟩, ⟨127, true, (339053/1000000)⟩, ⟨125, true, (81371/200000)⟩, ⟨124, true, (26833/62500)⟩, ⟨245, true, (18937/62500)⟩, ⟨29, true, (73321/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 5, [64, 0, 7, 62, 34], ⟨69, true, (109711/1000000)⟩⟩, ⟨.polynomial 6, [64, 57, 63, 59, 13], ⟨13, true, (2753/25000)⟩⟩, ⟨.polynomial 33, [7, 48, 11, 50, 28], ⟨246, true, (111267/1000000)⟩⟩, ⟨.polynomial 8, [9, 40, 8, 42, 28], ⟨247, true, (4733/40000)⟩⟩, ⟨.polynomial 9, [57, 41, 7, 49, 33], ⟨137, true, (9689/50000)⟩⟩, ⟨.polynomial 11, [10, 41, 7, 45, 32], ⟨149, true, (161513/1000000)⟩⟩, ⟨.polynomial 34, [27, 60, 51, 13, 59, 28, 35], ⟨39, true, (56487/250000)⟩⟩, ⟨.polynomial 35, [5, 4, 63, 28, 69, 12, 40], ⟨136, true, (113227/1000000)⟩⟩]
def state6 : List Endpoint := [⟨136, true, (113227/1000000)⟩, ⟨39, true, (56487/250000)⟩, ⟨149, true, (161513/1000000)⟩, ⟨137, true, (9689/50000)⟩, ⟨247, true, (4733/40000)⟩, ⟨246, true, (111267/1000000)⟩, ⟨13, true, (2753/25000)⟩, ⟨69, true, (109711/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 16, [53, 54, 2, 60, 50, 56, 26], ⟨139, true, (211273/1000000)⟩⟩, ⟨.polynomial 17, [14, 44, 3, 58, 11, 48, 37], ⟨157, true, (99061/1000000)⟩⟩, ⟨.polynomial 19, [74, 11, 60], ⟨25, true, (352039/1000000)⟩⟩, ⟨.polynomial 20, [75, 10, 57], ⟨29, true, (295711/1000000)⟩⟩, ⟨.polynomial 36, [64, 60, 4], ⟨123, true, (299227/1000000)⟩⟩, ⟨.polynomial 21, [9, 62, 52], ⟨245, true, (12173/40000)⟩⟩, ⟨.polynomial 37, [11, 62, 31], ⟨124, true, (439497/1000000)⟩⟩, ⟨.polynomial 38, [35], ⟨149, true, (1/5)⟩⟩]
def state7 : List Endpoint := [⟨149, true, (1/5)⟩, ⟨124, true, (439497/1000000)⟩, ⟨245, true, (12173/40000)⟩, ⟨123, true, (299227/1000000)⟩, ⟨29, true, (295711/1000000)⟩, ⟨25, true, (352039/1000000)⟩, ⟨157, true, (99061/1000000)⟩, ⟨139, true, (211273/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 39, [77, 36], ⟨49, true, (21109/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [51, 69, 79, 81, 6, 80], ⟨56, true, (166611/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,9, true⟩, [52, 70, 80, 82, 6, 11], ⟨69, true, (111937/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [53, 71, 81, 83, 79, 4, 64], ⟨146, true, (119233/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [54, 72, 82, 84, 78, 24, 61], ⟨156, true, (115731/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [55, 73, 83, 85, 76, 24, 16], ⟨167, true, (167423/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [56, 74, 84, 86, 76, 24, 13], ⟨169, true, (21497/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [49, 0, 69, 71, 8, 32], ⟨246, true, (11291/100000)⟩⟩]
def state8 : List Endpoint := [⟨246, true, (11291/100000)⟩, ⟨169, true, (21497/125000)⟩, ⟨167, true, (167423/1000000)⟩, ⟨156, true, (115731/500000)⟩, ⟨146, true, (119233/500000)⟩, ⟨69, true, (111937/1000000)⟩, ⟨56, true, (166611/1000000)⟩, ⟨49, true, (21109/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨246, true, (11291/100000)⟩, ⟨169, true, (21497/125000)⟩, ⟨167, true, (167423/1000000)⟩, ⟨156, true, (115731/500000)⟩, ⟨146, true, (119233/500000)⟩, ⟨69, true, (111937/1000000)⟩, ⟨56, true, (166611/1000000)⟩, ⟨49, true, (21109/100000)⟩, ⟨149, true, (1/5)⟩, ⟨124, true, (439497/1000000)⟩, ⟨245, true, (12173/40000)⟩, ⟨123, true, (299227/1000000)⟩, ⟨157, true, (99061/1000000)⟩, ⟨13, true, (2753/25000)⟩, ⟨456, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨157, false, (194791/500000)⟩, ⟨169, false, (194791/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 22, 37, 44, 45, 47, 48, 49, 50, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 86, 87, 88, 89, 90] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [19, 12, 29, 31, 10, 9], ⟨247, true, (120183/1000000)⟩⟩, ⟨.polynomial 27, [11, 16], ⟨249, true, (52671/200000)⟩⟩, ⟨.polynomial 0, [53, 8, 42], ⟨25, true, (352611/1000000)⟩⟩, ⟨.polynomial 28, [54, 8, 39], ⟨29, true, (297937/1000000)⟩⟩, ⟨.polynomial 29, [3, 43, 35], ⟨245, true, (306183/1000000)⟩⟩, ⟨.polynomial 30, [5, 43, 9], ⟨124, true, (55547/125000)⟩⟩, ⟨.polynomial 31, [46, 44, 9], ⟨125, true, (208731/500000)⟩⟩, ⟨.polynomial 32, [45, 44, 9], ⟨127, true, (353423/1000000)⟩⟩]
def state9 : List Endpoint := [⟨127, true, (353423/1000000)⟩, ⟨125, true, (208731/500000)⟩, ⟨124, true, (55547/125000)⟩, ⟨245, true, (306183/1000000)⟩, ⟨29, true, (297937/1000000)⟩, ⟨25, true, (352611/1000000)⟩, ⟨249, true, (52671/200000)⟩, ⟨247, true, (120183/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 1, [46, 44, 9], ⟨129, true, (44747/125000)⟩⟩, ⟨.polynomial 3, [6, 58, 60, 59, 35], ⟨56, true, (83367/500000)⟩⟩, ⟨.polynomial 40, [63, 8, 6, 26, 35], ⟨239, true, (226957/1000000)⟩⟩, ⟨.polynomial 33, [5, 47, 9, 49, 31], ⟨246, true, (7147/62500)⟩⟩, ⟨.polynomial 8, [7, 41, 6, 43, 31], ⟨247, true, (15159/125000)⟩⟩, ⟨.polynomial 41, [58, 21, 56, 17, 31], ⟨14, true, (104669/1000000)⟩⟩, ⟨.polynomial 9, [25, 43, 6, 49, 36], ⟨137, true, (50721/250000)⟩⟩, ⟨.polynomial 42, [26, 23, 6, 50, 37], ⟨139, true, (120809/500000)⟩⟩]
def state10 : List Endpoint := [⟨139, true, (120809/500000)⟩, ⟨137, true, (50721/250000)⟩, ⟨14, true, (104669/1000000)⟩, ⟨247, true, (15159/125000)⟩, ⟨246, true, (7147/62500)⟩, ⟨239, true, (226957/1000000)⟩, ⟨56, true, (83367/500000)⟩, ⟨129, true, (44747/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 14, [32, 61, 51, 67, 10, 65, 40], ⟨46, true, (161737/1000000)⟩⟩, ⟨.polynomial 43, [1, 68, 8, 66, 6, 62, 41], ⟨69, true, (11647/100000)⟩⟩, ⟨.polynomial 34, [34, 61, 53, 14, 29, 25, 40], ⟨39, true, (49187/200000)⟩⟩, ⟨.polynomial 35, [32, 7, 64, 35, 68, 13, 44], ⟨136, true, (28937/250000)⟩⟩, ⟨.polynomial 17, [14, 47, 28, 59, 11, 51, 41], ⟨157, true, (53177/500000)⟩⟩, ⟨.polynomial 19, [72, 11, 61], ⟨25, true, (176367/500000)⟩⟩, ⟨.polynomial 20, [73, 4, 58], ⟨29, true, (30247/100000)⟩⟩, ⟨.polynomial 36, [65, 61, 3], ⟨123, true, (75437/250000)⟩⟩]
def state11 : List Endpoint := [⟨123, true, (75437/250000)⟩, ⟨29, true, (30247/100000)⟩, ⟨25, true, (176367/500000)⟩, ⟨157, true, (53177/500000)⟩, ⟨136, true, (28937/250000)⟩, ⟨39, true, (49187/200000)⟩, ⟨69, true, (11647/100000)⟩, ⟨46, true, (161737/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 21, [11, 63, 55], ⟨245, true, (38409/125000)⟩⟩, ⟨.polynomial 37, [13, 63, 29], ⟨124, true, (222909/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [52, 68, 75, 77, 4, 76], ⟨56, true, (4169/25000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,9, true⟩, [53, 69, 76, 78, 4, 8], ⟨69, true, (29419/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [54, 70, 77, 79, 14, 2, 63], ⟨146, true, (61621/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [55, 71, 78, 80, 77, 16, 63], ⟨467, true, (49533/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [56, 72, 79, 81, 77, 23, 62], ⟨156, true, (116869/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [57, 73, 80, 82, 75, 23, 16], ⟨167, true, (8623/50000)⟩⟩]
def state12 : List Endpoint := [⟨167, true, (8623/50000)⟩, ⟨156, true, (116869/500000)⟩, ⟨467, true, (49533/500000)⟩, ⟨146, true, (61621/250000)⟩, ⟨69, true, (29419/250000)⟩, ⟨56, true, (4169/25000)⟩, ⟨124, true, (222909/500000)⟩, ⟨245, true, (38409/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [58, 74, 81, 83, 75, 23, 16], ⟨169, true, (45437/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [53, 0, 69, 71, 7, 31], ⟨246, true, (22917/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [54, 1, 70, 72, 73, 13, 61], ⟨567, true, (95157/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [54, 14, 64, 66, 10, 9], ⟨247, true, (1521/12500)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [50, 1, 6, 67, 22, 83, 81], ⟨17, true, (94859/1000000)⟩⟩, ⟨.polynomial 27, [12, 52], ⟨249, true, (53181/200000)⟩⟩, ⟨.polynomial 44, [89, 21, 4], ⟨24, true, (184661/500000)⟩⟩, ⟨.polynomial 0, [90, 12, 79], ⟨25, true, (8819/25000)⟩⟩]
def state13 : List Endpoint := [⟨25, true, (8819/25000)⟩, ⟨24, true, (184661/500000)⟩, ⟨249, true, (53181/200000)⟩, ⟨17, true, (94859/1000000)⟩, ⟨247, true, (1521/12500)⟩, ⟨567, true, (95157/1000000)⟩, ⟨246, true, (22917/200000)⟩, ⟨169, true, (45437/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨25, true, (8819/25000)⟩, ⟨24, true, (184661/500000)⟩, ⟨249, true, (53181/200000)⟩, ⟨17, true, (94859/1000000)⟩, ⟨247, true, (1521/12500)⟩, ⟨246, true, (22917/200000)⟩, ⟨169, true, (45437/250000)⟩, ⟨167, true, (8623/50000)⟩, ⟨156, true, (116869/500000)⟩, ⟨146, true, (61621/250000)⟩, ⟨69, true, (29419/250000)⟩, ⟨123, true, (75437/250000)⟩, ⟨49, true, (21109/100000)⟩, ⟨149, true, (1/5)⟩, ⟨13, true, (2753/25000)⟩, ⟨456, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨157, false, (194791/500000)⟩, ⟨169, false, (194791/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 16, 47, 48, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 28, [51, 10, 37], ⟨29, true, (75919/250000)⟩⟩, ⟨.polynomial 29, [5, 41, 33], ⟨245, true, (1923/6250)⟩⟩, ⟨.polynomial 30, [7, 41, 11], ⟨124, true, (454069/1000000)⟩⟩, ⟨.polynomial 31, [44, 42, 11], ⟨125, true, (209869/500000)⟩⟩, ⟨.polynomial 32, [43, 42, 11], ⟨127, true, (17923/50000)⟩⟩, ⟨.polynomial 1, [44, 42, 11], ⟨129, true, (91937/250000)⟩⟩, ⟨.polynomial 3, [6, 55, 57, 56, 33], ⟨56, true, (83383/500000)⟩⟩, ⟨.polynomial 40, [60, 9, 6, 24, 33], ⟨239, true, (57577/250000)⟩⟩]
def state14 : List Endpoint := [⟨239, true, (57577/250000)⟩, ⟨56, true, (83383/500000)⟩, ⟨129, true, (91937/250000)⟩, ⟨127, true, (17923/50000)⟩, ⟨125, true, (209869/500000)⟩, ⟨124, true, (454069/1000000)⟩, ⟨245, true, (1923/6250)⟩, ⟨29, true, (75919/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 33, [5, 45, 10, 47, 29], ⟨246, true, (11633/100000)⟩⟩, ⟨.polynomial 8, [7, 39, 6, 41, 29], ⟨247, true, (3077/25000)⟩⟩, ⟨.polynomial 41, [55, 23, 54, 19, 29], ⟨14, true, (106583/1000000)⟩⟩, ⟨.polynomial 9, [22, 41, 6, 47, 34], ⟨137, true, (205591/1000000)⟩⟩, ⟨.polynomial 42, [23, 25, 6, 48, 35], ⟨139, true, (9877/40000)⟩⟩, ⟨.polynomial 14, [30, 58, 49, 64, 10, 62, 38], ⟨46, true, (163103/1000000)⟩⟩, ⟨.polynomial 43, [1, 65, 8, 63, 6, 59, 39], ⟨69, true, (119067/1000000)⟩⟩, ⟨.polynomial 35, [29, 6, 60, 32, 64, 12, 41], ⟨136, true, (11737/100000)⟩⟩]
def state15 : List Endpoint := [⟨136, true, (11737/100000)⟩, ⟨69, true, (119067/1000000)⟩, ⟨46, true, (163103/1000000)⟩, ⟨139, true, (9877/40000)⟩, ⟨137, true, (205591/1000000)⟩, ⟨14, true, (106583/1000000)⟩, ⟨247, true, (3077/25000)⟩, ⟨246, true, (11633/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 45, [17, 44, 28, 56, 15, 48, 38], ⟨57, true, (18761/200000)⟩⟩, ⟨.polynomial 17, [14, 45, 30, 57, 11, 49, 39], ⟨157, true, (108419/1000000)⟩⟩, ⟨.polynomial 19, [69, 11, 59], ⟨25, true, (176383/500000)⟩⟩, ⟨.polynomial 20, [70, 4, 56], ⟨29, true, (305067/1000000)⟩⟩, ⟨.polynomial 46, [68, 3, 52], ⟨45, true, (55961/200000)⟩⟩, ⟨.polynomial 36, [64, 60, 5], ⟨123, true, (30337/100000)⟩⟩, ⟨.polynomial 21, [12, 62, 54], ⟨245, true, (7727/25000)⟩⟩, ⟨.polynomial 37, [14, 62, 32], ⟨124, true, (227907/500000)⟩⟩]
def state16 : List Endpoint := [⟨124, true, (227907/500000)⟩, ⟨245, true, (7727/25000)⟩, ⟨123, true, (30337/100000)⟩, ⟨45, true, (55961/200000)⟩, ⟨29, true, (305067/1000000)⟩, ⟨25, true, (176383/500000)⟩, ⟨157, true, (108419/1000000)⟩, ⟨57, true, (18761/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 39, [3, 40], ⟨49, true, (211699/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [52, 68, 74, 76, 6, 75], ⟨56, true, (166767/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [53, 69, 75, 77, 15, 2, 62], ⟨146, true, (249721/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [54, 70, 76, 78, 75, 17, 62], ⟨467, true, (49727/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [55, 71, 77, 79, 75, 24, 61], ⟨156, true, (117113/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [56, 72, 78, 80, 32, 24, 17], ⟨167, true, (175183/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [57, 73, 79, 81, 74, 24, 17], ⟨169, true, (23123/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [52, 0, 68, 70, 7, 33], ⟨246, true, (29153/250000)⟩⟩]
def state17 : List Endpoint := [⟨246, true, (29153/250000)⟩, ⟨169, true, (23123/125000)⟩, ⟨167, true, (175183/1000000)⟩, ⟨156, true, (117113/500000)⟩, ⟨467, true, (49727/500000)⟩, ⟨146, true, (249721/1000000)⟩, ⟨56, true, (166767/1000000)⟩, ⟨49, true, (211699/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [53, 1, 69, 71, 72, 14, 60], ⟨567, true, (95491/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [53, 15, 63, 65, 10, 9], ⟨247, true, (30897/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [49, 1, 6, 66, 23, 81, 79], ⟨17, true, (23793/250000)⟩⟩, ⟨.polynomial 27, [12, 51], ⟨249, true, (26747/100000)⟩⟩, ⟨.polynomial 44, [87, 22, 4], ⟨24, true, (74543/200000)⟩⟩, ⟨.polynomial 0, [88, 11, 78], ⟨25, true, (352767/1000000)⟩⟩, ⟨.polynomial 29, [4, 78, 70], ⟨245, true, (77397/250000)⟩⟩, ⟨.polynomial 30, [7, 78, 12], ⟨124, true, (459333/1000000)⟩⟩]
def state18 : List Endpoint := [⟨124, true, (459333/1000000)⟩, ⟨245, true, (77397/250000)⟩, ⟨25, true, (352767/1000000)⟩, ⟨24, true, (74543/200000)⟩, ⟨249, true, (26747/100000)⟩, ⟨17, true, (23793/250000)⟩, ⟨247, true, (30897/250000)⟩, ⟨567, true, (95491/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨124, true, (459333/1000000)⟩, ⟨245, true, (77397/250000)⟩, ⟨25, true, (352767/1000000)⟩, ⟨24, true, (74543/200000)⟩, ⟨249, true, (26747/100000)⟩, ⟨17, true, (23793/250000)⟩, ⟨169, true, (23123/125000)⟩, ⟨167, true, (175183/1000000)⟩, ⟨156, true, (117113/500000)⟩, ⟨146, true, (249721/1000000)⟩, ⟨49, true, (211699/1000000)⟩, ⟨123, true, (30337/100000)⟩, ⟨29, true, (305067/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨13, true, (2753/25000)⟩, ⟨456, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨157, false, (194791/500000)⟩, ⟨169, false, (194791/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 9, 10, 11, 13, 15, 18, 20, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 31, [41, 39, 8], ⟨125, true, (210113/500000)⟩⟩, ⟨.polynomial 32, [40, 39, 8], ⟨127, true, (361183/1000000)⟩⟩, ⟨.polynomial 1, [41, 39, 8], ⟨129, true, (46373/125000)⟩⟩, ⟨.polynomial 40, [55, 7, 15, 20, 29], ⟨239, true, (14469/62500)⟩⟩, ⟨.polynomial 33, [4, 41, 8, 43, 25], ⟨246, true, (117433/1000000)⟩⟩, ⟨.polynomial 8, [6, 35, 5, 37, 25], ⟨247, true, (62119/500000)⟩⟩, ⟨.polynomial 41, [51, 19, 50, 15, 25], ⟨14, true, (26839/250000)⟩⟩, ⟨.polynomial 9, [18, 37, 5, 43, 30], ⟨137, true, (207081/1000000)⟩⟩]
def state19 : List Endpoint := [⟨137, true, (207081/1000000)⟩, ⟨14, true, (26839/250000)⟩, ⟨247, true, (62119/500000)⟩, ⟨246, true, (117433/1000000)⟩, ⟨239, true, (14469/62500)⟩, ⟨129, true, (46373/125000)⟩, ⟨127, true, (361183/1000000)⟩, ⟨125, true, (210113/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 42, [19, 21, 5, 44, 31], ⟨139, true, (124431/500000)⟩⟩, ⟨.polynomial 14, [26, 54, 45, 59, 9, 58, 34], ⟨46, true, (40961/250000)⟩⟩, ⟨.polynomial 43, [1, 60, 7, 59, 6, 55, 35], ⟨69, true, (29991/250000)⟩⟩, ⟨.polynomial 35, [25, 6, 56, 28, 60, 11, 37], ⟨136, true, (7391/62500)⟩⟩, ⟨.polynomial 45, [15, 40, 22, 52, 24, 44, 34], ⟨57, true, (94377/1000000)⟩⟩, ⟨.polynomial 17, [13, 41, 26, 53, 10, 45, 35], ⟨157, true, (109321/1000000)⟩⟩, ⟨.polynomial 20, [64, 3, 51], ⟨29, true, (76491/250000)⟩⟩, ⟨.polynomial 46, [63, 2, 47], ⟨45, true, (280377/1000000)⟩⟩]
def state20 : List Endpoint := [⟨45, true, (280377/1000000)⟩, ⟨29, true, (76491/250000)⟩, ⟨157, true, (109321/1000000)⟩, ⟨57, true, (94377/1000000)⟩, ⟨136, true, (7391/62500)⟩, ⟨69, true, (29991/250000)⟩, ⟨46, true, (40961/250000)⟩, ⟨139, true, (124431/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 36, [59, 55, 4], ⟨123, true, (4754/15625)⟩⟩, ⟨.polynomial 21, [11, 57, 49], ⟨245, true, (155119/500000)⟩⟩, ⟨.polynomial 37, [13, 57, 27], ⟨124, true, (230077/500000)⟩⟩, ⟨.polynomial 39, [3, 35], ⟨49, true, (53033/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [47, 63, 69, 70, 13, 1, 56], ⟨146, true, (125547/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [48, 64, 70, 71, 69, 15, 56], ⟨467, true, (99703/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [49, 65, 71, 72, 69, 21, 55], ⟨156, true, (234331/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [50, 66, 72, 73, 28, 21, 15], ⟨167, true, (35253/200000)⟩⟩]
def state21 : List Endpoint := [⟨167, true, (35253/200000)⟩, ⟨156, true, (234331/1000000)⟩, ⟨467, true, (99703/1000000)⟩, ⟨146, true, (125547/500000)⟩, ⟨49, true, (53033/250000)⟩, ⟨124, true, (230077/500000)⟩, ⟨245, true, (155119/500000)⟩, ⟨123, true, (4754/15625)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [51, 67, 73, 74, 68, 21, 15], ⟨169, true, (93047/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [46, 0, 62, 64, 6, 29], ⟨246, true, (58783/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [47, 1, 63, 65, 66, 12, 54], ⟨567, true, (95637/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [47, 13, 57, 59, 9, 8], ⟨247, true, (31119/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [43, 1, 6, 60, 21, 75, 73], ⟨17, true, (95299/1000000)⟩⟩, ⟨.polynomial 27, [11, 45], ⟨249, true, (33559/125000)⟩⟩, ⟨.polynomial 44, [80, 20, 4], ⟨24, true, (37441/100000)⟩⟩, ⟨.polynomial 29, [3, 71, 63], ⟨245, true, (77619/250000)⟩⟩]
def state22 : List Endpoint := [⟨245, true, (77619/250000)⟩, ⟨24, true, (37441/100000)⟩, ⟨249, true, (33559/125000)⟩, ⟨17, true, (95299/1000000)⟩, ⟨247, true, (31119/250000)⟩, ⟨567, true, (95637/1000000)⟩, ⟨246, true, (58783/500000)⟩, ⟨169, true, (93047/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨245, true, (77619/250000)⟩, ⟨24, true, (37441/100000)⟩, ⟨249, true, (33559/125000)⟩, ⟨17, true, (95299/1000000)⟩, ⟨246, true, (58783/500000)⟩, ⟨169, true, (93047/500000)⟩, ⟨167, true, (35253/200000)⟩, ⟨156, true, (234331/1000000)⟩, ⟨146, true, (125547/500000)⟩, ⟨49, true, (53033/250000)⟩, ⟨123, true, (4754/15625)⟩, ⟨29, true, (76491/250000)⟩, ⟨25, true, (352767/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨13, true, (2753/25000)⟩, ⟨456, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨157, false, (194791/500000)⟩, ⟨169, false, (194791/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 6, 7, 8, 9, 11, 12, 15, 17, 34, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 30, [4, 39, 8], ⟨124, true, (23083/50000)⟩⟩, ⟨.polynomial 31, [42, 40, 8], ⟨125, true, (420331/1000000)⟩⟩, ⟨.polynomial 32, [41, 40, 8], ⟨127, true, (72453/200000)⟩⟩, ⟨.polynomial 1, [42, 40, 8], ⟨129, true, (186047/500000)⟩⟩, ⟨.polynomial 40, [56, 6, 15, 21, 30], ⟨239, true, (232271/1000000)⟩⟩, ⟨.polynomial 33, [4, 42, 7, 44, 26], ⟨246, true, (117971/1000000)⟩⟩, ⟨.polynomial 8, [6, 36, 5, 38, 26], ⟨247, true, (62379/500000)⟩⟩, ⟨.polynomial 41, [52, 20, 51, 15, 26], ⟨14, true, (107683/1000000)⟩⟩]
def state23 : List Endpoint := [⟨14, true, (107683/1000000)⟩, ⟨247, true, (62379/500000)⟩, ⟨246, true, (117971/1000000)⟩, ⟨239, true, (232271/1000000)⟩, ⟨129, true, (186047/500000)⟩, ⟨127, true, (72453/200000)⟩, ⟨125, true, (420331/1000000)⟩, ⟨124, true, (23083/50000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 9, [18, 38, 5, 44, 31], ⟨137, true, (207699/1000000)⟩⟩, ⟨.polynomial 42, [19, 22, 5, 45, 32], ⟨139, true, (249601/1000000)⟩⟩, ⟨.polynomial 14, [27, 55, 46, 60, 9, 59, 35], ⟨46, true, (41043/250000)⟩⟩, ⟨.polynomial 43, [1, 61, 7, 60, 6, 56, 36], ⟨69, true, (120333/1000000)⟩⟩, ⟨.polynomial 35, [26, 6, 57, 29, 61, 11, 38], ⟨136, true, (23731/200000)⟩⟩, ⟨.polynomial 45, [14, 41, 22, 53, 24, 45, 35], ⟨57, true, (47349/500000)⟩⟩, ⟨.polynomial 17, [13, 42, 27, 54, 10, 46, 36], ⟨157, true, (21937/200000)⟩⟩, ⟨.polynomial 20, [65, 3, 52], ⟨29, true, (306333/1000000)⟩⟩]
def state24 : List Endpoint := [⟨29, true, (306333/1000000)⟩, ⟨157, true, (21937/200000)⟩, ⟨57, true, (47349/500000)⟩, ⟨136, true, (23731/200000)⟩, ⟨69, true, (120333/1000000)⟩, ⟨46, true, (41043/250000)⟩, ⟨139, true, (249601/1000000)⟩, ⟨137, true, (207699/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 46, [64, 2, 48], ⟨45, true, (140349/500000)⟩⟩, ⟨.polynomial 36, [60, 56, 4], ⟨123, true, (60931/200000)⟩⟩, ⟨.polynomial 21, [11, 58, 50], ⟨245, true, (155379/500000)⟩⟩, ⟨.polynomial 37, [13, 58, 27], ⟨124, true, (92413/200000)⟩⟩, ⟨.polynomial 39, [3, 36], ⟨49, true, (1699/8000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [48, 64, 70, 71, 13, 1, 57], ⟨146, true, (25169/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [49, 65, 71, 72, 70, 15, 57], ⟨467, true, (49907/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [50, 66, 72, 73, 70, 21, 56], ⟨156, true, (234353/1000000)⟩⟩]
def state25 : List Endpoint := [⟨156, true, (234353/1000000)⟩, ⟨467, true, (49907/500000)⟩, ⟨146, true, (25169/100000)⟩, ⟨49, true, (1699/8000)⟩, ⟨124, true, (92413/200000)⟩, ⟨245, true, (155379/500000)⟩, ⟨123, true, (60931/200000)⟩, ⟨45, true, (140349/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [51, 67, 73, 74, 27, 21, 15], ⟨167, true, (176703/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [52, 68, 74, 75, 69, 21, 15], ⟨169, true, (186491/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [47, 0, 63, 65, 6, 28], ⟨246, true, (29509/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [48, 1, 64, 66, 67, 12, 55], ⟨567, true, (19139/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [48, 13, 58, 60, 9, 8], ⟨247, true, (124869/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [44, 1, 6, 61, 21, 76, 74], ⟨17, true, (95353/1000000)⟩⟩, ⟨.polynomial 27, [11, 46], ⟨249, true, (134461/500000)⟩⟩, ⟨.polynomial 44, [81, 20, 4], ⟨24, true, (46901/125000)⟩⟩]
def state26 : List Endpoint := [⟨24, true, (46901/125000)⟩, ⟨249, true, (134461/500000)⟩, ⟨17, true, (95353/1000000)⟩, ⟨247, true, (124869/1000000)⟩, ⟨567, true, (19139/200000)⟩, ⟨246, true, (29509/250000)⟩, ⟨169, true, (186491/1000000)⟩, ⟨167, true, (176703/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨24, true, (46901/125000)⟩, ⟨249, true, (134461/500000)⟩, ⟨17, true, (95353/1000000)⟩, ⟨247, true, (124869/1000000)⟩, ⟨246, true, (29509/250000)⟩, ⟨169, true, (186491/1000000)⟩, ⟨167, true, (176703/1000000)⟩, ⟨156, true, (234353/1000000)⟩, ⟨146, true, (25169/100000)⟩, ⟨49, true, (1699/8000)⟩, ⟨123, true, (60931/200000)⟩, ⟨29, true, (306333/1000000)⟩, ⟨25, true, (352767/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨13, true, (2753/25000)⟩, ⟨456, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨157, false, (194791/500000)⟩, ⟨169, false, (194791/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 14, 16, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 29, [3, 40, 32], ⟨245, true, (310869/1000000)⟩⟩, ⟨.polynomial 30, [5, 40, 9], ⟨124, true, (231363/500000)⟩⟩, ⟨.polynomial 31, [43, 41, 9], ⟨125, true, (420353/1000000)⟩⟩, ⟨.polynomial 32, [42, 41, 9], ⟨127, true, (362703/1000000)⟩⟩, ⟨.polynomial 1, [43, 41, 9], ⟨129, true, (372491/1000000)⟩⟩, ⟨.polynomial 40, [57, 6, 16, 22, 31], ⟨239, true, (232603/1000000)⟩⟩, ⟨.polynomial 33, [4, 43, 7, 45, 27], ⟨246, true, (14777/125000)⟩⟩, ⟨.polynomial 8, [6, 37, 5, 39, 27], ⟨247, true, (62497/500000)⟩⟩]
def state27 : List Endpoint := [⟨247, true, (62497/500000)⟩, ⟨246, true, (14777/125000)⟩, ⟨239, true, (232603/1000000)⟩, ⟨129, true, (372491/1000000)⟩, ⟨127, true, (362703/1000000)⟩, ⟨125, true, (420353/1000000)⟩, ⟨124, true, (231363/500000)⟩, ⟨245, true, (310869/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 41, [53, 21, 52, 16, 27], ⟨14, true, (53913/500000)⟩⟩, ⟨.polynomial 9, [19, 39, 5, 45, 32], ⟨137, true, (103977/500000)⟩⟩, ⟨.polynomial 42, [20, 23, 5, 46, 33], ⟨139, true, (49977/200000)⟩⟩, ⟨.polynomial 14, [28, 56, 47, 61, 9, 60, 36], ⟨46, true, (82161/500000)⟩⟩, ⟨.polynomial 43, [1, 62, 7, 61, 6, 57, 37], ⟨69, true, (30119/250000)⟩⟩, ⟨.polynomial 35, [27, 6, 58, 30, 62, 11, 39], ⟨136, true, (59419/500000)⟩⟩, ⟨.polynomial 45, [14, 42, 23, 54, 25, 46, 36], ⟨57, true, (1482/15625)⟩⟩, ⟨.polynomial 17, [13, 43, 28, 55, 10, 47, 37], ⟨157, true, (109841/1000000)⟩⟩]
def state28 : List Endpoint := [⟨157, true, (109841/1000000)⟩, ⟨57, true, (1482/15625)⟩, ⟨136, true, (59419/500000)⟩, ⟨69, true, (30119/250000)⟩, ⟨46, true, (82161/500000)⟩, ⟨139, true, (49977/200000)⟩, ⟨137, true, (103977/500000)⟩, ⟨14, true, (53913/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 20, [66, 3, 53], ⟨29, true, (76619/250000)⟩⟩, ⟨.polynomial 46, [65, 2, 49], ⟨45, true, (17553/62500)⟩⟩, ⟨.polynomial 36, [61, 57, 4], ⟨123, true, (152419/500000)⟩⟩, ⟨.polynomial 21, [11, 59, 51], ⟨245, true, (155497/500000)⟩⟩, ⟨.polynomial 37, [13, 59, 28], ⟨124, true, (231453/500000)⟩⟩, ⟨.polynomial 39, [3, 37], ⟨49, true, (212489/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [49, 65, 71, 72, 13, 1, 58], ⟨146, true, (15747/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [50, 66, 72, 73, 71, 15, 58], ⟨467, true, (19973/200000)⟩⟩]
def state29 : List Endpoint := [⟨467, true, (19973/200000)⟩, ⟨146, true, (15747/62500)⟩, ⟨49, true, (212489/1000000)⟩, ⟨124, true, (231453/500000)⟩, ⟨245, true, (155497/500000)⟩, ⟨123, true, (152419/500000)⟩, ⟨45, true, (17553/62500)⟩, ⟨29, true, (76619/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [51, 67, 73, 74, 71, 21, 57], ⟨156, true, (117179/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [52, 68, 74, 75, 27, 21, 15], ⟨167, true, (88441/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [53, 69, 75, 76, 70, 21, 15], ⟨169, true, (186637/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [48, 0, 64, 66, 6, 28], ⟨246, true, (23649/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [49, 1, 65, 67, 68, 12, 56], ⟨567, true, (95721/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [49, 13, 59, 61, 9, 8], ⟨247, true, (125043/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [45, 1, 6, 62, 21, 77, 75], ⟨17, true, (95377/1000000)⟩⟩, ⟨.polynomial 27, [11, 47], ⟨249, true, (134563/500000)⟩⟩]
def state30 : List Endpoint := [⟨249, true, (134563/500000)⟩, ⟨17, true, (95377/1000000)⟩, ⟨247, true, (125043/1000000)⟩, ⟨567, true, (95721/1000000)⟩, ⟨246, true, (23649/200000)⟩, ⟨169, true, (186637/1000000)⟩, ⟨167, true, (88441/500000)⟩, ⟨156, true, (117179/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨249, true, (134563/500000)⟩, ⟨17, true, (95377/1000000)⟩, ⟨247, true, (125043/1000000)⟩, ⟨246, true, (23649/200000)⟩, ⟨169, true, (186637/1000000)⟩, ⟨167, true, (88441/500000)⟩, ⟨156, true, (117179/500000)⟩, ⟨146, true, (15747/62500)⟩, ⟨49, true, (212489/1000000)⟩, ⟨123, true, (152419/500000)⟩, ⟨29, true, (76619/250000)⟩, ⟨46, true, (82161/500000)⟩, ⟨25, true, (352767/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨13, true, (2753/25000)⟩, ⟨456, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨157, false, (194791/500000)⟩, ⟨169, false, (194791/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 4, 5, 6, 7, 9, 10, 13, 15, 20, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 44, [49, 11, 3], ⟨24, true, (375567/1000000)⟩⟩, ⟨.polynomial 29, [3, 40, 33], ⟨245, true, (311043/1000000)⟩⟩, ⟨.polynomial 30, [5, 40, 9], ⟨124, true, (463197/1000000)⟩⟩, ⟨.polynomial 31, [43, 41, 9], ⟨125, true, (210179/500000)⟩⟩, ⟨.polynomial 32, [42, 41, 9], ⟨127, true, (181441/500000)⟩⟩, ⟨.polynomial 1, [43, 41, 9], ⟨129, true, (372637/1000000)⟩⟩, ⟨.polynomial 40, [57, 6, 16, 23, 32], ⟨239, true, (232743/1000000)⟩⟩, ⟨.polynomial 33, [4, 43, 7, 45, 28], ⟨246, true, (4733/40000)⟩⟩]
def state31 : List Endpoint := [⟨246, true, (4733/40000)⟩, ⟨239, true, (232743/1000000)⟩, ⟨129, true, (372637/1000000)⟩, ⟨127, true, (181441/500000)⟩, ⟨125, true, (210179/500000)⟩, ⟨124, true, (463197/1000000)⟩, ⟨245, true, (311043/1000000)⟩, ⟨24, true, (375567/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 8, [6, 38, 5, 40, 28], ⟨247, true, (62549/500000)⟩⟩, ⟨.polynomial 47, [5, 37, 48, 38, 27], ⟨259, true, (122547/1000000)⟩⟩, ⟨.polynomial 41, [54, 23, 53, 17, 29], ⟨14, true, (6743/62500)⟩⟩, ⟨.polynomial 9, [20, 41, 6, 46, 34], ⟨137, true, (10403/50000)⟩⟩, ⟨.polynomial 42, [21, 25, 6, 47, 35], ⟨139, true, (249997/1000000)⟩⟩, ⟨.polynomial 14, [30, 57, 48, 62, 10, 61, 38], ⟨46, true, (164389/1000000)⟩⟩, ⟨.polynomial 43, [1, 63, 8, 62, 7, 58, 39], ⟨69, true, (30133/250000)⟩⟩, ⟨.polynomial 35, [29, 7, 59, 32, 63, 12, 41], ⟨136, true, (118919/1000000)⟩⟩]
def state32 : List Endpoint := [⟨136, true, (118919/1000000)⟩, ⟨69, true, (30133/250000)⟩, ⟨46, true, (164389/1000000)⟩, ⟨139, true, (249997/1000000)⟩, ⟨137, true, (10403/50000)⟩, ⟨14, true, (6743/62500)⟩, ⟨259, true, (122547/1000000)⟩, ⟨247, true, (62549/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 45, [15, 44, 24, 55, 26, 48, 38], ⟨57, true, (94913/1000000)⟩⟩, ⟨.polynomial 17, [14, 45, 30, 56, 11, 49, 39], ⟨157, true, (54953/500000)⟩⟩, ⟨.polynomial 20, [67, 3, 54], ⟨29, true, (76633/250000)⟩⟩, ⟨.polynomial 46, [66, 2, 51], ⟨45, true, (280913/1000000)⟩⟩, ⟨.polynomial 36, [62, 58, 4], ⟨123, true, (304919/1000000)⟩⟩, ⟨.polynomial 21, [12, 60, 53], ⟨245, true, (155549/500000)⟩⟩, ⟨.polynomial 37, [14, 60, 29], ⟨124, true, (463277/1000000)⟩⟩, ⟨.polynomial 39, [3, 39], ⟨49, true, (106269/500000)⟩⟩]
def state33 : List Endpoint := [⟨49, true, (106269/500000)⟩, ⟨124, true, (463277/1000000)⟩, ⟨245, true, (155549/500000)⟩, ⟨123, true, (304919/1000000)⟩, ⟨45, true, (280913/1000000)⟩, ⟨29, true, (76633/250000)⟩, ⟨157, true, (54953/500000)⟩, ⟨57, true, (94913/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [51, 66, 72, 73, 13, 1, 59], ⟨146, true, (252067/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [52, 67, 73, 74, 72, 16, 59], ⟨467, true, (99887/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [53, 68, 74, 75, 27, 21, 14], ⟨167, true, (176957/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [54, 69, 75, 76, 70, 21, 14], ⟨169, true, (46673/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [49, 0, 64, 66, 5, 28], ⟨246, true, (59169/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [50, 1, 65, 67, 68, 11, 57], ⟨567, true, (95731/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [50, 12, 60, 62, 8, 7], ⟨247, true, (391/3125)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [46, 1, 5, 63, 20, 77, 75], ⟨17, true, (95387/1000000)⟩⟩]
def state34 : List Endpoint := [⟨17, true, (95387/1000000)⟩, ⟨247, true, (391/3125)⟩, ⟨567, true, (95731/1000000)⟩, ⟨246, true, (59169/500000)⟩, ⟨169, true, (46673/250000)⟩, ⟨167, true, (176957/1000000)⟩, ⟨467, true, (99887/1000000)⟩, ⟨146, true, (252067/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨17, true, (95387/1000000)⟩, ⟨247, true, (391/3125)⟩, ⟨246, true, (59169/500000)⟩, ⟨169, true, (46673/250000)⟩, ⟨167, true, (176957/1000000)⟩, ⟨146, true, (252067/1000000)⟩, ⟨49, true, (106269/500000)⟩, ⟨245, true, (155549/500000)⟩, ⟨123, true, (304919/1000000)⟩, ⟨29, true, (76633/250000)⟩, ⟨46, true, (164389/1000000)⟩, ⟨259, true, (122547/1000000)⟩, ⟨25, true, (352767/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨13, true, (2753/25000)⟩, ⟨459, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 3, 4, 5, 7, 8, 10, 11, 13, 18, 22, 44, 45, 46, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 27, [7, 15], ⟨249, true, (8413/31250)⟩⟩, ⟨.polynomial 44, [47, 11, 3], ⟨24, true, (375727/1000000)⟩⟩, ⟨.polynomial 29, [3, 39, 32], ⟨245, true, (3889/12500)⟩⟩, ⟨.polynomial 30, [5, 39, 8], ⟨124, true, (92681/200000)⟩⟩, ⟨.polynomial 32, [40, 39, 8], ⟨127, true, (362957/1000000)⟩⟩, ⟨.polynomial 1, [41, 39, 8], ⟨129, true, (93173/250000)⟩⟩, ⟨.polynomial 48, [54, 3, 18, 22, 30], ⟨235, true, (268441/1000000)⟩⟩, ⟨.polynomial 40, [55, 6, 16, 23, 31], ⟨239, true, (116401/500000)⟩⟩]
def state35 : List Endpoint := [⟨239, true, (116401/500000)⟩, ⟨235, true, (268441/1000000)⟩, ⟨129, true, (93173/250000)⟩, ⟨127, true, (362957/1000000)⟩, ⟨124, true, (92681/200000)⟩, ⟨245, true, (3889/12500)⟩, ⟨24, true, (375727/1000000)⟩, ⟨249, true, (8413/31250)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 33, [4, 42, 7, 44, 27], ⟨246, true, (118373/1000000)⟩⟩, ⟨.polynomial 8, [6, 37, 5, 39, 27], ⟨247, true, (15643/125000)⟩⟩, ⟨.polynomial 41, [52, 23, 51, 15, 27], ⟨14, true, (26979/250000)⟩⟩, ⟨.polynomial 9, [19, 39, 6, 44, 32], ⟨137, true, (41621/200000)⟩⟩, ⟨.polynomial 42, [20, 25, 6, 45, 33], ⟨139, true, (125021/500000)⟩⟩, ⟨.polynomial 14, [29, 55, 46, 59, 9, 58, 36], ⟨46, true, (82209/500000)⟩⟩, ⟨.polynomial 43, [1, 60, 8, 59, 6, 56, 37], ⟨69, true, (60277/500000)⟩⟩, ⟨.polynomial 35, [29, 6, 57, 31, 60, 11, 39], ⟨136, true, (59477/500000)⟩⟩]
def state36 : List Endpoint := [⟨136, true, (59477/500000)⟩, ⟨69, true, (60277/500000)⟩, ⟨46, true, (82209/500000)⟩, ⟨139, true, (125021/500000)⟩, ⟨137, true, (41621/200000)⟩, ⟨14, true, (26979/250000)⟩, ⟨247, true, (15643/125000)⟩, ⟨246, true, (118373/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 45, [14, 42, 22, 53, 25, 46, 36], ⟨57, true, (47471/500000)⟩⟩, ⟨.polynomial 17, [13, 43, 30, 54, 11, 47, 37], ⟨157, true, (54967/500000)⟩⟩, ⟨.polynomial 20, [64, 3, 52], ⟨29, true, (153277/500000)⟩⟩, ⟨.polynomial 46, [63, 2, 49], ⟨45, true, (140471/500000)⟩⟩, ⟨.polynomial 36, [60, 56, 4], ⟨123, true, (152477/500000)⟩⟩, ⟨.polynomial 21, [11, 58, 51], ⟨245, true, (38893/125000)⟩⟩, ⟨.polynomial 37, [13, 58, 27], ⟨124, true, (5793/12500)⟩⟩, ⟨.polynomial 39, [3, 38], ⟨49, true, (2657/12500)⟩⟩]
def state37 : List Endpoint := [⟨49, true, (2657/12500)⟩, ⟨124, true, (5793/12500)⟩, ⟨245, true, (38893/125000)⟩, ⟨123, true, (152477/500000)⟩, ⟨45, true, (140471/500000)⟩, ⟨29, true, (153277/500000)⟩, ⟨157, true, (54967/500000)⟩, ⟨57, true, (47471/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [49, 64, 69, 70, 13, 1, 57], ⟨146, true, (126059/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [50, 65, 70, 71, 69, 15, 57], ⟨467, true, (99897/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [51, 66, 71, 72, 26, 21, 14], ⟨167, true, (44247/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [52, 67, 72, 73, 68, 21, 14], ⟨169, true, (93357/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [49, 3, 64, 19, 39, 57, 55], ⟨569, true, (101499/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [48, 1, 63, 65, 6, 28], ⟨246, true, (118379/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [49, 2, 64, 66, 67, 12, 56], ⟨567, true, (11967/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [49, 13, 59, 61, 47, 24, 10], ⟨237, true, (276357/1000000)⟩⟩]
def state38 : List Endpoint := [⟨237, true, (276357/1000000)⟩, ⟨567, true, (11967/125000)⟩, ⟨246, true, (118379/1000000)⟩, ⟨569, true, (101499/1000000)⟩, ⟨169, true, (93357/500000)⟩, ⟨167, true, (44247/250000)⟩, ⟨467, true, (99897/1000000)⟩, ⟨146, true, (126059/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨237, true, (276357/1000000)⟩, ⟨567, true, (11967/125000)⟩, ⟨246, true, (118379/1000000)⟩, ⟨569, true, (101499/1000000)⟩, ⟨169, true, (93357/500000)⟩, ⟨167, true, (44247/250000)⟩, ⟨467, true, (99897/1000000)⟩, ⟨146, true, (126059/500000)⟩, ⟨49, true, (2657/12500)⟩, ⟨124, true, (5793/12500)⟩, ⟨245, true, (38893/125000)⟩, ⟨123, true, (152477/500000)⟩, ⟨29, true, (153277/500000)⟩, ⟨157, true, (54967/500000)⟩, ⟨46, true, (82209/500000)⟩, ⟨25, true, (352767/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨13, true, (2753/25000)⟩, ⟨459, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 18, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [20, 13, 29, 30, 10, 9], ⟨247, true, (125153/1000000)⟩⟩, ⟨.polynomial 27, [11, 19], ⟨249, true, (33657/125000)⟩⟩, ⟨.polynomial 44, [47, 16, 4], ⟨24, true, (375797/1000000)⟩⟩, ⟨.polynomial 29, [2, 39, 33], ⟨245, true, (311153/1000000)⟩⟩, ⟨.polynomial 30, [6, 39, 11], ⟨124, true, (463497/1000000)⟩⟩, ⟨.polynomial 32, [40, 39, 10], ⟨127, true, (90747/250000)⟩⟩, ⟨.polynomial 1, [41, 39, 10], ⟨129, true, (186357/500000)⟩⟩, ⟨.polynomial 49, [37, 13, 8], ⟨456, true, (288633/1000000)⟩⟩]
def state39 : List Endpoint := [⟨456, true, (288633/1000000)⟩, ⟨129, true, (186357/500000)⟩, ⟨127, true, (90747/250000)⟩, ⟨124, true, (463497/1000000)⟩, ⟨245, true, (311153/1000000)⟩, ⟨24, true, (375797/1000000)⟩, ⟨249, true, (33657/125000)⟩, ⟨247, true, (125153/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 48, [55, 4, 23, 27, 34], ⟨235, true, (134227/500000)⟩⟩, ⟨.polynomial 40, [56, 7, 21, 28, 35], ⟨239, true, (232827/1000000)⟩⟩, ⟨.polynomial 33, [5, 43, 8, 45, 31], ⟨246, true, (23679/200000)⟩⟩, ⟨.polynomial 8, [7, 40, 6, 41, 31], ⟨247, true, (31291/250000)⟩⟩, ⟨.polynomial 9, [23, 41, 6, 44, 35], ⟨137, true, (208123/1000000)⟩⟩, ⟨.polynomial 42, [24, 29, 6, 45, 36], ⟨139, true, (250061/1000000)⟩⟩, ⟨.polynomial 50, [1, 59, 8, 58, 14, 55, 39], ⟨67, true, (119417/1000000)⟩⟩, ⟨.polynomial 43, [1, 60, 8, 59, 5, 56, 40], ⟨69, true, (30141/250000)⟩⟩]
def state40 : List Endpoint := [⟨69, true, (30141/250000)⟩, ⟨67, true, (119417/1000000)⟩, ⟨139, true, (250061/1000000)⟩, ⟨137, true, (208123/1000000)⟩, ⟨247, true, (31291/250000)⟩, ⟨246, true, (23679/200000)⟩, ⟨239, true, (232827/1000000)⟩, ⟨235, true, (134227/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 35, [33, 5, 57, 35, 60, 11, 42], ⟨136, true, (11897/100000)⟩⟩, ⟨.polynomial 45, [14, 44, 25, 53, 29, 47, 39], ⟨57, true, (47477/500000)⟩⟩, ⟨.polynomial 17, [13, 45, 34, 54, 11, 48, 40], ⟨157, true, (54973/500000)⟩⟩, ⟨.polynomial 51, [64, 4, 53], ⟨27, true, (305417/1000000)⟩⟩, ⟨.polynomial 20, [65, 4, 53], ⟨29, true, (76641/250000)⟩⟩, ⟨.polynomial 46, [64, 3, 51], ⟨45, true, (140477/500000)⟩⟩, ⟨.polynomial 36, [61, 57, 5], ⟨123, true, (30497/100000)⟩⟩, ⟨.polynomial 52, [53, 52, 4], ⟨145, true, (147973/500000)⟩⟩]
def state41 : List Endpoint := [⟨145, true, (147973/500000)⟩, ⟨123, true, (30497/100000)⟩, ⟨45, true, (140477/500000)⟩, ⟨29, true, (76641/250000)⟩, ⟨27, true, (305417/1000000)⟩, ⟨157, true, (54973/500000)⟩, ⟨57, true, (47477/500000)⟩, ⟨136, true, (11897/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨145, true, (147973/500000)⟩, ⟨123, true, (30497/100000)⟩, ⟨45, true, (140477/500000)⟩, ⟨29, true, (76641/250000)⟩, ⟨27, true, (305417/1000000)⟩, ⟨157, true, (54973/500000)⟩, ⟨136, true, (11897/100000)⟩, ⟨247, true, (31291/250000)⟩, ⟨235, true, (134227/500000)⟩, ⟨456, true, (288633/1000000)⟩, ⟨129, true, (186357/500000)⟩, ⟨127, true, (90747/250000)⟩, ⟨569, true, (101499/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨459, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 7, 12, 15, 16, 17, 18, 27, 40, 42, 43, 44, 48, 51, 52, 53, 54, 55, 57, 59, 60, 61, 62, 63, 64, 65, 66, 68, 70, 71] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 39, [2, 14], ⟨49, true, (212569/1000000)⟩⟩, ⟨.polynomial 53, [10, 15], ⟨469, true, (218379/1000000)⟩⟩, ⟨.polynomial 54, [2], ⟨134, false, (352027/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [20, 24, 28, 10, 26, 1, 15], ⟨679, true, (1393/12500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [20, 9, 24, 25, 19, 12, 5], ⟨237, true, (17273/62500)⟩⟩]
def state42 : List Endpoint := [⟨237, true, (17273/62500)⟩, ⟨679, true, (1393/12500)⟩, ⟨134, false, (352027/500000)⟩, ⟨469, true, (218379/1000000)⟩, ⟨49, true, (212569/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-76641/250000),[])]
def factor2 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-212569/1000000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-186357/500000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((352027/500000),[])]
def factor10 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-1/5),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((711367/1000000),[]), (1,[3, 6])]
def factor14 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-101499/1000000),[])]
def factor15 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-11897/100000),[])]
def factor17 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-305417/1000000),[])]
def factor18 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-17273/62500),[])]
def factor19 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-1393/12500),[])]
def factor21 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-90747/250000),[])]
def factor27 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2]),(-1,[4])]
def factor29 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[3]), (-1,[0]), ((-21/250),[])]
def factor35 : Polynomial := [(1,[6]), (-1,[1])]
def factor36 : Polynomial := [(1,[7]), (-1,[0])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state42, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (76641/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((76641/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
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
  · have he := hb (⟨49, true, (212569/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((212569/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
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
  · have he := hb (⟨129, true, (186357/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((186357/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (352027/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((352027/500000):ℚ):ℝ) at he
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
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨456, true, (288633/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((288633/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (101499/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((101499/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (11897/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((11897/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨27, true, (305417/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((305417/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (17273/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((17273/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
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
  · have he := hb (⟨679, true, (1393/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((1393/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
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
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (90747/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((90747/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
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
  · have he := p.projected_budgets.2.t7
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_bounds.overlap_rational.1
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.order.1
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.order.2
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((370523/1000000),(286849/500000)), ((105547/500000),(359987/1000000)), ((76029/125000),(852703/1000000)), ((454523/1000000),(765983/1000000)), ((597613/1000000),(852703/1000000)), ((151977/250000),(811083/1000000)), ((8903/40000),(359987/1000000)), ((134607/1000000),(333047/1000000)), ((500293/1000000),(220/251)), ((6751/12500),(51237/62500)), ((387173/500000),1), ((134607/1000000),(264299/500000)), ((45053/125000),(31657/55000)), ((175049/200000),1)]

def box0 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((151977/250000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((161811/1000000),(31657/55000)), ((148209/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(370523/1000000)⟩, ⟨0,1,false,(48971/125000)⟩, ⟨0,2,true,(76029/125000)⟩, ⟨1,12,true,(161811/1000000)⟩, ⟨2,1,true,(45951/250000)⟩, ⟨2,5,true,(151977/250000)⟩, ⟨3,13,true,(147953/250000)⟩, ⟨4,13,true,(148209/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(874703/1000000)), ((23343/55000),(765983/1000000)), ((597613/1000000),(220/251)), ((151977/250000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((387173/500000),1), ((134259/1000000),(31657/55000)), ((45053/125000),(31657/55000)), ((351147/500000),1)]
def cutGroup1 : List Cut := [⟨5,12,true,(45951/250000)⟩, ⟨6,11,true,(134259/1000000)⟩, ⟨7,12,true,(45053/125000)⟩, ⟨8,2,false,(874703/1000000)⟩, ⟨8,10,true,(387173/500000)⟩, ⟨9,3,false,(765983/1000000)⟩, ⟨10,13,true,(351147/500000)⟩, ⟨11,4,true,(597613/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(874703/1000000)), ((23343/55000),(765983/1000000)), ((597613/1000000),(220/251)), ((151977/250000),(51237/62500)), ((103501/500000),(292979/500000)), ((134607/1000000),(244887/500000)), ((31/251),(220/251)), ((31/251),(220/251)), ((387173/500000),1), ((134259/1000000),(31657/55000)), ((45053/125000),(31657/55000)), ((175049/200000),1)]
def cutGroup2 : List Cut := [⟨11,5,false,(51237/62500)⟩, ⟨11,13,true,(175049/200000)⟩, ⟨12,7,true,(134607/1000000)⟩, ⟨13,6,false,(852253/1000000)⟩, ⟨14,7,false,(200831/250000)⟩, ⟨15,6,true,(103501/500000)⟩, ⟨16,6,false,(292979/500000)⟩, ⟨16,7,false,(244887/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(874703/1000000)), ((23343/55000),(765983/1000000)), ((597613/1000000),(220/251)), ((151977/250000),(51237/62500)), ((103501/500000),(92041/200000)), ((134607/1000000),(333047/1000000)), ((90143/250000),(220/251)), ((6751/12500),(51237/62500)), ((387173/500000),1), ((134259/1000000),(31657/55000)), ((45053/125000),(31657/55000)), ((175049/200000),1)]
def cutGroup3 : List Cut := [⟨17,8,true,(289303/1000000)⟩, ⟨18,9,true,(100003/250000)⟩, ⟨19,9,false,(51237/62500)⟩, ⟨20,8,true,(90143/250000)⟩, ⟨21,9,true,(6751/12500)⟩, ⟨22,6,false,(63571/125000)⟩, ⟨22,7,false,(333047/1000000)⟩, ⟨23,6,false,(92041/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(852703/1000000)), ((23343/55000),(765983/1000000)), ((597613/1000000),(874703/1000000)), ((151977/250000),(51237/62500)), ((8903/40000),(359987/1000000)), ((134607/1000000),(333047/1000000)), ((500293/1000000),(220/251)), ((6751/12500),(51237/62500)), ((387173/500000),1), ((134607/1000000),(264299/500000)), ((45053/125000),(31657/55000)), ((175049/200000),1)]
def cutGroup4 : List Cut := [⟨24,6,true,(8903/40000)⟩, ⟨25,6,false,(359987/1000000)⟩, ⟨26,8,true,(22139/50000)⟩, ⟨27,8,true,(500293/1000000)⟩, ⟨28,4,false,(874703/1000000)⟩, ⟨29,11,true,(134607/1000000)⟩, ⟨30,2,false,(852703/1000000)⟩, ⟨30,11,false,(264299/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨31,4,false,(852703/1000000)⟩, ⟨32,5,false,(811083/1000000)⟩, ⟨33,0,false,(286849/500000)⟩, ⟨33,1,true,(105547/500000)⟩, ⟨34,3,true,(454523/1000000)⟩, ⟨35,1,false,(359987/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state42, e.Holds (areaVars W)) :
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
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state42, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor36.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor36 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : False := by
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
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  exact coordinate_false p hs hstate42

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmmpmm
