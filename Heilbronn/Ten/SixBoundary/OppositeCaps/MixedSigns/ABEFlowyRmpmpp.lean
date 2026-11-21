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

/-! The scalar contradiction of the AB/EF route rmpmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmpmpp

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

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (6,5,8) false, Bracket.fact (6,5,3) false, Bracket.fact (6,5,2) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,2,8) true, Bracket.fact (4,6,1) false, Bracket.fact (7,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (2,6,8) false, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) true, Bracket.fact (3,5,7) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) true :: Bracket.fact (3,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (2,6,8) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 5, .central false, .hull 2, false, false⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨7, .hull 4, .central false, .hull 2, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (6,9,2) false) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,5,8) false) :: (Bracket.fact (6,5,3) false) :: (Bracket.fact (6,5,2) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,0) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 4, .hull 6, false, false⟩, ⟨2, .central false, .hull 3, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .hull 4, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central false, .hull 5, .hull 6, false, false⟩]) ht8 (by rfl)
  let tb19 := (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: tb16
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb20 := (Bracket.fact (0,4,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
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
  have hf21 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb22 := (Bracket.fact (9,2,7) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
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
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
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
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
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
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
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
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,1) 6
def clause : Clause := [[(1,[12]), (-1,[26]), (-1,[126]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,4,5,1⟩
def clause : Clause := [[(-1,[24, 15]), (1,[25, 14]), (-1,[12, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [[(1,[25, 18]), (-1,[12, 58]), (-1,[28, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [[(-1,[23, 125]), (1,[25, 123]), (-1,[12, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,0,4,1,6⟩
def clause : Clause := [[(-1,[24, 126]), (1,[12, 246]), (-1,[26, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,0,5,1,7⟩
def clause : Clause := [[(1,[25, 127]), (-1,[12, 257]), (-1,[27, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,5,1,8⟩
def clause : Clause := [[(1,[45, 148]), (-1,[14, 458]), (-1,[48, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 2 4 1 6
def clause : Clause := [[(-1,[124, 56]), (1,[146, 25]), (-1,[126, 45]), (-1,[246, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 1 0 3 4 6
def clause : Clause := [[(-1,[34, 126]), (1,[346, 12]), (-1,[46, 123]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 1 0 3 5 8
def clause : Clause := [[(1,[35, 128]), (-1,[358, 12]), (-1,[58, 123]), (-1,[38, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(-1,[46, 128]), (1,[468, 12]), (-1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 1 0 6 7 8
def clause : Clause := [[(-1,[67, 128]), (1,[678, 12]), (-1,[78, 126]), (-1,[68, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(-1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 0 2 1 6
def clause : Clause := [[(1,[12, 356]), (-1,[126, 35]), (-1,[16, 235]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (-1,[578, 124]), (1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 5 1 0 3 4 6
def clause : Clause := [[(1,[34, 156]), (-1,[346, 15]), (-1,[46, 135]), (-1,[36, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [[(-1,[23, 156]), (-1,[235, 16]), (-1,[35, 126]), (1,[25, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 1 6 0 2 5 8
def clause : Clause := [[(1,[25, 168]), (-1,[258, 16]), (-1,[58, 126]), (-1,[28, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[(0,5,1)]),(-1,[(0,2,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨0,2,1,6,7⟩
def clause : Clause := [[(-1,[12, 67]), (-1,[26, 17]), (1,[27, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨3,0,4,5,7⟩
def clause : Clause := [[(-1,[34, 357]), (1,[35, 347]), (-1,[37, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨7,0,4,1,8⟩
def clause : Clause := [[(1,[47, 178]), (-1,[17, 478]), (-1,[78, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 2 3 0 4 5 8
def clause : Clause := [[(-1,[45, 238]), (1,[458, 23]), (1,[58, 234]), (-1,[48, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 2 6 0 3 4 1
def clause : Clause := [[(-1,[34, 126]), (-1,[134, 26]), (-1,[14, 236]), (1,[13, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 2 6 0 3 1 7
def clause : Clause := [[(1,[13, 267]), (-1,[137, 26]), (-1,[17, 236]), (-1,[37, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (1,[247, 35]), (-1,[47, 235]), (-1,[27, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 4 8 0 3 5 6
def clause : Clause := [[(1,[35, 468]), (-1,[356, 48]), (-1,[56, 348]), (-1,[36, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 5 6 3 4 1 7
def clause : Clause := [[(-1,[134, 567]), (-1,[147, 356]), (1,[137, 456]), (-1,[347, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 7 8 0 2 3 5
def clause : Clause := [[(-1,[23, 578]), (-1,[235, 78]), (1,[35, 278]), (-1,[25, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [[(1,[23]), (1,[35]), (-1,[25]), (-1,[235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [[(1,[12]), (-1,[16]), (-1,[26]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [[(-1,[26]), (-1,[67]), (1,[27]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,4,5,8)
def clause : Clause := [[(-1,[45]), (1,[58]), (-1,[48]), (1,[458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨0,1,6,7,8⟩
def clause : Clause := [[(1,[16, 78]), (-1,[17, 68]), (-1,[18, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨5,3,1,6,7⟩
def clause : Clause := [[(-1,[135, 567]), (1,[356, 157]), (-1,[357, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 3 0 5 7 8
def clause : Clause := [[(-1,[57, 238]), (-1,[578, 23]), (-1,[78, 235]), (1,[58, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [[(1,[56, 78]), (-1,[57, 68]), (-1,[58, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(1,[56, 678]), (-1,[67, 568]), (-1,[68, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(-1,[236, 156]), (1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨6,2,5,1,8⟩
def clause : Clause := [[(1,[256, 168]), (-1,[126, 568]), (-1,[268, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨8,3,1,6,7⟩
def clause : Clause := [[(1,[138, 678]), (-1,[368, 178]), (-1,[378, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 0 8 3 4 5 6
def clause : Clause := [[(-1,[345, 68]), (-1,[456, 38]), (-1,[356, 48]), (1,[346, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.supportPent (1,7,4,6,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨0,3,6,7,8⟩
def clause : Clause := [[(1,[36, 78]), (-1,[37, 68]), (-1,[38, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(-1,[36, 567]), (1,[56, 367]), (-1,[67, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨6,2,3,5,8⟩
def clause : Clause := [[(-1,[236, 568]), (-1,[256, 368]), (1,[268, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (1,[57, 367]), (-1,[67, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(1,[37, 578]), (-1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨7,0,5,6,8⟩
def clause : Clause := [[(1,[57, 678]), (-1,[67, 578]), (-1,[78, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨7,5,1,6,8⟩
def clause : Clause := [[(1,[157, 678]), (-1,[567, 178]), (-1,[578, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C43.terms (by simpa [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.1) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C46.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C47.terms (by
      have hS := p.triangle_spread (i := 3) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,7,4,6,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [12, 55, 30], ⟨16, false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [59, 47, 57, 53, 10], ⟨25, true, (153241/500000)⟩⟩, ⟨.polynomial 1, [60, 48, 58, 54, 15], ⟨13, true, (9161/31250)⟩⟩, ⟨.polynomial 2, [61, 48, 1, 53, 13], ⟨28, true, (21231/200000)⟩⟩, ⟨.polynomial 3, [61, 50, 60, 53, 17], ⟨14, true, (150417/1000000)⟩⟩, ⟨.polynomial 4, [61, 50, 1, 51, 18], ⟨18, true, (11797/40000)⟩⟩, ⟨.polynomial 5, [58, 47, 3, 50, 14], ⟨15, true, (109379/1000000)⟩⟩, ⟨.polynomial 6, [56, 46, 55, 52, 13], ⟨56, true, (120173/1000000)⟩⟩]
def state0 : List Endpoint := [⟨56, true, (120173/1000000)⟩, ⟨15, true, (109379/1000000)⟩, ⟨18, true, (11797/40000)⟩, ⟨14, true, (150417/1000000)⟩, ⟨28, true, (21231/200000)⟩, ⟨13, true, (9161/31250)⟩, ⟨25, true, (153241/500000)⟩, ⟨16, false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [66, 41, 64, 45, 21], ⟨123, true, (9167/62500)⟩⟩, ⟨.polynomial 8, [66, 39, 64, 43, 21], ⟨246, true, (75469/500000)⟩⟩, ⟨.polynomial 9, [66, 42, 64, 43, 23], ⟨127, true, (8699/62500)⟩⟩, ⟨.polynomial 10, [69, 34, 63, 46, 15], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 11, [7, 31, 59, 33, 19], ⟨148, true, (66543/500000)⟩⟩, ⟨.polynomial 12, [11, 37, 65, 45, 17], ⟨57, true, (123567/1000000)⟩⟩, ⟨.polynomial 13, [2, 33, 59, 40, 20], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 14, [49, 7, 45, 64, 5, 8, 28], ⟨146, true, (135449/1000000)⟩⟩]
def state1 : List Endpoint := [⟨146, true, (135449/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨57, true, (123567/1000000)⟩, ⟨148, true, (66543/500000)⟩, ⟨38, true, (243/2500)⟩, ⟨127, true, (8699/62500)⟩, ⟨246, true, (75469/500000)⟩, ⟨123, true, (9167/62500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [44, 2, 34, 68, 43, 9, 23], ⟨137, true, (184287/1000000)⟩⟩, ⟨.polynomial 16, [70, 47, 65, 8, 68, 51, 29], ⟨346, true, (182411/1000000)⟩⟩, ⟨.polynomial 17, [3, 74, 63, 9, 6, 51, 28], ⟨128, true, (87549/500000)⟩⟩, ⟨.polynomial 18, [67, 0, 58, 53, 66, 49, 31], ⟨468, true, (188511/1000000)⟩⟩, ⟨.polynomial 19, [60, 1, 58, 50, 59, 9, 32], ⟨678, true, (63653/500000)⟩⟩, ⟨.polynomial 20, [73, 51, 46, 76, 14, 57, 30], ⟨256, true, (17301/100000)⟩⟩, ⟨.polynomial 21, [52, 74, 65, 59, 77, 47, 34], ⟨356, true, (18741/62500)⟩⟩, ⟨.polynomial 22, [60, 41, 47, 57, 55, 51, 24], ⟨237, true, (18223/100000)⟩⟩]
def state2 : List Endpoint := [⟨237, true, (18223/100000)⟩, ⟨356, true, (18741/62500)⟩, ⟨256, true, (17301/100000)⟩, ⟨678, true, (63653/500000)⟩, ⟨468, true, (188511/1000000)⟩, ⟨128, true, (87549/500000)⟩, ⟨346, true, (182411/1000000)⟩, ⟨137, true, (184287/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [56, 11, 38, 58, 55, 42, 25], ⟨278, true, (67579/500000)⟩⟩, ⟨.polynomial 24, [2, 43, 40, 53, 49, 9, 26], ⟨367, true, (13891/100000)⟩⟩, ⟨.polynomial 25, [19, 43, 20, 46, 71, 44, 26], ⟨47, true, (24339/200000)⟩⟩, ⟨.polynomial 26, [9, 20, 75, 52, 78, 48, 38], ⟨156, true, (101711/1000000)⟩⟩, ⟨.polynomial 27, [86, 0, 65, 71, 80, 58, 41], ⟨136, true, (36213/250000)⟩⟩, ⟨.polynomial 28, [60, 72, 74, 59, 25, 1, 42], ⟨168, true, (146791/1000000)⟩⟩, ⟨.polynomial 29, [49, 72, 75, 48, 77, 46, 37], ⟨178, true, (71839/500000)⟩⟩, ⟨.polynomial 30, [86, 79, 21], ⟨24, true, (168469/500000)⟩⟩]
def state3 : List Endpoint := [⟨24, true, (168469/500000)⟩, ⟨178, true, (71839/500000)⟩, ⟨168, true, (146791/1000000)⟩, ⟨136, true, (36213/250000)⟩, ⟨156, true, (101711/1000000)⟩, ⟨47, true, (24339/200000)⟩, ⟨367, true, (13891/100000)⟩, ⟨278, true, (67579/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨24, true, (168469/500000)⟩, ⟨178, true, (71839/500000)⟩, ⟨168, true, (146791/1000000)⟩, ⟨136, true, (36213/250000)⟩, ⟨47, true, (24339/200000)⟩, ⟨367, true, (13891/100000)⟩, ⟨278, true, (67579/500000)⟩, ⟨237, true, (18223/100000)⟩, ⟨256, true, (17301/100000)⟩, ⟨678, true, (63653/500000)⟩, ⟨468, true, (188511/1000000)⟩, ⟨346, true, (182411/1000000)⟩, ⟨137, true, (184287/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨57, true, (123567/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨56, true, (120173/1000000)⟩, ⟨28, true, (21231/200000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 14, 15, 17, 18, 20, 24, 28, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 48, 50, 51, 52, 53, 54, 56, 57, 58, 60, 61, 62, 64, 66, 67, 71, 72, 75, 77, 80, 83, 84, 87, 88, 90] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [55, 16, 8], ⟨25, true, (386183/1000000)⟩⟩, ⟨.polynomial 32, [54, 53, 12], ⟨34, true, (368411/1000000)⟩⟩, ⟨.polynomial 33, [55, 52, 5], ⟨13, true, (82713/250000)⟩⟩, ⟨.polynomial 34, [56, 52, 8], ⟨37, true, (32491/100000)⟩⟩, ⟨.polynomial 35, [8, 18, 40], ⟨45, true, (169131/500000)⟩⟩, ⟨.polynomial 36, [57, 53, 15], ⟨48, true, (374511/1000000)⟩⟩, ⟨.polynomial 37, [56, 54, 8], ⟨18, true, (332791/1000000)⟩⟩, ⟨.polynomial 38, [56, 55, 16], ⟨78, true, (156653/500000)⟩⟩]
def state4 : List Endpoint := [⟨78, true, (156653/500000)⟩, ⟨18, true, (332791/1000000)⟩, ⟨48, true, (374511/1000000)⟩, ⟨45, true, (169131/500000)⟩, ⟨37, true, (32491/100000)⟩, ⟨13, true, (82713/250000)⟩, ⟨34, true, (368411/1000000)⟩, ⟨25, true, (386183/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [15, 53, 47], ⟨235, true, (36823/100000)⟩⟩, ⟨.polynomial 40, [54, 15, 41], ⟨258, true, (160579/500000)⟩⟩, ⟨.polynomial 41, [43, 42, 11], ⟨158, true, (164839/500000)⟩⟩, ⟨.polynomial 42, [2, 33], ⟨234, true, (119863/1000000)⟩⟩, ⟨.polynomial 43, [68], ⟨15, true, (279/1000)⟩⟩, ⟨.polynomial 44, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 45, [], ⟨458, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [46, 23, 31, 70, 30, 62, 28], ⟨368, true, (94689/1000000)⟩⟩]
def state5 : List Endpoint := [⟨368, true, (94689/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨234, true, (119863/1000000)⟩, ⟨158, true, (164839/500000)⟩, ⟨258, true, (160579/500000)⟩, ⟨235, true, (36823/100000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [46, 60, 66, 71, 16, 62], ⟨246, true, (163371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [47, 61, 67, 72, 15, 5, 59], ⟨346, true, (238547/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [48, 62, 68, 73, 72, 9, 58], ⟨356, true, (45019/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [49, 63, 69, 74, 15, 26, 31], ⟨367, true, (213287/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [50, 64, 70, 75, 34, 65, 53], ⟨567, true, (99559/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [51, 65, 71, 76, 72, 11, 10], ⟨568, true, (40299/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [51, 4, 74, 75, 9, 62, 59], ⟨156, true, (36889/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [51, 4, 39, 76, 17, 64, 58], ⟨468, true, (237591/1000000)⟩⟩]
def state6 : List Endpoint := [⟨468, true, (237591/1000000)⟩, ⟨156, true, (36889/125000)⟩, ⟨568, true, (40299/100000)⟩, ⟨567, true, (99559/1000000)⟩, ⟨367, true, (213287/1000000)⟩, ⟨356, true, (45019/100000)⟩, ⟨346, true, (238547/1000000)⟩, ⟨246, true, (163371/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [52, 63, 38, 20, 18, 65, 59], ⟨478, true, (122869/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [51, 61, 39, 29, 40, 66, 38], ⟨378, true, (47199/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [51, 2, 74, 78, 21, 77], ⟨56, true, (31873/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [52, 3, 75, 79, 55, 70, 40], ⟨356, false, (79083/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,5, true⟩, [53, 4, 76, 80, 54, 13], ⟨456, false, (550313/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [53, 7, 77, 2, 86, 20, 76], ⟨236, true, (122203/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [54, 62, 22, 44, 87, 21, 77], ⟨237, true, (191381/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,2, true⟩, [54, 70, 76, 0, 17, 62], ⟨27, false, (550313/1000000)⟩⟩]
def state7 : List Endpoint := [⟨27, false, (550313/1000000)⟩, ⟨237, true, (191381/1000000)⟩, ⟨236, true, (122203/1000000)⟩, ⟨456, false, (550313/1000000)⟩, ⟨356, false, (79083/125000)⟩, ⟨56, true, (31873/250000)⟩, ⟨378, true, (47199/500000)⟩, ⟨478, true, (122869/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [55, 71, 77, 1, 31, 86], ⟨57, true, (133411/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,1, true⟩, [56, 72, 78, 2, 89, 30, 20], ⟨17, true, (71351/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [57, 73, 79, 3, 51, 49, 58], ⟨78, false, (634871/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [7, 14, 15, 74, 75, 12], ⟨157, true, (110169/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,8, true⟩, [8, 15, 16, 75, 74, 55, 38], ⟨178, false, (547657/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [57, 1, 71, 73, 89, 10, 87], ⟨67, true, (98573/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [58, 2, 72, 74, 32, 89, 31], ⟨78, true, (199569/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, true⟩, [59, 3, 73, 75, 22, 47, 83], ⟨267, true, (29849/250000)⟩⟩]
def state8 : List Endpoint := [⟨267, true, (29849/250000)⟩, ⟨78, true, (199569/500000)⟩, ⟨67, true, (98573/1000000)⟩, ⟨178, false, (547657/1000000)⟩, ⟨157, true, (110169/1000000)⟩, ⟨78, false, (634871/1000000)⟩, ⟨17, true, (71351/250000)⟩, ⟨57, true, (133411/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨267, true, (29849/250000)⟩, ⟨78, true, (199569/500000)⟩, ⟨67, true, (98573/1000000)⟩, ⟨178, false, (547657/1000000)⟩, ⟨157, true, (110169/1000000)⟩, ⟨78, false, (634871/1000000)⟩, ⟨17, true, (71351/250000)⟩, ⟨57, true, (133411/1000000)⟩, ⟨27, false, (550313/1000000)⟩, ⟨237, true, (191381/1000000)⟩, ⟨236, true, (122203/1000000)⟩, ⟨456, false, (550313/1000000)⟩, ⟨56, true, (31873/250000)⟩, ⟨378, true, (47199/500000)⟩, ⟨478, true, (122869/1000000)⟩, ⟨468, true, (237591/1000000)⟩, ⟨156, true, (36889/125000)⟩, ⟨567, true, (99559/1000000)⟩, ⟨367, true, (213287/1000000)⟩, ⟨356, true, (45019/100000)⟩, ⟨346, true, (238547/1000000)⟩, ⟨246, true, (163371/1000000)⟩, ⟨368, true, (94689/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨13, true, (82713/250000)⟩, ⟨47, true, (24339/200000)⟩, ⟨256, true, (17301/100000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨16, false, (247407/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 37, 44, 48, 53, 55, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 92, 93, 95, 96, 97] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [2, 17], ⟨35, true, (352491/500000)⟩⟩, ⟨.polynomial 47, [3, 18], ⟨58, true, (352491/500000)⟩⟩, ⟨.polynomial 48, [62, 60, 23], ⟨24, true, (349371/1000000)⟩⟩, ⟨.polynomial 49, [63, 15, 31], ⟨25, true, (196751/500000)⟩⟩, ⟨.polynomial 50, [64, 6, 4], ⟨27, true, (310969/1000000)⟩⟩, ⟨.polynomial 51, [64, 63, 25], ⟨34, true, (424547/1000000)⟩⟩, ⟨.polynomial 52, [65, 8, 24], ⟨37, true, (20243/50000)⟩⟩, ⟨.polynomial 53, [34, 14, 54], ⟨45, true, (174053/500000)⟩⟩]
def state9 : List Endpoint := [⟨45, true, (174053/500000)⟩, ⟨37, true, (20243/50000)⟩, ⟨34, true, (424547/1000000)⟩, ⟨27, true, (310969/1000000)⟩, ⟨25, true, (196751/500000)⟩, ⟨24, true, (349371/1000000)⟩, ⟨58, true, (352491/500000)⟩, ⟨35, true, (352491/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [66, 65, 23], ⟨48, true, (423591/1000000)⟩⟩, ⟨.polynomial 55, [18, 63, 57], ⟨235, true, (377381/1000000)⟩⟩, ⟨.polynomial 56, [57, 55, 14], ⟨145, true, (296169/1000000)⟩⟩, ⟨.polynomial 2, [73, 9, 7, 41, 51], ⟨28, true, (118439/1000000)⟩⟩, ⟨.polynomial 3, [9, 37, 73, 4, 55], ⟨14, true, (282023/1000000)⟩⟩, ⟨.polynomial 4, [74, 11, 1, 38, 56], ⟨18, true, (83237/250000)⟩⟩, ⟨.polynomial 57, [75, 16, 74, 20, 22], ⟨16, true, (49103/500000)⟩⟩, ⟨.polynomial 6, [7, 72, 73, 13, 52], ⟨56, true, (8129/62500)⟩⟩]
def state10 : List Endpoint := [⟨56, true, (8129/62500)⟩, ⟨16, true, (49103/500000)⟩, ⟨18, true, (83237/250000)⟩, ⟨14, true, (282023/1000000)⟩, ⟨28, true, (118439/1000000)⟩, ⟨145, true, (296169/1000000)⟩, ⟨235, true, (377381/1000000)⟩, ⟨48, true, (423591/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 10, [78, 45, 15, 72, 51], ⟨38, true, (99139/1000000)⟩⟩, ⟨.polynomial 58, [11, 65, 10, 69, 57], ⟨347, true, (51047/500000)⟩⟩, ⟨.polynomial 12, [14, 66, 17, 72, 53], ⟨57, true, (135671/1000000)⟩⟩, ⟨.polynomial 59, [25, 33, 20, 64, 22], ⟨47, true, (13181/100000)⟩⟩, ⟨.polynomial 13, [3, 66, 18, 70, 57], ⟨358, true, (19863/200000)⟩⟩, ⟨.polynomial 15, [72, 2, 66, 20, 3, 46, 59], ⟨137, true, (219751/1000000)⟩⟩, ⟨.polynomial 60, [14, 78, 13, 12, 45, 46, 58], ⟨234, true, (74289/500000)⟩⟩, ⟨.polynomial 61, [17, 76, 74, 83, 10, 33, 62], ⟨246, true, (171847/1000000)⟩⟩]
def state11 : List Endpoint := [⟨246, true, (171847/1000000)⟩, ⟨234, true, (74289/500000)⟩, ⟨137, true, (219751/1000000)⟩, ⟨358, true, (19863/200000)⟩, ⟨47, true, (13181/100000)⟩, ⟨57, true, (135671/1000000)⟩, ⟨347, true, (51047/500000)⟩, ⟨38, true, (99139/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 20, [23, 77, 73, 84, 49, 34, 63], ⟨256, true, (52701/250000)⟩⟩, ⟨.polynomial 62, [3, 85, 31, 35, 18, 78, 64], ⟨267, true, (140859/1000000)⟩⟩, ⟨.polynomial 63, [23, 74, 6, 16, 21, 78, 66], ⟨247, true, (137639/1000000)⟩⟩, ⟨.polynomial 64, [19, 49, 73, 86, 18, 46, 63], ⟨346, true, (265041/1000000)⟩⟩, ⟨.polynomial 65, [20, 41, 74, 21, 19, 76, 64], ⟨347, true, (125393/1000000)⟩⟩, ⟨.polynomial 22, [19, 74, 77, 84, 83, 80, 62], ⟨237, true, (99063/500000)⟩⟩, ⟨.polynomial 66, [29, 75, 55, 1, 56, 77, 64], ⟨47, true, (7491/50000)⟩⟩, ⟨.polynomial 67, [30, 45, 10, 0, 14, 78, 67], ⟨347, true, (126321/1000000)⟩⟩]
def state12 : List Endpoint := [⟨347, true, (126321/1000000)⟩, ⟨47, true, (7491/50000)⟩, ⟨237, true, (99063/500000)⟩, ⟨347, true, (125393/1000000)⟩, ⟨346, true, (265041/1000000)⟩, ⟨247, true, (137639/1000000)⟩, ⟨267, true, (140859/1000000)⟩, ⟨256, true, (52701/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨347, true, (126321/1000000)⟩, ⟨237, true, (99063/500000)⟩, ⟨346, true, (265041/1000000)⟩, ⟨247, true, (137639/1000000)⟩, ⟨267, true, (140859/1000000)⟩, ⟨256, true, (52701/250000)⟩, ⟨246, true, (171847/1000000)⟩, ⟨234, true, (74289/500000)⟩, ⟨358, true, (19863/200000)⟩, ⟨57, true, (135671/1000000)⟩, ⟨38, true, (99139/1000000)⟩, ⟨56, true, (8129/62500)⟩, ⟨16, true, (49103/500000)⟩, ⟨18, true, (83237/250000)⟩, ⟨145, true, (296169/1000000)⟩, ⟨235, true, (377381/1000000)⟩, ⟨48, true, (423591/1000000)⟩, ⟨37, true, (20243/50000)⟩, ⟨25, true, (196751/500000)⟩, ⟨58, true, (352491/500000)⟩, ⟨35, true, (352491/500000)⟩, ⟨78, true, (199569/500000)⟩, ⟨67, true, (98573/1000000)⟩, ⟨157, true, (110169/1000000)⟩, ⟨78, false, (634871/1000000)⟩, ⟨17, true, (71351/250000)⟩, ⟨456, false, (550313/1000000)⟩, ⟨378, true, (47199/500000)⟩, ⟨478, true, (122869/1000000)⟩, ⟨156, true, (36889/125000)⟩, ⟨567, true, (99559/1000000)⟩, ⟨356, true, (45019/100000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 2, 4, 5, 6, 7, 8, 9, 11, 13, 15, 16, 17, 18, 21, 22, 23, 25, 28, 30, 31, 33, 34, 36, 37, 38, 43, 45, 46, 48, 49, 51, 55, 56, 57, 63, 64, 65, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 94] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 25, [34, 28, 13, 48, 19, 46, 36], ⟨47, true, (19481/125000)⟩⟩, ⟨.polynomial 68, [32, 17, 12, 52, 60, 48, 42], ⟨468, true, (48247/200000)⟩⟩, ⟨.polynomial 69, [54, 32, 48, 33, 2, 31, 28], ⟨137, true, (220603/1000000)⟩⟩, ⟨.polynomial 27, [64, 32, 18, 15, 23, 57, 47], ⟨136, true, (94253/500000)⟩⟩, ⟨.polynomial 70, [12, 16, 23, 0, 14, 33, 45], ⟨168, true, (98063/500000)⟩⟩, ⟨.polynomial 29, [52, 30, 24, 51, 21, 28, 44], ⟨178, true, (201119/1000000)⟩⟩, ⟨.polynomial 71, [67, 51, 21, 27, 24, 33, 47], ⟨278, true, (224099/1000000)⟩⟩, ⟨.polynomial 72, [40, 25, 48], ⟨235, false, (731993/1000000)⟩⟩]
def state13 : List Endpoint := [⟨235, false, (731993/1000000)⟩, ⟨278, true, (224099/1000000)⟩, ⟨178, true, (201119/1000000)⟩, ⟨168, true, (98063/500000)⟩, ⟨136, true, (94253/500000)⟩, ⟨137, true, (220603/1000000)⟩, ⟨468, true, (48247/200000)⟩, ⟨47, true, (19481/125000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 30, [68, 66, 14], ⟨24, true, (357847/1000000)⟩⟩, ⟨.polynomial 31, [69, 20, 14], ⟨25, true, (108467/250000)⟩⟩, ⟨.polynomial 73, [70, 22, 64], ⟨12, true, (142103/500000)⟩⟩, ⟨.polynomial 74, [71, 33, 15], ⟨27, true, (20777/62500)⟩⟩, ⟨.polynomial 32, [71, 70, 14], ⟨34, true, (451041/1000000)⟩⟩, ⟨.polynomial 33, [72, 25, 9], ⟨13, true, (5933/15625)⟩⟩, ⟨.polynomial 35, [13, 23, 62], ⟨45, true, (384519/1000000)⟩⟩, ⟨.polynomial 75, [0, 53, 47], ⟨48, false, (46311/62500)⟩⟩]
def state14 : List Endpoint := [⟨48, false, (46311/62500)⟩, ⟨45, true, (384519/1000000)⟩, ⟨13, true, (5933/15625)⟩, ⟨34, true, (451041/1000000)⟩, ⟨27, true, (20777/62500)⟩, ⟨12, true, (142103/500000)⟩, ⟨25, true, (108467/250000)⟩, ⟨24, true, (357847/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 36, [74, 73, 14], ⟨48, true, (85447/200000)⟩⟩, ⟨.polynomial 37, [29, 74, 12], ⟨18, true, (96833/250000)⟩⟩, ⟨.polynomial 39, [19, 73, 67], ⟨235, true, (192063/500000)⟩⟩, ⟨.polynomial 76, [22, 74, 67], ⟨245, true, (323639/1000000)⟩⟩, ⟨.polynomial 40, [75, 13, 65], ⟨258, true, (410099/1000000)⟩⟩, ⟨.polynomial 41, [44, 66, 15], ⟨158, true, (6317/15625)⟩⟩, ⟨.polynomial 77, [10, 46], ⟨28, true, (1009/8000)⟩⟩, ⟨.polynomial 43, [12], ⟨15, true, (142103/500000)⟩⟩]
def state15 : List Endpoint := [⟨15, true, (142103/500000)⟩, ⟨28, true, (1009/8000)⟩, ⟨158, true, (6317/15625)⟩, ⟨258, true, (410099/1000000)⟩, ⟨245, true, (323639/1000000)⟩, ⟨235, true, (192063/500000)⟩, ⟨18, true, (96833/250000)⟩, ⟨48, true, (85447/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [68, 29, 35, 84, 34, 80, 32], ⟨368, true, (47863/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [68, 79, 37, 85, 12, 32, 77], ⟨346, true, (272669/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [69, 80, 38, 86, 46, 7, 76], ⟨356, true, (23081/50000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [70, 81, 39, 87, 44, 28, 24], ⟨367, true, (247309/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [71, 82, 40, 88, 13, 8, 42], ⟨456, true, (321351/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [72, 83, 41, 89, 38, 84, 52], ⟨567, true, (1323/12500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [73, 84, 42, 90, 49, 9, 8], ⟨568, true, (470127/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [74, 85, 43, 91, 52, 24, 25], ⟨678, true, (15551/62500)⟩⟩]
def state16 : List Endpoint := [⟨678, true, (15551/62500)⟩, ⟨568, true, (470127/1000000)⟩, ⟨567, true, (1323/12500)⟩, ⟨456, true, (321351/1000000)⟩, ⟨367, true, (247309/1000000)⟩, ⟨356, true, (23081/50000)⟩, ⟨346, true, (272669/1000000)⟩, ⟨368, true, (47863/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [74, 6, 90, 91, 8, 82, 46], ⟨156, true, (301067/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [74, 6, 44, 92, 16, 84, 80], ⟨468, true, (26903/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [75, 83, 43, 51, 44, 72], ⟨78, false, (316239/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [76, 84, 44, 52, 18, 86, 82], ⟨478, true, (128463/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [75, 84, 45, 35, 46, 87, 44], ⟨378, true, (95253/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [21, 3, 94, 95, 22, 56], ⟨56, true, (136743/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [22, 4, 95, 96, 79, 91, 46], ⟨356, false, (62851/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,8, true⟩, [77, 8, 96, 1, 77], ⟨68, false, (2157/8000)⟩⟩]
def state17 : List Endpoint := [⟨68, false, (2157/8000)⟩, ⟨356, false, (62851/100000)⟩, ⟨56, true, (136743/1000000)⟩, ⟨378, true, (95253/1000000)⟩, ⟨478, true, (128463/1000000)⟩, ⟨78, false, (316239/500000)⟩, ⟨468, true, (26903/100000)⟩, ⟨156, true, (301067/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨68, false, (2157/8000)⟩, ⟨356, false, (62851/100000)⟩, ⟨56, true, (136743/1000000)⟩, ⟨378, true, (95253/1000000)⟩, ⟨478, true, (128463/1000000)⟩, ⟨78, false, (316239/500000)⟩, ⟨468, true, (26903/100000)⟩, ⟨156, true, (301067/1000000)⟩, ⟨678, true, (15551/62500)⟩, ⟨568, true, (470127/1000000)⟩, ⟨567, true, (1323/12500)⟩, ⟨456, true, (321351/1000000)⟩, ⟨367, true, (247309/1000000)⟩, ⟨356, true, (23081/50000)⟩, ⟨368, true, (47863/500000)⟩, ⟨15, true, (142103/500000)⟩, ⟨28, true, (1009/8000)⟩, ⟨258, true, (410099/1000000)⟩, ⟨235, true, (192063/500000)⟩, ⟨18, true, (96833/250000)⟩, ⟨48, false, (46311/62500)⟩, ⟨13, true, (5933/15625)⟩, ⟨34, true, (451041/1000000)⟩, ⟨12, true, (142103/500000)⟩, ⟨25, true, (108467/250000)⟩, ⟨24, true, (357847/1000000)⟩, ⟨235, false, (731993/1000000)⟩, ⟨168, true, (98063/500000)⟩, ⟨137, true, (220603/1000000)⟩, ⟨47, true, (19481/125000)⟩, ⟨347, true, (126321/1000000)⟩, ⟨267, true, (140859/1000000)⟩, ⟨256, true, (52701/250000)⟩, ⟨358, true, (19863/200000)⟩, ⟨57, true, (135671/1000000)⟩, ⟨38, true, (99139/1000000)⟩, ⟨35, true, (352491/500000)⟩, ⟨78, true, (199569/500000)⟩, ⟨67, true, (98573/1000000)⟩, ⟨17, true, (71351/250000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 21, 22, 24, 26, 27, 29, 30, 31, 32, 35, 37, 39, 40, 44, 45, 48, 49, 50, 60, 61, 62, 65, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [45, 9, 64, 2, 68, 18, 63], ⟨236, true, (123889/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [46, 53, 38, 35, 69, 19, 64], ⟨237, true, (225573/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,1, true⟩, [7, 10, 66, 40, 41, 21], ⟨16, true, (25583/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [29, 59, 65, 1, 27, 39], ⟨57, true, (144691/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,1, true⟩, [30, 60, 66, 2, 27, 25, 19], ⟨17, true, (14817/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [6, 15, 17, 61, 40, 50, 5], ⟨78, false, (311201/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [7, 16, 18, 62, 63, 13], ⟨157, true, (116019/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [51, 0, 60, 62, 29, 43, 28], ⟨37, true, (89329/200000)⟩⟩]
def state18 : List Endpoint := [⟨37, true, (89329/200000)⟩, ⟨157, true, (116019/1000000)⟩, ⟨78, false, (311201/500000)⟩, ⟨17, true, (14817/50000)⟩, ⟨57, true, (144691/1000000)⟩, ⟨16, true, (25583/250000)⟩, ⟨237, true, (225573/1000000)⟩, ⟨236, true, (123889/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [52, 1, 61, 63, 73, 10, 5], ⟨67, true, (4063/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [53, 2, 62, 64, 15, 18, 36], ⟨678, true, (255093/1000000)⟩⟩, ⟨.polynomial 46, [1, 20], ⟨35, true, (142853/200000)⟩⟩, ⟨.polynomial 47, [2, 21], ⟨58, true, (142853/200000)⟩⟩, ⟨.polynomial 49, [79, 14, 44], ⟨25, true, (440547/1000000)⟩⟩, ⟨.polynomial 50, [80, 4, 44], ⟨27, true, (167717/500000)⟩⟩, ⟨.polynomial 53, [43, 10, 69], ⟨45, true, (393539/1000000)⟩⟩, ⟨.polynomial 54, [80, 79, 21], ⟨48, true, (45503/100000)⟩⟩]
def state19 : List Endpoint := [⟨48, true, (45503/100000)⟩, ⟨45, true, (393539/1000000)⟩, ⟨27, true, (167717/500000)⟩, ⟨25, true, (440547/1000000)⟩, ⟨58, true, (142853/200000)⟩, ⟨35, true, (142853/200000)⟩, ⟨678, true, (255093/1000000)⟩, ⟨67, true, (4063/40000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 78, [13, 80, 43], ⟨18, true, (195729/500000)⟩⟩, ⟨.polynomial 79, [8, 81, 7], ⟨78, true, (112417/250000)⟩⟩, ⟨.polynomial 55, [16, 80, 74], ⟨235, true, (411573/1000000)⟩⟩, ⟨.polynomial 80, [75, 47, 12], ⟨135, true, (214811/500000)⟩⟩, ⟨.polynomial 6, [5, 84, 85, 8, 40], ⟨56, true, (869/6250)⟩⟩, ⟨.polynomial 81, [16, 85, 4, 12, 15], ⟨16, true, (27041/250000)⟩⟩, ⟨.polynomial 10, [90, 55, 11, 85, 48], ⟨38, true, (20673/200000)⟩⟩, ⟨.polynomial 12, [10, 79, 12, 85, 49], ⟨57, true, (146719/1000000)⟩⟩]
def state20 : List Endpoint := [⟨57, true, (146719/1000000)⟩, ⟨38, true, (20673/200000)⟩, ⟨16, true, (27041/250000)⟩, ⟨56, true, (869/6250)⟩, ⟨135, true, (214811/500000)⟩, ⟨235, true, (411573/1000000)⟩, ⟨78, true, (112417/250000)⟩, ⟨18, true, (195729/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 82, [4, 34, 80, 31, 25], ⟨157, true, (3653/31250)⟩⟩, ⟨.polynomial 13, [2, 79, 13, 83, 45], ⟨358, true, (5131/50000)⟩⟩, ⟨.polynomial 15, [85, 2, 79, 15, 56, 41, 72], ⟨137, true, (238547/1000000)⟩⟩, ⟨.polynomial 60, [12, 90, 11, 8, 67, 68, 72], ⟨234, true, (92343/500000)⟩⟩, ⟨.polynomial 83, [4, 91, 80, 96, 10, 9, 73], ⟨237, true, (29573/125000)⟩⟩, ⟨.polynomial 20, [18, 90, 9, 96, 44, 28, 76], ⟨256, true, (42907/200000)⟩⟩, ⟨.polynomial 62, [3, 97, 25, 29, 22, 91, 77], ⟨267, true, (76089/500000)⟩⟩, ⟨.polynomial 63, [56, 87, 60, 12, 17, 91, 79], ⟨247, true, (9901/62500)⟩⟩]
def state21 : List Endpoint := [⟨247, true, (9901/62500)⟩, ⟨267, true, (76089/500000)⟩, ⟨256, true, (42907/200000)⟩, ⟨237, true, (29573/125000)⟩, ⟨234, true, (92343/500000)⟩, ⟨137, true, (238547/1000000)⟩, ⟨358, true, (5131/50000)⟩, ⟨157, true, (3653/31250)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨247, true, (9901/62500)⟩, ⟨267, true, (76089/500000)⟩, ⟨256, true, (42907/200000)⟩, ⟨237, true, (29573/125000)⟩, ⟨234, true, (92343/500000)⟩, ⟨137, true, (238547/1000000)⟩, ⟨358, true, (5131/50000)⟩, ⟨157, true, (3653/31250)⟩, ⟨57, true, (146719/1000000)⟩, ⟨38, true, (20673/200000)⟩, ⟨16, true, (27041/250000)⟩, ⟨56, true, (869/6250)⟩, ⟨235, true, (411573/1000000)⟩, ⟨78, true, (112417/250000)⟩, ⟨18, true, (195729/500000)⟩, ⟨48, true, (45503/100000)⟩, ⟨45, true, (393539/1000000)⟩, ⟨25, true, (440547/1000000)⟩, ⟨58, true, (142853/200000)⟩, ⟨35, true, (142853/200000)⟩, ⟨67, true, (4063/40000)⟩, ⟨37, true, (89329/200000)⟩, ⟨78, false, (311201/500000)⟩, ⟨17, true, (14817/50000)⟩, ⟨356, false, (62851/100000)⟩, ⟨378, true, (95253/1000000)⟩, ⟨478, true, (128463/1000000)⟩, ⟨156, true, (301067/1000000)⟩, ⟨568, true, (470127/1000000)⟩, ⟨456, true, (321351/1000000)⟩, ⟨356, true, (23081/50000)⟩, ⟨368, true, (47863/500000)⟩, ⟨15, true, (142103/500000)⟩, ⟨28, true, (1009/8000)⟩, ⟨258, true, (410099/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 26, 27, 33, 35, 36, 39, 41, 43, 45, 46, 47, 48, 49, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 64, [16, 31, 49, 59, 15, 30, 40], ⟨346, true, (18281/62500)⟩⟩, ⟨.polynomial 65, [17, 26, 50, 22, 16, 52, 41], ⟨347, true, (138439/1000000)⟩⟩, ⟨.polynomial 25, [34, 28, 16, 52, 20, 50, 40], ⟨47, true, (2594/15625)⟩⟩, ⟨.polynomial 27, [64, 30, 15, 13, 22, 57, 49], ⟨136, true, (201367/1000000)⟩⟩, ⟨.polynomial 28, [38, 14, 22, 58, 37, 31, 50], ⟨168, true, (215589/1000000)⟩⟩, ⟨.polynomial 29, [54, 28, 23, 53, 20, 12, 46], ⟨178, true, (2133/10000)⟩⟩, ⟨.polynomial 84, [67, 34, 18, 63, 23, 37, 49], ⟨268, true, (70833/500000)⟩⟩, ⟨.polynomial 71, [68, 54, 19, 20, 24, 32, 50], ⟨278, true, (268893/1000000)⟩⟩]
def state22 : List Endpoint := [⟨278, true, (268893/1000000)⟩, ⟨268, true, (70833/500000)⟩, ⟨178, true, (2133/10000)⟩, ⟨168, true, (215589/1000000)⟩, ⟨136, true, (201367/1000000)⟩, ⟨47, true, (2594/15625)⟩, ⟨347, true, (138439/1000000)⟩, ⟨346, true, (18281/62500)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 72, [44, 25, 51], ⟨235, false, (171237/250000)⟩⟩, ⟨.polynomial 31, [69, 20, 11], ⟨25, true, (17863/40000)⟩⟩, ⟨.polynomial 73, [70, 20, 64], ⟨12, true, (73541/250000)⟩⟩, ⟨.polynomial 74, [71, 31, 12], ⟨27, true, (346753/1000000)⟩⟩, ⟨.polynomial 32, [71, 70, 11], ⟨34, true, (14953/31250)⟩⟩, ⟨.polynomial 33, [72, 23, 9], ⟨13, true, (402531/1000000)⟩⟩, ⟨.polynomial 35, [11, 22, 64], ⟨45, true, (81147/200000)⟩⟩, ⟨.polynomial 75, [30, 55, 50], ⟨45, false, (134093/200000)⟩⟩]
def state23 : List Endpoint := [⟨45, false, (134093/200000)⟩, ⟨45, true, (81147/200000)⟩, ⟨13, true, (402531/1000000)⟩, ⟨34, true, (14953/31250)⟩, ⟨27, true, (346753/1000000)⟩, ⟨12, true, (73541/250000)⟩, ⟨25, true, (17863/40000)⟩, ⟨235, false, (171237/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 75, [1, 56, 51], ⟨48, false, (8997/12500)⟩⟩, ⟨.polynomial 37, [27, 74, 12], ⟨18, true, (416753/1000000)⟩⟩, ⟨.polynomial 39, [21, 73, 69], ⟨235, true, (52823/125000)⟩⟩, ⟨.polynomial 76, [19, 74, 69], ⟨245, true, (10763/31250)⟩⟩, ⟨.polynomial 40, [75, 12, 67], ⟨258, true, (454893/1000000)⟩⟩, ⟨.polynomial 85, [72, 26, 28], ⟨135, true, (448443/1000000)⟩⟩, ⟨.polynomial 86, [72, 70, 29], ⟨145, true, (18931/62500)⟩⟩, ⟨.polynomial 41, [30, 70, 17], ⟨158, true, (105799/250000)⟩⟩]
def state24 : List Endpoint := [⟨158, true, (105799/250000)⟩, ⟨145, true, (18931/62500)⟩, ⟨135, true, (448443/1000000)⟩, ⟨258, true, (454893/1000000)⟩, ⟨245, true, (10763/31250)⟩, ⟨235, true, (52823/125000)⟩, ⟨18, true, (416753/1000000)⟩, ⟨48, false, (8997/12500)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 77, [12, 46], ⟨28, true, (27157/200000)⟩⟩, ⟨.polynomial 87, [54, 49], ⟨345, true, (123919/1000000)⟩⟩, ⟨.polynomial 43, [15], ⟨15, true, (73541/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [73, 29, 38, 87, 36, 83, 33], ⟨368, true, (97519/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [73, 82, 38, 88, 15, 32, 81], ⟨346, true, (299173/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [74, 83, 39, 89, 48, 10, 7], ⟨356, true, (490721/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [75, 84, 40, 90, 51, 33, 35], ⟨367, true, (282079/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [76, 85, 41, 91, 16, 11, 8], ⟨456, true, (13413/40000)⟩⟩]
def state25 : List Endpoint := [⟨456, true, (13413/40000)⟩, ⟨367, true, (282079/1000000)⟩, ⟨356, true, (490721/1000000)⟩, ⟨346, true, (299173/1000000)⟩, ⟨368, true, (97519/1000000)⟩, ⟨15, true, (73541/250000)⟩, ⟨345, true, (123919/1000000)⟩, ⟨28, true, (27157/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [77, 86, 42, 92, 40, 87, 39], ⟨567, true, (54827/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [78, 87, 43, 93, 51, 12, 9], ⟨568, true, (493563/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [79, 88, 44, 94, 47, 26, 28], ⟨678, true, (277893/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [79, 6, 93, 94, 8, 13, 12], ⟨156, true, (156113/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [79, 6, 47, 95, 51, 88, 85], ⟨468, true, (295689/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [80, 88, 45, 58, 46, 77], ⟨78, false, (619473/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [81, 89, 46, 59, 53, 90, 87], ⟨478, true, (131413/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [23, 89, 47, 36, 48, 91, 45], ⟨378, true, (96819/1000000)⟩⟩]
def state26 : List Endpoint := [⟨378, true, (96819/1000000)⟩, ⟨478, true, (131413/1000000)⟩, ⟨78, false, (619473/1000000)⟩, ⟨468, true, (295689/1000000)⟩, ⟨156, true, (156113/500000)⟩, ⟨678, true, (277893/1000000)⟩, ⟨568, true, (493563/1000000)⟩, ⟨567, true, (54827/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨378, true, (96819/1000000)⟩, ⟨478, true, (131413/1000000)⟩, ⟨78, false, (619473/1000000)⟩, ⟨468, true, (295689/1000000)⟩, ⟨156, true, (156113/500000)⟩, ⟨678, true, (277893/1000000)⟩, ⟨568, true, (493563/1000000)⟩, ⟨567, true, (54827/500000)⟩, ⟨456, true, (13413/40000)⟩, ⟨367, true, (282079/1000000)⟩, ⟨356, true, (490721/1000000)⟩, ⟨368, true, (97519/1000000)⟩, ⟨15, true, (73541/250000)⟩, ⟨345, true, (123919/1000000)⟩, ⟨28, true, (27157/200000)⟩, ⟨135, true, (448443/1000000)⟩, ⟨258, true, (454893/1000000)⟩, ⟨235, true, (52823/125000)⟩, ⟨18, true, (416753/1000000)⟩, ⟨48, false, (8997/12500)⟩, ⟨45, false, (134093/200000)⟩, ⟨45, true, (81147/200000)⟩, ⟨13, true, (402531/1000000)⟩, ⟨34, true, (14953/31250)⟩, ⟨12, true, (73541/250000)⟩, ⟨25, true, (17863/40000)⟩, ⟨235, false, (171237/250000)⟩, ⟨268, true, (70833/500000)⟩, ⟨168, true, (215589/1000000)⟩, ⟨47, true, (2594/15625)⟩, ⟨347, true, (138439/1000000)⟩, ⟨256, true, (42907/200000)⟩, ⟨137, true, (238547/1000000)⟩, ⟨358, true, (5131/50000)⟩, ⟨57, true, (146719/1000000)⟩, ⟨38, true, (20673/200000)⟩, ⟨78, true, (112417/250000)⟩, ⟨58, true, (142853/200000)⟩, ⟨35, true, (142853/200000)⟩, ⟨67, true, (4063/40000)⟩, ⟨17, true, (14817/50000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨58, false, (220/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 18, 19, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 33, 35, 37, 38, 42, 45, 46, 48, 49, 53, 58, 59, 60, 63, 75, 76, 77, 78, 79, 80, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [19, 3, 61, 62, 21, 37], ⟨56, true, (72357/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [20, 4, 62, 63, 49, 14, 34], ⟨356, false, (7759/12500)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,8, false⟩, [21, 5, 63, 64, 48, 55], ⟨568, false, (25519/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [49, 9, 64, 2, 68, 20, 63], ⟨236, true, (12797/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [50, 55, 40, 38, 69, 21, 64], ⟨237, true, (131043/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,1, true⟩, [7, 10, 66, 44, 45, 23], ⟨16, true, (112823/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, true⟩, [8, 11, 67, 45, 56, 65, 22], ⟨256, false, (192361/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [33, 62, 66, 2, 32, 45], ⟨57, true, (31523/200000)⟩⟩]
def state27 : List Endpoint := [⟨57, true, (31523/200000)⟩, ⟨256, false, (192361/500000)⟩, ⟨16, true, (112823/1000000)⟩, ⟨237, true, (131043/500000)⟩, ⟨236, true, (12797/100000)⟩, ⟨568, false, (25519/40000)⟩, ⟨356, false, (7759/12500)⟩, ⟨56, true, (72357/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,1, true⟩, [34, 63, 67, 3, 32, 30, 20], ⟨17, true, (308877/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [35, 64, 68, 4, 23, 44, 55], ⟨78, false, (606009/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,4, true⟩, [8, 17, 19, 65, 33, 30, 72], ⟨47, false, (88277/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [9, 18, 20, 66, 26, 15], ⟨157, true, (125999/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [57, 0, 64, 66, 74, 11, 6], ⟨67, true, (52279/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [58, 1, 65, 67, 16, 19, 41], ⟨678, true, (278037/1000000)⟩⟩, ⟨.polynomial 49, [78, 13, 45], ⟨25, true, (452249/1000000)⟩⟩, ⟨.polynomial 88, [78, 14, 25], ⟨35, true, (145687/200000)⟩⟩]
def state28 : List Endpoint := [⟨35, true, (145687/200000)⟩, ⟨25, true, (452249/1000000)⟩, ⟨678, true, (278037/1000000)⟩, ⟨67, true, (52279/500000)⟩, ⟨157, true, (125999/1000000)⟩, ⟨47, false, (88277/250000)⟩, ⟨78, false, (606009/1000000)⟩, ⟨17, true, (308877/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 52, [79, 3, 25], ⟨37, true, (479637/1000000)⟩⟩, ⟨.polynomial 54, [79, 78, 20], ⟨48, true, (481689/1000000)⟩⟩, ⟨.polynomial 89, [17, 79, 24], ⟨58, true, (731277/1000000)⟩⟩, ⟨.polynomial 78, [13, 80, 47], ⟨18, true, (105353/250000)⟩⟩, ⟨.polynomial 79, [7, 81, 6], ⟨78, true, (95119/200000)⟩⟩, ⟨.polynomial 79, [11, 8, 82], ⟨678, false, (408451/1000000)⟩⟩, ⟨.polynomial 55, [17, 81, 77], ⟨235, true, (224043/500000)⟩⟩, ⟨.polynomial 80, [78, 55, 11], ⟨135, true, (228773/500000)⟩⟩]
def state29 : List Endpoint := [⟨135, true, (228773/500000)⟩, ⟨235, true, (224043/500000)⟩, ⟨678, false, (408451/1000000)⟩, ⟨78, true, (95119/200000)⟩, ⟨18, true, (105353/250000)⟩, ⟨58, true, (731277/1000000)⟩, ⟨48, true, (481689/1000000)⟩, ⟨37, true, (479637/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨135, true, (228773/500000)⟩, ⟨235, true, (224043/500000)⟩, ⟨678, false, (408451/1000000)⟩, ⟨78, true, (95119/200000)⟩, ⟨18, true, (105353/250000)⟩, ⟨58, true, (731277/1000000)⟩, ⟨48, true, (481689/1000000)⟩, ⟨37, true, (479637/1000000)⟩, ⟨35, true, (145687/200000)⟩, ⟨25, true, (452249/1000000)⟩, ⟨67, true, (52279/500000)⟩, ⟨47, false, (88277/250000)⟩, ⟨78, false, (606009/1000000)⟩, ⟨17, true, (308877/1000000)⟩, ⟨57, true, (31523/200000)⟩, ⟨256, false, (192361/500000)⟩, ⟨236, true, (12797/100000)⟩, ⟨568, false, (25519/40000)⟩, ⟨356, false, (7759/12500)⟩, ⟨378, true, (96819/1000000)⟩, ⟨478, true, (131413/1000000)⟩, ⟨156, true, (156113/500000)⟩, ⟨568, true, (493563/1000000)⟩, ⟨567, true, (54827/500000)⟩, ⟨456, true, (13413/40000)⟩, ⟨367, true, (282079/1000000)⟩, ⟨356, true, (490721/1000000)⟩, ⟨368, true, (97519/1000000)⟩, ⟨15, true, (73541/250000)⟩, ⟨48, false, (8997/12500)⟩, ⟨45, false, (134093/200000)⟩, ⟨235, false, (171237/250000)⟩, ⟨268, true, (70833/500000)⟩, ⟨47, true, (2594/15625)⟩, ⟨347, true, (138439/1000000)⟩, ⟨358, true, (5131/50000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨58, false, (220/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 20, 21, 22, 24, 25, 28, 30, 31, 32, 33, 34, 35, 36, 43, 44, 50, 51, 53, 54, 57, 65, 66, 67, 68, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 90, [14, 54, 5, 10, 12], ⟨56, true, (150359/1000000)⟩⟩, ⟨.polynomial 81, [14, 55, 5, 11, 13], ⟨16, true, (120109/1000000)⟩⟩, ⟨.polynomial 10, [59, 37, 10, 55, 33], ⟨38, true, (112837/1000000)⟩⟩, ⟨.polynomial 12, [12, 51, 11, 55, 34], ⟨57, true, (160309/1000000)⟩⟩, ⟨.polynomial 91, [0, 39, 9, 52, 47], ⟨578, true, (2409/25000)⟩⟩, ⟨.polynomial 82, [5, 28, 53, 26, 23], ⟨157, true, (127607/1000000)⟩⟩, ⟨.polynomial 92, [5, 33, 60, 32, 23], ⟨36, true, (94517/1000000)⟩⟩, ⟨.polynomial 93, [17, 29, 61, 30, 9], ⟨56, true, (9457/62500)⟩⟩]
def state30 : List Endpoint := [⟨56, true, (9457/62500)⟩, ⟨36, true, (94517/1000000)⟩, ⟨157, true, (127607/1000000)⟩, ⟨578, true, (2409/25000)⟩, ⟨57, true, (160309/1000000)⟩, ⟨38, true, (112837/1000000)⟩, ⟨16, true, (120109/1000000)⟩, ⟨56, true, (150359/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 94, [24, 29, 59, 34, 23], ⟨136, true, (222479/1000000)⟩⟩, ⟨.polynomial 95, [60, 31, 41, 30, 24], ⟨168, true, (234281/1000000)⟩⟩, ⟨.polynomial 59, [23, 30, 13, 55, 21], ⟨178, true, (60053/250000)⟩⟩, ⟨.polynomial 13, [8, 57, 16, 60, 40], ⟨358, true, (109067/1000000)⟩⟩, ⟨.polynomial 96, [39, 1, 31, 2, 14], ⟨138, true, (22577/200000)⟩⟩, ⟨.polynomial 15, [63, 9, 58, 21, 47, 41, 43], ⟨137, true, (263259/1000000)⟩⟩, ⟨.polynomial 97, [60, 21, 2, 47, 63, 10, 26], ⟨345, true, (64043/500000)⟩⟩, ⟨.polynomial 98, [0, 69, 39, 12, 41, 21, 56], ⟨346, true, (326441/1000000)⟩⟩]
def state31 : List Endpoint := [⟨346, true, (326441/1000000)⟩, ⟨345, true, (64043/500000)⟩, ⟨137, true, (263259/1000000)⟩, ⟨138, true, (22577/200000)⟩, ⟨358, true, (109067/1000000)⟩, ⟨178, true, (60053/250000)⟩, ⟨168, true, (234281/1000000)⟩, ⟨136, true, (222479/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 83, [12, 69, 11, 73, 19, 17, 57], ⟨237, true, (270369/1000000)⟩⟩, ⟨.polynomial 20, [25, 68, 17, 73, 45, 33, 59], ⟨256, true, (44831/200000)⟩⟩, ⟨.polynomial 25, [46, 38, 22, 65, 23, 63, 57], ⟨47, true, (86889/500000)⟩⟩, ⟨.polynomial 68, [45, 25, 11, 68, 12, 65, 62], ⟨468, true, (59153/200000)⟩⟩, ⟨.polynomial 70, [8, 18, 25, 11, 17, 41, 63], ⟨168, true, (240759/1000000)⟩⟩, ⟨.polynomial 71, [78, 16, 22, 24, 30, 40, 64], ⟨278, true, (75829/250000)⟩⟩, ⟨.polynomial 72, [59, 65, 23], ⟨25, false, (677409/1000000)⟩⟩, ⟨.polynomial 72, [60, 32, 66], ⟨235, false, (336623/500000)⟩⟩]
def state32 : List Endpoint := [⟨235, false, (336623/500000)⟩, ⟨25, false, (677409/1000000)⟩, ⟨278, true, (75829/250000)⟩, ⟨168, true, (240759/1000000)⟩, ⟨468, true, (59153/200000)⟩, ⟨47, true, (86889/500000)⟩, ⟨256, true, (44831/200000)⟩, ⟨237, true, (270369/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨235, false, (336623/500000)⟩, ⟨25, false, (677409/1000000)⟩, ⟨278, true, (75829/250000)⟩, ⟨168, true, (240759/1000000)⟩, ⟨468, true, (59153/200000)⟩, ⟨47, true, (86889/500000)⟩, ⟨256, true, (44831/200000)⟩, ⟨237, true, (270369/1000000)⟩, ⟨346, true, (326441/1000000)⟩, ⟨137, true, (263259/1000000)⟩, ⟨138, true, (22577/200000)⟩, ⟨358, true, (109067/1000000)⟩, ⟨178, true, (60053/250000)⟩, ⟨136, true, (222479/1000000)⟩, ⟨56, true, (9457/62500)⟩, ⟨36, true, (94517/1000000)⟩, ⟨157, true, (127607/1000000)⟩, ⟨578, true, (2409/25000)⟩, ⟨57, true, (160309/1000000)⟩, ⟨38, true, (112837/1000000)⟩, ⟨16, true, (120109/1000000)⟩, ⟨78, true, (95119/200000)⟩, ⟨48, true, (481689/1000000)⟩, ⟨67, true, (52279/500000)⟩, ⟨17, true, (308877/1000000)⟩, ⟨568, true, (493563/1000000)⟩, ⟨367, true, (282079/1000000)⟩, ⟨356, true, (490721/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨58, false, (220/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 27, 30, 34, 37, 46, 49, 50, 60, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 73, [45, 20, 40], ⟨12, true, (306109/1000000)⟩⟩, ⟨.polynomial 32, [16, 45, 9], ⟨34, true, (256979/500000)⟩⟩, ⟨.polynomial 99, [17, 16, 29], ⟨35, true, (14731/20000)⟩⟩, ⟨.polynomial 100, [36, 21, 41], ⟨37, false, (311593/500000)⟩⟩, ⟨.polynomial 33, [19, 24, 17], ⟨13, true, (87421/200000)⟩⟩, ⟨.polynomial 34, [20, 28, 31], ⟨37, true, (240577/500000)⟩⟩, ⟨.polynomial 35, [11, 24, 43], ⟨45, true, (427087/1000000)⟩⟩, ⟨.polynomial 75, [29, 38, 35], ⟨45, false, (321903/500000)⟩⟩]
def state33 : List Endpoint := [⟨45, false, (321903/500000)⟩, ⟨45, true, (427087/1000000)⟩, ⟨37, true, (240577/500000)⟩, ⟨13, true, (87421/200000)⟩, ⟨37, false, (311593/500000)⟩, ⟨35, true, (14731/20000)⟩, ⟨34, true, (256979/500000)⟩, ⟨12, true, (306109/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 75, [1, 39, 36], ⟨48, false, (87301/125000)⟩⟩, ⟨.polynomial 36, [53, 52, 13], ⟨48, true, (96353/200000)⟩⟩, ⟨.polynomial 101, [24, 53, 35], ⟨58, true, (5903/8000)⟩⟩, ⟨.polynomial 102, [29, 42, 32], ⟨578, false, (240591/1000000)⟩⟩, ⟨.polynomial 37, [32, 55, 15], ⟨18, true, (113467/250000)⟩⟩, ⟨.polynomial 39, [20, 54, 51], ⟨235, true, (456369/1000000)⟩⟩, ⟨.polynomial 40, [55, 16, 31], ⟨258, true, (123169/250000)⟩⟩, ⟨.polynomial 85, [53, 24, 31], ⟨135, true, (241933/500000)⟩⟩]
def state34 : List Endpoint := [⟨135, true, (241933/500000)⟩, ⟨258, true, (123169/250000)⟩, ⟨235, true, (456369/1000000)⟩, ⟨18, true, (113467/250000)⟩, ⟨578, false, (240591/1000000)⟩, ⟨58, true, (5903/8000)⟩, ⟨48, true, (96353/200000)⟩, ⟨48, false, (87301/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 86, [53, 51, 32], ⟨145, true, (313607/1000000)⟩⟩, ⟨.polynomial 41, [33, 34, 29], ⟨158, true, (464179/1000000)⟩⟩, ⟨.polynomial 103, [42, 47], ⟨167, true, (3659/15625)⟩⟩, ⟨.polynomial 43, [18], ⟨15, true, (306109/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [21, 26, 34, 65, 39, 62, 31], ⟨368, true, (101769/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [55, 61, 41, 66, 18, 7, 5], ⟨356, true, (52239/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [56, 62, 42, 67, 16, 29, 31], ⟨367, true, (62397/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [57, 63, 43, 68, 41, 64, 39], ⟨567, true, (114869/1000000)⟩⟩]
def state35 : List Endpoint := [⟨567, true, (114869/1000000)⟩, ⟨367, true, (62397/200000)⟩, ⟨356, true, (52239/100000)⟩, ⟨368, true, (101769/1000000)⟩, ⟨15, true, (306109/1000000)⟩, ⟨167, true, (3659/15625)⟩, ⟨158, true, (464179/1000000)⟩, ⟨145, true, (313607/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [58, 64, 44, 69, 13, 9, 6], ⟨568, true, (106161/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [59, 65, 45, 70, 46, 27, 37], ⟨678, true, (19263/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [59, 4, 40, 41, 59], ⟨36, false, (202793/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [60, 5, 41, 42, 17, 66, 63], ⟨468, true, (324703/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [61, 66, 46, 22, 47, 59], ⟨78, false, (150637/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [62, 67, 47, 23, 19, 68, 65], ⟨478, true, (134249/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [63, 68, 48, 24, 19, 41], ⟨578, true, (307/3125)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,8, true⟩, [27, 8, 54, 46, 50, 2], ⟨68, false, (45217/250000)⟩⟩]
def state36 : List Endpoint := [⟨68, false, (45217/250000)⟩, ⟨578, true, (307/3125)⟩, ⟨478, true, (134249/1000000)⟩, ⟨78, false, (150637/250000)⟩, ⟨468, true, (324703/1000000)⟩, ⟨36, false, (202793/1000000)⟩, ⟨678, true, (19263/62500)⟩, ⟨568, true, (106161/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [24, 69, 50, 37, 51, 71, 43], ⟨378, true, (50101/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [24, 5, 76, 77, 26, 22], ⟨56, true, (77563/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,1, false⟩, [25, 6, 77, 78, 14, 17, 16], ⟨156, true, (82039/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [66, 10, 78, 1, 32, 54], ⟨36, true, (98121/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [67, 11, 79, 2, 82, 22, 78], ⟨236, true, (26311/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [68, 6, 58, 55, 83, 23, 79], ⟨237, true, (290167/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [69, 7, 59, 56, 71, 49], ⟨357, false, (110321/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,1, true⟩, [10, 13, 82, 62, 63, 26], ⟨16, true, (126431/1000000)⟩⟩]
def state37 : List Endpoint := [⟨16, true, (126431/1000000)⟩, ⟨357, false, (110321/500000)⟩, ⟨237, true, (290167/1000000)⟩, ⟨236, true, (26311/200000)⟩, ⟨36, true, (98121/1000000)⟩, ⟨156, true, (82039/250000)⟩, ⟨56, true, (77563/500000)⟩, ⟨378, true, (50101/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨16, true, (126431/1000000)⟩, ⟨357, false, (110321/500000)⟩, ⟨237, true, (290167/1000000)⟩, ⟨236, true, (26311/200000)⟩, ⟨36, true, (98121/1000000)⟩, ⟨156, true, (82039/250000)⟩, ⟨56, true, (77563/500000)⟩, ⟨378, true, (50101/500000)⟩, ⟨68, false, (45217/250000)⟩, ⟨478, true, (134249/1000000)⟩, ⟨78, false, (150637/250000)⟩, ⟨468, true, (324703/1000000)⟩, ⟨36, false, (202793/1000000)⟩, ⟨678, true, (19263/62500)⟩, ⟨568, true, (106161/200000)⟩, ⟨567, true, (114869/1000000)⟩, ⟨367, true, (62397/200000)⟩, ⟨356, true, (52239/100000)⟩, ⟨368, true, (101769/1000000)⟩, ⟨15, true, (306109/1000000)⟩, ⟨167, true, (3659/15625)⟩, ⟨135, true, (241933/500000)⟩, ⟨258, true, (123169/250000)⟩, ⟨578, false, (240591/1000000)⟩, ⟨45, false, (321903/500000)⟩, ⟨13, true, (87421/200000)⟩, ⟨34, true, (256979/500000)⟩, ⟨12, true, (306109/1000000)⟩, ⟨235, false, (336623/500000)⟩, ⟨25, false, (677409/1000000)⟩, ⟨168, true, (240759/1000000)⟩, ⟨137, true, (263259/1000000)⟩, ⟨138, true, (22577/200000)⟩, ⟨358, true, (109067/1000000)⟩, ⟨38, true, (112837/1000000)⟩, ⟨67, true, (52279/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨58, false, (220/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 28, 32, 35, 38, 39, 40, 41, 43, 49, 50, 51, 59, 63, 70, 71, 72, 73, 74, 75, 77, 78, 80, 81, 82, 83, 84, 85, 86] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,5, true⟩, [10, 13, 47, 35, 29, 45, 22], ⟨256, false, (17773/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [11, 14, 48, 36, 40, 2, 34], ⟨356, false, (302123/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,1, true⟩, [12, 15, 49, 37, 40, 33, 34], ⟨136, false, (383377/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [13, 16, 50, 38, 40, 26], ⟨568, false, (626251/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,1, true⟩, [32, 47, 49, 6, 31, 29, 23], ⟨17, true, (81051/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [3, 20, 21, 48, 44, 17], ⟨37, false, (30309/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,4, true⟩, [4, 21, 22, 49, 32, 30, 54], ⟨47, false, (31031/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [5, 22, 23, 50, 41, 44, 15], ⟨78, false, (116271/200000)⟩⟩]
def state38 : List Endpoint := [⟨78, false, (116271/200000)⟩, ⟨47, false, (31031/100000)⟩, ⟨37, false, (30309/50000)⟩, ⟨17, true, (81051/250000)⟩, ⟨568, false, (626251/1000000)⟩, ⟨136, false, (383377/1000000)⟩, ⟨356, false, (302123/500000)⟩, ⟨256, false, (17773/50000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [6, 23, 24, 51, 6], ⟨367, false, (396377/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [7, 24, 25, 52, 30, 14], ⟨157, true, (142491/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [46, 0, 51, 52, 58, 16, 10], ⟨67, true, (108439/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [47, 1, 52, 53, 22, 25, 41], ⟨678, true, (77101/250000)⟩⟩, ⟨.polynomial 88, [16, 18, 29], ⟨35, true, (775637/1000000)⟩⟩, ⟨.polynomial 52, [17, 2, 29], ⟨37, true, (103709/200000)⟩⟩, ⟨.polynomial 78, [14, 61, 44], ⟨18, true, (46019/100000)⟩⟩, ⟨.polynomial 79, [4, 62, 3], ⟨78, true, (509843/1000000)⟩⟩]
def state39 : List Endpoint := [⟨78, true, (509843/1000000)⟩, ⟨18, true, (46019/100000)⟩, ⟨37, true, (103709/200000)⟩, ⟨35, true, (775637/1000000)⟩, ⟨678, true, (77101/250000)⟩, ⟨67, true, (108439/1000000)⟩, ⟨157, true, (142491/1000000)⟩, ⟨367, false, (396377/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 79, [8, 5, 63], ⟨678, false, (94979/250000)⟩⟩, ⟨.polynomial 55, [19, 62, 60], ⟨235, true, (476167/1000000)⟩⟩, ⟨.polynomial 104, [4, 65, 52, 7, 10], ⟨36, true, (103999/1000000)⟩⟩, ⟨.polynomial 81, [14, 66, 4, 8, 11], ⟨16, true, (137701/1000000)⟩⟩, ⟨.polynomial 105, [1, 35, 9, 37, 11], ⟨56, true, (173051/1000000)⟩⟩, ⟨.polynomial 92, [0, 39, 68, 38, 17], ⟨36, true, (52849/500000)⟩⟩, ⟨.polynomial 93, [11, 36, 69, 37, 5], ⟨56, true, (1437/8000)⟩⟩, ⟨.polynomial 94, [26, 28, 67, 40, 20], ⟨256, true, (239327/1000000)⟩⟩]
def state40 : List Endpoint := [⟨256, true, (239327/1000000)⟩, ⟨56, true, (1437/8000)⟩, ⟨36, true, (52849/500000)⟩, ⟨56, true, (173051/1000000)⟩, ⟨16, true, (137701/1000000)⟩, ⟨36, true, (103999/1000000)⟩, ⟨235, true, (476167/1000000)⟩, ⟨678, false, (94979/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨256, true, (239327/1000000)⟩, ⟨56, true, (1437/8000)⟩, ⟨36, true, (52849/500000)⟩, ⟨16, true, (137701/1000000)⟩, ⟨235, true, (476167/1000000)⟩, ⟨678, false, (94979/250000)⟩, ⟨78, true, (509843/1000000)⟩, ⟨37, true, (103709/200000)⟩, ⟨35, true, (775637/1000000)⟩, ⟨67, true, (108439/1000000)⟩, ⟨367, false, (396377/1000000)⟩, ⟨47, false, (31031/100000)⟩, ⟨37, false, (30309/50000)⟩, ⟨17, true, (81051/250000)⟩, ⟨356, false, (302123/500000)⟩, ⟨256, false, (17773/50000)⟩, ⟨236, true, (26311/200000)⟩, ⟨156, true, (82039/250000)⟩, ⟨378, true, (50101/500000)⟩, ⟨478, true, (134249/1000000)⟩, ⟨568, true, (106161/200000)⟩, ⟨567, true, (114869/1000000)⟩, ⟨356, true, (52239/100000)⟩, ⟨368, true, (101769/1000000)⟩, ⟨15, true, (306109/1000000)⟩, ⟨167, true, (3659/15625)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨147, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 4, 6, 7, 8, 10, 11, 13, 15, 17, 18, 19, 22, 23, 27, 29, 31, 33, 38, 39, 41, 42, 43, 44, 61, 63, 64, 65, 67, 68, 69, 70, 73, 74] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 106, [16, 20, 0, 23, 14], ⟨268, true, (155873/1000000)⟩⟩, ⟨.polynomial 95, [32, 21, 0, 18, 16], ⟨168, true, (11311/40000)⟩⟩, ⟨.polynomial 107, [9, 23, 11, 32, 12], ⟨57, true, (35143/200000)⟩⟩, ⟨.polynomial 108, [0, 21, 9, 33, 15], ⟨578, true, (21453/200000)⟩⟩, ⟨.polynomial 59, [17, 23, 10, 33, 15], ⟨178, true, (14653/50000)⟩⟩, ⟨.polynomial 109, [14, 1, 11, 26, 10], ⟨57, true, (184769/1000000)⟩⟩, ⟨.polynomial 110, [27, 1, 2, 31, 11], ⟨157, true, (38681/250000)⟩⟩, ⟨.polynomial 96, [30, 2, 25, 5, 12], ⟨138, true, (153083/1000000)⟩⟩]
def state41 : List Endpoint := [⟨138, true, (153083/1000000)⟩, ⟨157, true, (38681/250000)⟩, ⟨57, true, (184769/1000000)⟩, ⟨178, true, (14653/50000)⟩, ⟨578, true, (21453/200000)⟩, ⟨57, true, (35143/200000)⟩, ⟨168, true, (11311/40000)⟩, ⟨268, true, (155873/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 111, [3, 16, 26, 32, 0, 2, 34], ⟨137, true, (326603/1000000)⟩⟩, ⟨.polynomial 83, [3, 42, 5, 44, 15, 13, 35], ⟨237, true, (61593/200000)⟩⟩, ⟨.polynomial 99, [12, 11, 32], ⟨35, true, (807713/1000000)⟩⟩, ⟨.polynomial 99, [38, 13, 12], ⟨356, false, (147793/250000)⟩⟩, ⟨.polynomial 39, [2, 44, 42], ⟨235, true, (98793/200000)⟩⟩, ⟨.polynomial 85, [43, 4, 6], ⟨135, true, (574327/1000000)⟩⟩, ⟨.polynomial 112, [2, 44, 35], ⟨367, false, (383303/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [43, 46, 18, 49, 4, 2, 1], ⟨356, true, (144633/250000)⟩⟩]
def state42 : List Endpoint := [⟨356, true, (144633/250000)⟩, ⟨367, false, (383303/1000000)⟩, ⟨135, true, (574327/1000000)⟩, ⟨235, true, (98793/200000)⟩, ⟨356, false, (147793/250000)⟩, ⟨35, true, (807713/1000000)⟩, ⟨237, true, (61593/200000)⟩, ⟨137, true, (326603/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨356, true, (144633/250000)⟩, ⟨367, false, (383303/1000000)⟩, ⟨157, true, (38681/250000)⟩, ⟨57, true, (184769/1000000)⟩, ⟨56, true, (1437/8000)⟩, ⟨36, true, (52849/500000)⟩, ⟨16, true, (137701/1000000)⟩, ⟨67, true, (108439/1000000)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 9, 10, 17, 18, 19, 25, 43, 44, 47, 48, 50] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [9, 10, 6, 12, 3, 11, 2], ⟨567, true, (7871/62500)⟩⟩]
def state43 : List Endpoint := [⟨567, true, (7871/62500)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def zeroSources : List Endpoint := [⟨35, false, (220/251)⟩, ⟨356, true, (144633/250000)⟩, ⟨56, true, (1437/8000)⟩, ⟨36, true, (52849/500000)⟩, ⟨67, true, (108439/1000000)⟩, ⟨367, false, (383303/1000000)⟩, ⟨567, true, (7871/62500)⟩]
def zeroTest : BaryTest := ⟨(0,3,5),6,6,7,false⟩
theorem zeroChecked : zeroTest.upperAt facts (scalarBox zeroSources) = some (-295080334033/110000000000000) := by decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hEHQ hACP hAPR hBHP hCFQ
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
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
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
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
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
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hzero : ∀ e ∈ zeroSources, e.Holds (areaVars W) := by
    simp only [zeroSources,List.forall_mem_cons]
    exact ⟨hstate43 (⟨35, false, (220/251)⟩) (by decide +kernel), hstate43 (⟨356, true, (144633/250000)⟩) (by decide +kernel), hstate43 (⟨56, true, (1437/8000)⟩) (by decide +kernel), hstate43 (⟨36, true, (52849/500000)⟩) (by decide +kernel), hstate43 (⟨67, true, (108439/1000000)⟩) (by decide +kernel), hstate43 (⟨367, false, (383303/1000000)⟩) (by decide +kernel), hstate43 (⟨567, true, (7871/62500)⟩) (by decide +kernel), List.forall_mem_nil _⟩
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hzero) zeroChecked
  norm_num [zeroTest,BaryTest.target,sgArea,Bracket.eval,sarea_self₁₃] at hh

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmpmpp
