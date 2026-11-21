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

/-! The scalar contradiction of the AB/EF route rppmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rppmpm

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

def facts : List SFact := [Bracket.fact (0,8,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (6,5,8) false, Bracket.fact (6,5,3) false, Bracket.fact (6,5,2) false, Bracket.fact (6,8,1) true, Bracket.fact (7,2,8) true, Bracket.fact (4,6,1) false, Bracket.fact (7,2,1) false, Bracket.fact (7,2,5) false, Bracket.fact (7,0,3) true, Bracket.fact (2,6,8) false, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) true, Bracket.fact (3,5,7) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) true :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (6,5,2) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (2,6,8) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨2, .hull 6, .central true, .hull 3, false, true⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 5, .central false, .hull 2, false, false⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨7, .hull 4, .central false, .hull 2, false, true⟩, ⟨1, .central false, .hull 4, .hull 6, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,2) false) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,5,8) false) :: (Bracket.fact (6,5,3) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨2, .central false, .hull 3, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .hull 4, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨1, .central false, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht8 (by rfl)
  let tb19 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,8) false) :: tb16
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (0,4,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb21 := (Bracket.fact (0,4,6) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (0,8,7) true) := by
    apply Bracket.fact_intro (0,8,7) true
    exact p.entry_cap_outside (k := 0) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb22 := (Bracket.fact (0,8,7) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,2,1) 6
def clause : Clause := [[(1,[12]), (-1,[26]), (-1,[126]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,6⟩
def clause : Clause := [[(-1,[24, 126]), (1,[12, 246]), (-1,[26, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,5,1,7⟩
def clause : Clause := [[(1,[25, 127]), (-1,[12, 257]), (-1,[27, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,1,6⟩
def clause : Clause := [[(-1,[234, 126]), (1,[123, 246]), (-1,[236, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 8 3 5 1 7
def clause : Clause := [[(-1,[135, 78]), (-1,[157, 38]), (1,[137, 58]), (-1,[357, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 2 1 0 3 4 6
def clause : Clause := [[(-1,[34, 126]), (1,[346, 12]), (-1,[46, 123]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 1 0 3 4 8
def clause : Clause := [[(1,[34, 128]), (-1,[348, 12]), (-1,[48, 123]), (-1,[38, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(-1,[46, 128]), (1,[468, 12]), (-1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 1 0 6 7 8
def clause : Clause := [[(-1,[67, 128]), (1,[678, 12]), (-1,[78, 126]), (-1,[68, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(-1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 5 0 2 1 6
def clause : Clause := [[(1,[12, 356]), (-1,[126, 35]), (-1,[16, 235]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 5 0 2 1 7
def clause : Clause := [[(-1,[12, 357]), (1,[127, 35]), (-1,[17, 235]), (-1,[27, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (1,[17, 345]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(-1,[146, 357]), (1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 7 0 2 1 6
def clause : Clause := [[(1,[12, 367]), (-1,[126, 37]), (-1,[16, 237]), (-1,[26, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.supportPent (1,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def terms : SignedPoly := [(1,[(0,5,1)]),(-1,[(0,2,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := earSupportTerms (1,5,4,6,0) false (1399489/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨0,2,4,1,6⟩
def clause : Clause := [[(1,[24, 16]), (-1,[12, 46]), (-1,[26, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨3,0,5,1,7⟩
def clause : Clause := [[(1,[35, 137]), (-1,[13, 357]), (-1,[37, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (1,[136, 24]), (-1,[126, 34]), (-1,[236, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 0 4 2 1 6 8
def clause : Clause := [[(-1,[126, 48]), (1,[168, 24]), (-1,[268, 14]), (-1,[128, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 2 6 0 3 4 1
def clause : Clause := [[(-1,[34, 126]), (-1,[134, 26]), (-1,[14, 236]), (1,[13, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (-1,[357, 14]), (1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [[(1,[12]), (-1,[16]), (-1,[26]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.quad (0,8,4,5) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.quad (3,8,4,5) [7] true
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 2 6 0 3 1 7
def clause : Clause := [[(1,[13, 267]), (-1,[137, 26]), (-1,[17, 236]), (-1,[37, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,2,4,1)
def clause : Clause := [[(-1,[24]), (-1,[14]), (1,[12]), (1,[124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [[(-1,[26]), (-1,[67]), (1,[27]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (4,5,6,8)
def clause : Clause := [[(-1,[456]), (-1,[468]), (1,[458]), (1,[568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,4,5,8)
def clause : Clause := [[(-1,[45]), (1,[58]), (-1,[48]), (1,[458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,2,1,7)
def clause : Clause := [[(1,[12]), (-1,[17]), (-1,[27]), (1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def rel : Relation := Relation.supportPent (0,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C26.terms (by simpa [C26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.1) (by decide +kernel),
    signed_clause hs C27.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C27.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C28.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C28.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 1 5 4 6 0 false (351/1000) (66/125) (38/125) (1399489/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (1,5,4) false (351/1000) (31/251) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (1,5,4) false (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 1 5 4 true
              [(1,[3, 4]), (-1,[4, 5]), (-1,[]), (1,[5])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,4,6) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,6,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,6,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (0,8,4,5) [6, 7] true (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,5) [7] true (by decide +kernel),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    signed_clause hs C63.terms (by
      have h := p.upper_area.2
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    support_pent_clause p.domain hs (0,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [16, 59, 50], ⟨246, false, (63/125)⟩⟩, ⟨.polynomial 1, [15, 60, 34], ⟨16, false, (247407/1000000)⟩⟩, ⟨.polynomial 2, [64, 35, 61, 38, 16], ⟨246, true, (75469/500000)⟩⟩, ⟨.polynomial 3, [63, 37, 61, 38, 18], ⟨127, true, (8699/62500)⟩⟩, ⟨.polynomial 4, [45, 37, 43, 40, 3], ⟨123, true, (3819/40000)⟩⟩, ⟨.polynomial 5, [60, 22, 50, 34, 6], ⟨15, true, (11851/125000)⟩⟩, ⟨.polynomial 6, [35, 48, 24, 58, 34, 52, 12], ⟨137, true, (21821/125000)⟩⟩, ⟨.polynomial 7, [58, 41, 30, 68, 56, 42, 11], ⟨17, true, (27267/250000)⟩⟩]
def state0 : List Endpoint := [⟨17, true, (27267/250000)⟩, ⟨137, true, (21821/125000)⟩, ⟨15, true, (11851/125000)⟩, ⟨123, true, (3819/40000)⟩, ⟨127, true, (8699/62500)⟩, ⟨246, true, (75469/500000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨246, false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [65, 41, 58, 3, 62, 44, 22], ⟨346, true, (6857/40000)⟩⟩, ⟨.polynomial 9, [39, 69, 57, 4, 61, 45, 22], ⟨128, true, (109677/1000000)⟩⟩, ⟨.polynomial 10, [60, 0, 53, 46, 58, 43, 24], ⟨468, true, (174473/1000000)⟩⟩, ⟨.polynomial 11, [55, 1, 53, 44, 54, 7, 25], ⟨678, true, (28317/250000)⟩⟩, ⟨.polynomial 12, [68, 45, 41, 71, 6, 51, 23], ⟨256, true, (13297/100000)⟩⟩, ⟨.polynomial 13, [46, 69, 60, 53, 72, 42, 27], ⟨356, true, (101049/500000)⟩⟩, ⟨.polynomial 14, [74, 42, 6, 54, 72, 43, 26], ⟨127, true, (176273/1000000)⟩⟩, ⟨.polynomial 15, [66, 43, 38, 71, 64, 44, 18], ⟨17, true, (18223/100000)⟩⟩]
def state1 : List Endpoint := [⟨17, true, (18223/100000)⟩, ⟨127, true, (176273/1000000)⟩, ⟨356, true, (101049/500000)⟩, ⟨256, true, (13297/100000)⟩, ⟨678, true, (28317/250000)⟩, ⟨468, true, (174473/1000000)⟩, ⟨128, true, (109677/1000000)⟩, ⟨346, true, (6857/40000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [40, 44, 37, 45, 39, 2, 19], ⟨167, true, (146309/1000000)⟩⟩, ⟨.polynomial 17, [50, 70, 64, 55, 76, 10, 31], ⟨367, true, (58641/500000)⟩⟩, ⟨.polynomial 18, [77, 68, 15], ⟨24, true, (168469/500000)⟩⟩, ⟨.polynomial 19, [73, 69, 10], ⟨34, true, (14297/40000)⟩⟩, ⟨.polynomial 20, [74, 64, 2], ⟨37, true, (151641/500000)⟩⟩, ⟨.polynomial 21, [70, 5, 44], ⟨14, true, (36823/100000)⟩⟩, ⟨.polynomial 22, [72, 65, 11], ⟨48, true, (360473/1000000)⟩⟩, ⟨.polynomial 23, [67, 66, 11], ⟨78, true, (74817/250000)⟩⟩]
def state2 : List Endpoint := [⟨78, true, (74817/250000)⟩, ⟨48, true, (360473/1000000)⟩, ⟨14, true, (36823/100000)⟩, ⟨37, true, (151641/500000)⟩, ⟨34, true, (14297/40000)⟩, ⟨24, true, (168469/500000)⟩, ⟨367, true, (58641/500000)⟩, ⟨167, true, (146309/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [47, 45, 7], ⟨146, true, (332309/1000000)⟩⟩, ⟨.polynomial 25, [71, 39], ⟨128, true, (80399/500000)⟩⟩, ⟨.polynomial 26, [86], ⟨15, true, (279/1000)⟩⟩, ⟨.polynomial 27, [], ⟨458, false, (249/1000)⟩⟩, ⟨.polynomial 28, [], ⟨19, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [43, 62, 76, 88, 10, 65], ⟨246, true, (163371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [44, 63, 77, 89, 10, 71, 61], ⟨346, true, (44171/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [45, 64, 78, 90, 87, 71, 60], ⟨356, true, (23523/100000)⟩⟩]
def state3 : List Endpoint := [⟨356, true, (23523/100000)⟩, ⟨346, true, (44171/200000)⟩, ⟨246, true, (163371/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨128, true, (80399/500000)⟩, ⟨146, true, (332309/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [46, 65, 79, 91, 11, 70, 25], ⟨367, true, (19453/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 1,8, true⟩, [47, 66, 80, 92, 79, 7], ⟨168, true, (94371/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [47, 3, 84, 88, 7, 63, 60], ⟨156, true, (197763/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [43, 58, 19, 84, 15, 66], ⟨347, true, (96563/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,5, true⟩, [43, 25, 79, 86, 45, 8], ⟨456, false, (550313/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [44, 26, 80, 87, 45, 37], ⟨146, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [43, 4, 81, 85, 101, 33, 75], ⟨236, true, (18661/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [42, 64, 67, 3, 94, 17, 12], ⟨17, true, (293417/1000000)⟩⟩]
def state4 : List Endpoint := [⟨17, true, (293417/1000000)⟩, ⟨236, true, (18661/200000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨456, false, (550313/1000000)⟩, ⟨347, true, (96563/1000000)⟩, ⟨156, true, (197763/1000000)⟩, ⟨168, true, (94371/1000000)⟩, ⟨367, true, (19453/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨17, true, (293417/1000000)⟩, ⟨236, true, (18661/200000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨456, false, (550313/1000000)⟩, ⟨347, true, (96563/1000000)⟩, ⟨156, true, (197763/1000000)⟩, ⟨367, true, (19453/125000)⟩, ⟨356, true, (23523/100000)⟩, ⟨346, true, (44171/200000)⟩, ⟨246, true, (163371/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨128, true, (80399/500000)⟩, ⟨146, true, (332309/1000000)⟩, ⟨78, true, (74817/250000)⟩, ⟨48, true, (360473/1000000)⟩, ⟨127, true, (176273/1000000)⟩, ⟨256, true, (13297/100000)⟩, ⟨123, true, (3819/40000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨246, false, (63/125)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 25, 27, 35, 38, 39, 42, 43, 45, 46, 47, 48, 50, 51, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 80, 81, 83, 84, 85, 89, 90, 92, 94, 95, 96, 99, 100, 103] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [23, 40, 43, 4, 1, 9, 18], ⟨267, true, (1391/12500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [24, 41, 44, 5, 43, 15, 6], ⟨167, true, (74621/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [4, 0, 39, 41, 55, 21, 3], ⟨237, true, (93391/1000000)⟩⟩, ⟨.polynomial 29, [15, 23], ⟨156, true, (229677/1000000)⟩⟩, ⟨.polynomial 30, [67, 59, 3], ⟨27, true, (929/3125)⟩⟩, ⟨.polynomial 31, [65, 63, 13], ⟨34, true, (81371/200000)⟩⟩, ⟨.polynomial 32, [66, 61, 12], ⟨37, true, (42703/125000)⟩⟩, ⟨.polynomial 33, [64, 7, 46], ⟨14, true, (479417/1000000)⟩⟩]
def state5 : List Endpoint := [⟨14, true, (479417/1000000)⟩, ⟨37, true, (42703/125000)⟩, ⟨34, true, (81371/200000)⟩, ⟨27, true, (929/3125)⟩, ⟨156, true, (229677/1000000)⟩, ⟨237, true, (93391/1000000)⟩, ⟨167, true, (74621/500000)⟩, ⟨267, true, (1391/12500)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 34, [47, 45, 6], ⟨146, true, (167621/500000)⟩⟩, ⟨.polynomial 35, [73, 67, 72, 1, 41], ⟨16, true, (102221/1000000)⟩⟩, ⟨.polynomial 4, [63, 58, 11, 60, 31], ⟨123, true, (23933/250000)⟩⟩, ⟨.polynomial 36, [72, 54, 4, 55, 41], ⟨137, true, (7801/40000)⟩⟩, ⟨.polynomial 37, [6, 51, 69, 58, 39], ⟨347, true, (25667/250000)⟩⟩, ⟨.polynomial 38, [2, 71, 61, 7, 14, 5, 45], ⟨136, true, (16571/125000)⟩⟩, ⟨.polynomial 39, [62, 30, 61, 6, 27, 72, 46], ⟨168, true, (1079/8000)⟩⟩, ⟨.polynomial 10, [73, 28, 69, 65, 31, 63, 46], ⟨468, true, (8117/40000)⟩⟩]
def state6 : List Endpoint := [⟨468, true, (8117/40000)⟩, ⟨168, true, (1079/8000)⟩, ⟨136, true, (16571/125000)⟩, ⟨347, true, (25667/250000)⟩, ⟨137, true, (7801/40000)⟩, ⟨123, true, (23933/250000)⟩, ⟨16, true, (102221/1000000)⟩, ⟨146, true, (167621/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 11, [71, 29, 31, 64, 70, 33, 47], ⟨678, true, (27309/200000)⟩⟩, ⟨.polynomial 40, [11, 65, 63, 80, 9, 18, 46], ⟨246, true, (11557/62500)⟩⟩, ⟨.polynomial 12, [80, 66, 62, 81, 30, 19, 47], ⟨256, true, (159053/1000000)⟩⟩, ⟨.polynomial 14, [83, 62, 19, 71, 14, 63, 49], ⟨127, true, (40937/200000)⟩⟩, ⟨.polynomial 16, [11, 63, 57, 64, 59, 27, 43], ⟨167, true, (643/4000)⟩⟩, ⟨.polynomial 41, [83, 60, 64, 13, 14, 62, 43], ⟨57, true, (72019/500000)⟩⟩, ⟨.polynomial 18, [85, 80, 4], ⟨24, true, (11591/31250)⟩⟩, ⟨.polynomial 42, [86, 13, 71], ⟨12, true, (288221/1000000)⟩⟩]
def state7 : List Endpoint := [⟨12, true, (288221/1000000)⟩, ⟨24, true, (11591/31250)⟩, ⟨57, true, (72019/500000)⟩, ⟨167, true, (643/4000)⟩, ⟨127, true, (40937/200000)⟩, ⟨256, true, (159053/1000000)⟩, ⟨246, true, (11557/62500)⟩, ⟨678, true, (27309/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 43, [84, 14, 10], ⟨13, true, (327789/1000000)⟩⟩, ⟨.polynomial 44, [82, 3, 65], ⟨45, true, (165019/500000)⟩⟩, ⟨.polynomial 22, [84, 80, 10], ⟨48, true, (15557/40000)⟩⟩, ⟨.polynomial 45, [17, 81, 12], ⟨18, true, (20631/62500)⟩⟩, ⟨.polynomial 23, [83, 82, 11], ⟨78, true, (64509/200000)⟩⟩, ⟨.polynomial 24, [68, 66, 8], ⟨146, true, (1387/4000)⟩⟩, ⟨.polynomial 46, [41], ⟨58, true, (99/200)⟩⟩, ⟨.polynomial 47, [42], ⟨358, true, (1/5)⟩⟩]
def state8 : List Endpoint := [⟨358, true, (1/5)⟩, ⟨58, true, (99/200)⟩, ⟨146, true, (1387/4000)⟩, ⟨78, true, (64509/200000)⟩, ⟨18, true, (20631/62500)⟩, ⟨48, true, (15557/40000)⟩, ⟨45, true, (165019/500000)⟩, ⟨13, true, (327789/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 25, [4, 63], ⟨128, true, (95123/500000)⟩⟩, ⟨.polynomial 26, [9], ⟨15, true, (288221/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [66, 16, 92, 97, 10, 26], ⟨16, true, (12933/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [66, 83, 0, 98, 29, 88, 81], ⟨346, true, (115731/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [67, 84, 1, 99, 29, 33, 24], ⟨367, true, (33693/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [68, 85, 2, 100, 15, 86, 71], ⟨567, true, (103951/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [64, 22, 92, 96, 12, 7], ⟨56, true, (50949/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [63, 24, 93, 4, 104, 28, 90], ⟨236, true, (93337/1000000)⟩⟩]
def state9 : List Endpoint := [⟨236, true, (93337/1000000)⟩, ⟨56, true, (50949/500000)⟩, ⟨567, true, (103951/1000000)⟩, ⟨367, true, (33693/200000)⟩, ⟨346, true, (115731/500000)⟩, ⟨16, true, (12933/125000)⟩, ⟨15, true, (288221/1000000)⟩, ⟨128, true, (95123/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨236, true, (93337/1000000)⟩, ⟨56, true, (50949/500000)⟩, ⟨567, true, (103951/1000000)⟩, ⟨367, true, (33693/200000)⟩, ⟨346, true, (115731/500000)⟩, ⟨16, true, (12933/125000)⟩, ⟨15, true, (288221/1000000)⟩, ⟨128, true, (95123/500000)⟩, ⟨358, true, (1/5)⟩, ⟨58, true, (99/200)⟩, ⟨146, true, (1387/4000)⟩, ⟨78, true, (64509/200000)⟩, ⟨48, true, (15557/40000)⟩, ⟨13, true, (327789/1000000)⟩, ⟨24, true, (11591/31250)⟩, ⟨127, true, (40937/200000)⟩, ⟨256, true, (159053/1000000)⟩, ⟨246, true, (11557/62500)⟩, ⟨136, true, (16571/125000)⟩, ⟨347, true, (25667/250000)⟩, ⟨123, true, (23933/250000)⟩, ⟨14, true, (479417/1000000)⟩, ⟨156, true, (229677/1000000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨456, false, (550313/1000000)⟩, ⟨356, true, (23523/100000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 20, 21, 22, 26, 27, 29, 32, 36, 42, 43, 47, 50, 51, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 103, 105] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [30, 47, 49, 19, 13, 21, 6], ⟨17, true, (162753/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [31, 48, 50, 20, 1, 18, 17], ⟨267, true, (23971/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [32, 49, 51, 21, 20, 12, 24], ⟨167, true, (11531/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [26, 0, 47, 49, 61, 23, 3], ⟨237, true, (11679/125000)⟩⟩, ⟨.polynomial 29, [10, 32], ⟨156, true, (59317/250000)⟩⟩, ⟨.polynomial 1, [71, 10, 59], ⟨12, true, (36183/125000)⟩⟩, ⟨.polynomial 30, [72, 66, 4], ⟨27, true, (61171/200000)⟩⟩, ⟨.polynomial 31, [72, 70, 11], ⟨34, true, (208731/500000)⟩⟩]
def state10 : List Endpoint := [⟨34, true, (208731/500000)⟩, ⟨27, true, (61171/200000)⟩, ⟨12, true, (36183/125000)⟩, ⟨156, true, (59317/250000)⟩, ⟨237, true, (11679/125000)⟩, ⟨167, true, (11531/62500)⟩, ⟨267, true, (23971/200000)⟩, ⟨17, true, (162753/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 48, [73, 9, 33], ⟨35, true, (26883/62500)⟩⟩, ⟨.polynomial 49, [74, 14, 27], ⟨13, true, (41129/125000)⟩⟩, ⟨.polynomial 32, [75, 70, 13], ⟨37, true, (70893/200000)⟩⟩, ⟨.polynomial 33, [73, 10, 57], ⟨14, true, (255753/500000)⟩⟩, ⟨.polynomial 50, [59, 56, 14], ⟨456, true, (289951/1000000)⟩⟩, ⟨.polynomial 34, [59, 57, 10], ⟨146, true, (5789/15625)⟩⟩, ⟨.polynomial 35, [8, 77, 80, 2, 53], ⟨16, true, (26989/250000)⟩⟩, ⟨.polynomial 51, [82, 71, 9, 73, 54], ⟨123, true, (48109/500000)⟩⟩]
def state11 : List Endpoint := [⟨123, true, (48109/500000)⟩, ⟨16, true, (26989/250000)⟩, ⟨146, true, (5789/15625)⟩, ⟨456, true, (289951/1000000)⟩, ⟨14, true, (255753/500000)⟩, ⟨37, true, (70893/200000)⟩, ⟨13, true, (41129/125000)⟩, ⟨35, true, (26883/62500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 52, [83, 24, 7, 73, 51], ⟨235, true, (101813/1000000)⟩⟩, ⟨.polynomial 36, [7, 66, 6, 67, 54], ⟨137, true, (206551/1000000)⟩⟩, ⟨.polynomial 37, [10, 64, 80, 70, 52], ⟨347, true, (51989/500000)⟩⟩, ⟨.polynomial 38, [3, 82, 73, 11, 19, 7, 58], ⟨136, true, (138427/1000000)⟩⟩, ⟨.polynomial 39, [74, 32, 73, 8, 27, 83, 59], ⟨168, true, (36751/250000)⟩⟩, ⟨.polynomial 10, [84, 28, 80, 77, 33, 75, 59], ⟨468, true, (215349/1000000)⟩⟩, ⟨.polynomial 11, [82, 29, 33, 76, 81, 37, 60], ⟨678, true, (30791/200000)⟩⟩, ⟨.polynomial 40, [15, 77, 75, 89, 11, 23, 59], ⟨246, true, (23871/125000)⟩⟩]
def state12 : List Endpoint := [⟨246, true, (23871/125000)⟩, ⟨678, true, (30791/200000)⟩, ⟨468, true, (215349/1000000)⟩, ⟨168, true, (36751/250000)⟩, ⟨136, true, (138427/1000000)⟩, ⟨347, true, (51989/500000)⟩, ⟨137, true, (206551/1000000)⟩, ⟨235, true, (101813/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 53, [6, 90, 23, 24, 13, 78, 60], ⟨267, true, (125087/1000000)⟩⟩, ⟨.polynomial 14, [19, 74, 24, 8, 18, 75, 62], ⟨127, true, (1733/8000)⟩⟩, ⟨.polynomial 41, [17, 72, 75, 14, 15, 74, 55], ⟨57, true, (74929/500000)⟩⟩, ⟨.polynomial 54, [41, 65, 15], ⟨124, true, (449011/1000000)⟩⟩, ⟨.polynomial 18, [94, 91, 4], ⟨24, true, (47121/125000)⟩⟩, ⟨.polynomial 42, [95, 14, 83], ⟨12, true, (73489/250000)⟩⟩, ⟨.polynomial 55, [96, 90, 5], ⟨27, true, (311087/1000000)⟩⟩, ⟨.polynomial 43, [96, 16, 11], ⟨13, true, (339383/1000000)⟩⟩]
def state13 : List Endpoint := [⟨13, true, (339383/1000000)⟩, ⟨27, true, (311087/1000000)⟩, ⟨12, true, (73489/250000)⟩, ⟨24, true, (47121/125000)⟩, ⟨124, true, (449011/1000000)⟩, ⟨57, true, (74929/500000)⟩, ⟨127, true, (1733/8000)⟩, ⟨267, true, (125087/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 44, [94, 5, 79], ⟨45, true, (167929/500000)⟩⟩, ⟨.polynomial 22, [96, 92, 11], ⟨48, true, (401349/1000000)⟩⟩, ⟨.polynomial 45, [19, 93, 13], ⟨18, true, (8699/25000)⟩⟩, ⟨.polynomial 23, [95, 94, 12], ⟨78, true, (67991/200000)⟩⟩, ⟨.polynomial 56, [23, 63, 14], ⟨568, true, (2563/10000)⟩⟩, ⟨.polynomial 57, [3, 76], ⟨248, true, (32661/250000)⟩⟩, ⟨.polynomial 25, [3, 76], ⟨128, true, (100271/500000)⟩⟩, ⟨.polynomial 26, [9], ⟨15, true, (73489/250000)⟩⟩]
def state14 : List Endpoint := [⟨15, true, (73489/250000)⟩, ⟨128, true, (100271/500000)⟩, ⟨248, true, (32661/250000)⟩, ⟨568, true, (2563/10000)⟩, ⟨78, true, (67991/200000)⟩, ⟨18, true, (8699/25000)⟩, ⟨48, true, (401349/1000000)⟩, ⟨45, true, (167929/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨15, true, (73489/250000)⟩, ⟨128, true, (100271/500000)⟩, ⟨248, true, (32661/250000)⟩, ⟨568, true, (2563/10000)⟩, ⟨78, true, (67991/200000)⟩, ⟨48, true, (401349/1000000)⟩, ⟨45, true, (167929/500000)⟩, ⟨13, true, (339383/1000000)⟩, ⟨27, true, (311087/1000000)⟩, ⟨12, true, (73489/250000)⟩, ⟨24, true, (47121/125000)⟩, ⟨124, true, (449011/1000000)⟩, ⟨57, true, (74929/500000)⟩, ⟨127, true, (1733/8000)⟩, ⟨246, true, (23871/125000)⟩, ⟨468, true, (215349/1000000)⟩, ⟨168, true, (36751/250000)⟩, ⟨136, true, (138427/1000000)⟩, ⟨347, true, (51989/500000)⟩, ⟨137, true, (206551/1000000)⟩, ⟨235, true, (101813/1000000)⟩, ⟨146, true, (5789/15625)⟩, ⟨14, true, (255753/500000)⟩, ⟨37, true, (70893/200000)⟩, ⟨35, true, (26883/62500)⟩, ⟨34, true, (208731/500000)⟩, ⟨156, true, (59317/250000)⟩, ⟨237, true, (11679/125000)⟩, ⟨358, true, (1/5)⟩, ⟨58, true, (99/200)⟩, ⟨146, false, (659989/1000000)⟩, ⟨456, false, (550313/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 26, 28, 29, 31, 32, 35, 36, 48, 49, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [45, 14, 68, 71, 9, 22], ⟨16, true, (54281/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [45, 61, 0, 72, 26, 64, 59], ⟨346, true, (116869/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [46, 62, 1, 73, 26, 22, 58], ⟨356, true, (120743/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [47, 63, 2, 74, 26, 30, 22], ⟨367, true, (173717/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [48, 64, 3, 75, 16, 65, 51], ⟨567, true, (263/2500)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [44, 20, 69, 73, 11, 34], ⟨56, true, (102617/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [45, 21, 70, 74, 51, 8], ⟨246, false, (7866/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [45, 10, 71, 1, 79, 27, 69], ⟨236, true, (18787/200000)⟩⟩]
def state15 : List Endpoint := [⟨236, true, (18787/200000)⟩, ⟨246, false, (7866/15625)⟩, ⟨56, true, (102617/1000000)⟩, ⟨567, true, (263/2500)⟩, ⟨367, true, (173717/1000000)⟩, ⟨356, true, (120743/500000)⟩, ⟨346, true, (116869/500000)⟩, ⟨16, true, (54281/500000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [44, 61, 63, 26, 15, 30, 8], ⟨17, true, (168223/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [45, 62, 64, 27, 26, 30, 35], ⟨167, true, (193779/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [41, 5, 60, 63, 73, 30, 2], ⟨237, true, (94647/1000000)⟩⟩, ⟨.polynomial 29, [11, 45], ⟨156, true, (241989/1000000)⟩⟩, ⟨.polynomial 1, [83, 11, 72], ⟨12, true, (147281/500000)⟩⟩, ⟨.polynomial 31, [83, 81, 11], ⟨34, true, (209869/500000)⟩⟩, ⟨.polynomial 48, [84, 8, 11], ⟨35, true, (437103/1000000)⟩⟩, ⟨.polynomial 32, [85, 80, 11], ⟨37, true, (359717/1000000)⟩⟩]
def state16 : List Endpoint := [⟨37, true, (359717/1000000)⟩, ⟨35, true, (437103/1000000)⟩, ⟨34, true, (209869/500000)⟩, ⟨12, true, (147281/500000)⟩, ⟨156, true, (241989/1000000)⟩, ⟨237, true, (94647/1000000)⟩, ⟨167, true, (193779/1000000)⟩, ⟨17, true, (168223/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 33, [83, 7, 68], ⟨14, true, (261223/500000)⟩⟩, ⟨.polynomial 58, [16, 81, 33], ⟨18, true, (174283/500000)⟩⟩, ⟨.polynomial 50, [71, 68, 13], ⟨456, true, (182/625)⟩⟩, ⟨.polynomial 34, [71, 69, 9], ⟨146, true, (379779/1000000)⟩⟩, ⟨.polynomial 35, [7, 88, 91, 3, 65], ⟨16, true, (55059/500000)⟩⟩, ⟨.polynomial 4, [84, 81, 13, 32, 14], ⟨123, true, (50481/500000)⟩⟩, ⟨.polynomial 52, [94, 50, 7, 84, 63], ⟨235, true, (5147/50000)⟩⟩, ⟨.polynomial 37, [9, 75, 90, 81, 63], ⟨347, true, (104259/1000000)⟩⟩]
def state17 : List Endpoint := [⟨347, true, (104259/1000000)⟩, ⟨235, true, (5147/50000)⟩, ⟨123, true, (50481/500000)⟩, ⟨16, true, (55059/500000)⟩, ⟨146, true, (379779/1000000)⟩, ⟨456, true, (182/625)⟩, ⟨18, true, (174283/500000)⟩, ⟨14, true, (261223/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 38, [2, 92, 84, 10, 16, 7, 69], ⟨136, true, (28261/200000)⟩⟩, ⟨.polynomial 39, [85, 30, 84, 8, 26, 93, 70], ⟨168, true, (151541/1000000)⟩⟩, ⟨.polynomial 6, [82, 30, 73, 95, 81, 8, 64], ⟨137, true, (105733/500000)⟩⟩, ⟨.polynomial 10, [95, 28, 91, 38, 32, 87, 71], ⟨468, true, (225501/1000000)⟩⟩, ⟨.polynomial 11, [93, 29, 32, 88, 92, 41, 72], ⟨678, true, (81231/500000)⟩⟩, ⟨.polynomial 40, [15, 89, 87, 100, 12, 21, 71], ⟨246, true, (193309/1000000)⟩⟩, ⟨.polynomial 53, [3, 101, 21, 22, 14, 90, 72], ⟨267, true, (128371/1000000)⟩⟩, ⟨.polynomial 14, [18, 86, 22, 8, 39, 87, 74], ⟨127, true, (221403/1000000)⟩⟩]
def state18 : List Endpoint := [⟨127, true, (221403/1000000)⟩, ⟨267, true, (128371/1000000)⟩, ⟨246, true, (193309/1000000)⟩, ⟨678, true, (81231/500000)⟩, ⟨468, true, (225501/1000000)⟩, ⟨137, true, (105733/500000)⟩, ⟨168, true, (151541/1000000)⟩, ⟨136, true, (28261/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨127, true, (221403/1000000)⟩, ⟨267, true, (128371/1000000)⟩, ⟨246, true, (193309/1000000)⟩, ⟨678, true, (81231/500000)⟩, ⟨468, true, (225501/1000000)⟩, ⟨137, true, (105733/500000)⟩, ⟨168, true, (151541/1000000)⟩, ⟨136, true, (28261/200000)⟩, ⟨347, true, (104259/1000000)⟩, ⟨235, true, (5147/50000)⟩, ⟨16, true, (55059/500000)⟩, ⟨146, true, (379779/1000000)⟩, ⟨456, true, (182/625)⟩, ⟨14, true, (261223/500000)⟩, ⟨37, true, (359717/1000000)⟩, ⟨35, true, (437103/1000000)⟩, ⟨34, true, (209869/500000)⟩, ⟨156, true, (241989/1000000)⟩, ⟨237, true, (94647/1000000)⟩, ⟨24, true, (47121/125000)⟩, ⟨358, true, (1/5)⟩, ⟨58, true, (99/200)⟩, ⟨146, false, (659989/1000000)⟩, ⟨456, false, (550313/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 20, 21, 42, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 41, [15, 44, 47, 13, 14, 46, 27], ⟨57, true, (152499/1000000)⟩⟩, ⟨.polynomial 54, [20, 37, 14], ⟨124, true, (466007/1000000)⟩⟩, ⟨.polynomial 18, [65, 62, 4], ⟨24, true, (379309/1000000)⟩⟩, ⟨.polynomial 42, [66, 13, 55], ⟨12, true, (148059/500000)⟩⟩, ⟨.polynomial 55, [67, 61, 5], ⟨27, true, (314371/1000000)⟩⟩, ⟨.polynomial 43, [67, 15, 12], ⟨13, true, (344423/1000000)⟩⟩, ⟨.polynomial 44, [65, 5, 51], ⟨45, true, (338499/1000000)⟩⟩, ⟨.polynomial 22, [67, 63, 11], ⟨48, true, (411501/1000000)⟩⟩]
def state19 : List Endpoint := [⟨48, true, (411501/1000000)⟩, ⟨45, true, (338499/1000000)⟩, ⟨13, true, (344423/1000000)⟩, ⟨27, true, (314371/1000000)⟩, ⟨12, true, (148059/500000)⟩, ⟨24, true, (379309/1000000)⟩, ⟨124, true, (466007/1000000)⟩, ⟨57, true, (152499/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 45, [18, 64, 14], ⟨18, true, (354659/1000000)⟩⟩, ⟨.polynomial 23, [66, 65, 12], ⟨78, true, (174231/500000)⟩⟩, ⟨.polynomial 56, [22, 35, 14], ⟨568, true, (267701/1000000)⟩⟩, ⟨.polynomial 57, [3, 48], ⟨248, true, (133949/1000000)⟩⟩, ⟨.polynomial 25, [3, 48], ⟨128, true, (204403/1000000)⟩⟩, ⟨.polynomial 26, [9], ⟨15, true, (148059/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [51, 16, 74, 77, 10, 27], ⟨16, true, (13791/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [51, 67, 0, 78, 31, 70, 65], ⟨346, true, (117113/500000)⟩⟩]
def state20 : List Endpoint := [⟨346, true, (117113/500000)⟩, ⟨16, true, (13791/125000)⟩, ⟨15, true, (148059/500000)⟩, ⟨128, true, (204403/1000000)⟩, ⟨248, true, (133949/1000000)⟩, ⟨568, true, (267701/1000000)⟩, ⟨78, true, (174231/500000)⟩, ⟨18, true, (354659/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [52, 68, 1, 79, 31, 25, 64], ⟨356, true, (243627/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [53, 69, 2, 80, 31, 35, 22], ⟨367, true, (11037/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [54, 70, 3, 81, 17, 71, 57], ⟨567, true, (105767/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [50, 23, 75, 79, 12, 40], ⟨56, true, (102943/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [51, 24, 76, 80, 57, 8], ⟨246, false, (62877/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [51, 10, 77, 1, 85, 30, 75], ⟨236, true, (47027/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [50, 67, 69, 30, 16, 35, 8], ⟨17, true, (85123/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [51, 68, 70, 31, 30, 34, 40], ⟨167, true, (99037/500000)⟩⟩]
def state21 : List Endpoint := [⟨167, true, (99037/500000)⟩, ⟨17, true, (85123/250000)⟩, ⟨236, true, (47027/500000)⟩, ⟨246, false, (62877/125000)⟩, ⟨56, true, (102943/1000000)⟩, ⟨567, true, (105767/1000000)⟩, ⟨367, true, (11037/62500)⟩, ⟨356, true, (243627/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [47, 5, 66, 69, 79, 33, 2], ⟨237, true, (94857/1000000)⟩⟩, ⟨.polynomial 29, [11, 51], ⟨156, true, (243769/1000000)⟩⟩, ⟨.polynomial 1, [89, 11, 78], ⟨12, true, (37041/125000)⟩⟩, ⟨.polynomial 31, [89, 87, 11], ⟨34, true, (210113/500000)⟩⟩, ⟨.polynomial 48, [90, 8, 11], ⟨35, true, (43957/100000)⟩⟩, ⟨.polynomial 32, [91, 86, 11], ⟨37, true, (11331/31250)⟩⟩, ⟨.polynomial 33, [89, 7, 74], ⟨14, true, (131623/250000)⟩⟩, ⟨.polynomial 58, [16, 87, 37], ⟨18, true, (354869/1000000)⟩⟩]
def state22 : List Endpoint := [⟨18, true, (354869/1000000)⟩, ⟨14, true, (131623/250000)⟩, ⟨37, true, (11331/31250)⟩, ⟨35, true, (43957/100000)⟩, ⟨34, true, (210113/500000)⟩, ⟨12, true, (37041/125000)⟩, ⟨156, true, (243769/1000000)⟩, ⟨237, true, (94857/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨18, true, (354869/1000000)⟩, ⟨14, true, (131623/250000)⟩, ⟨37, true, (11331/31250)⟩, ⟨35, true, (43957/100000)⟩, ⟨34, true, (210113/500000)⟩, ⟨12, true, (37041/125000)⟩, ⟨156, true, (243769/1000000)⟩, ⟨237, true, (94857/1000000)⟩, ⟨167, true, (99037/500000)⟩, ⟨17, true, (85123/250000)⟩, ⟨236, true, (47027/500000)⟩, ⟨246, false, (62877/125000)⟩, ⟨128, true, (204403/1000000)⟩, ⟨78, true, (174231/500000)⟩, ⟨48, true, (411501/1000000)⟩, ⟨27, true, (314371/1000000)⟩, ⟨24, true, (379309/1000000)⟩, ⟨124, true, (466007/1000000)⟩, ⟨127, true, (221403/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨146, false, (659989/1000000)⟩, ⟨456, false, (550313/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 19, 22, 24, 27, 29, 30, 32, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 34, [42, 40, 8], ⟨146, true, (192037/500000)⟩⟩, ⟨.polynomial 35, [6, 58, 61, 2, 36], ⟨16, true, (110901/1000000)⟩⟩, ⟨.polynomial 4, [54, 52, 12, 19, 13], ⟨123, true, (13041/125000)⟩⟩, ⟨.polynomial 52, [64, 22, 6, 54, 34], ⟨235, true, (51669/500000)⟩⟩, ⟨.polynomial 37, [8, 46, 60, 52, 34], ⟨347, true, (326/3125)⟩⟩, ⟨.polynomial 38, [2, 62, 55, 9, 15, 6, 40], ⟨136, true, (71233/500000)⟩⟩, ⟨.polynomial 39, [56, 20, 55, 7, 18, 63, 41], ⟨168, true, (6159/40000)⟩⟩, ⟨.polynomial 6, [53, 20, 44, 65, 52, 7, 35], ⟨137, true, (108127/500000)⟩⟩]
def state23 : List Endpoint := [⟨137, true, (108127/500000)⟩, ⟨168, true, (6159/40000)⟩, ⟨136, true, (71233/500000)⟩, ⟨347, true, (326/3125)⟩, ⟨235, true, (51669/500000)⟩, ⟨123, true, (13041/125000)⟩, ⟨16, true, (110901/1000000)⟩, ⟨146, true, (192037/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 10, [65, 20, 61, 25, 22, 58, 42], ⟨468, true, (46431/200000)⟩⟩, ⟨.polynomial 11, [63, 21, 22, 59, 62, 27, 43], ⟨678, true, (166141/1000000)⟩⟩, ⟨.polynomial 40, [14, 60, 58, 70, 11, 20, 42], ⟨246, true, (194049/1000000)⟩⟩, ⟨.polynomial 53, [3, 71, 20, 21, 13, 61, 43], ⟨267, true, (16261/125000)⟩⟩, ⟨.polynomial 14, [17, 57, 21, 8, 27, 58, 45], ⟨127, true, (223811/1000000)⟩⟩, ⟨.polynomial 41, [16, 55, 58, 14, 15, 57, 38], ⟨57, true, (38399/250000)⟩⟩, ⟨.polynomial 54, [30, 48, 15], ⟨124, true, (236197/500000)⟩⟩, ⟨.polynomial 18, [75, 72, 4], ⟨24, true, (380049/1000000)⟩⟩]
def state24 : List Endpoint := [⟨24, true, (380049/1000000)⟩, ⟨124, true, (236197/500000)⟩, ⟨57, true, (38399/250000)⟩, ⟨127, true, (223811/1000000)⟩, ⟨267, true, (16261/125000)⟩, ⟨246, true, (194049/1000000)⟩, ⟨678, true, (166141/1000000)⟩, ⟨468, true, (46431/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 42, [76, 14, 66], ⟨12, true, (296901/1000000)⟩⟩, ⟨.polynomial 55, [77, 71, 5], ⟨27, true, (39511/125000)⟩⟩, ⟨.polynomial 43, [77, 16, 12], ⟨13, true, (346367/1000000)⟩⟩, ⟨.polynomial 44, [75, 5, 62], ⟨45, true, (84899/250000)⟩⟩, ⟨.polynomial 59, [0, 34, 43], ⟨58, true, (502097/1000000)⟩⟩, ⟨.polynomial 22, [78, 74, 12], ⟨48, true, (83631/200000)⟩⟩, ⟨.polynomial 45, [20, 75, 15], ⟨18, true, (89469/250000)⟩⟩, ⟨.polynomial 23, [77, 76, 13], ⟨78, true, (352141/1000000)⟩⟩]
def state25 : List Endpoint := [⟨78, true, (352141/1000000)⟩, ⟨18, true, (89469/250000)⟩, ⟨48, true, (83631/200000)⟩, ⟨58, true, (502097/1000000)⟩, ⟨45, true, (84899/250000)⟩, ⟨13, true, (346367/1000000)⟩, ⟨27, true, (39511/125000)⟩, ⟨12, true, (296901/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 57, [2, 59], ⟨248, true, (68057/500000)⟩⟩, ⟨.polynomial 25, [2, 59], ⟨128, true, (206257/1000000)⟩⟩, ⟨.polynomial 26, [9], ⟨15, true, (296901/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [62, 16, 84, 87, 10, 28], ⟨16, true, (110979/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [62, 78, 0, 88, 32, 80, 76], ⟨346, true, (234331/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [63, 79, 1, 89, 32, 25, 75], ⟨356, true, (244383/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [64, 80, 2, 90, 32, 37, 22], ⟨367, true, (44589/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [63, 25, 3, 90, 17, 76, 68], ⟨567, true, (663/6250)⟩⟩]
def state26 : List Endpoint := [⟨567, true, (663/6250)⟩, ⟨367, true, (44589/250000)⟩, ⟨356, true, (244383/1000000)⟩, ⟨346, true, (234331/1000000)⟩, ⟨16, true, (110979/1000000)⟩, ⟨15, true, (296901/1000000)⟩, ⟨128, true, (206257/1000000)⟩, ⟨248, true, (68057/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [61, 23, 85, 89, 12, 11], ⟨56, true, (20791/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [62, 24, 86, 90, 68, 8], ⟨246, false, (125687/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [61, 27, 87, 6, 95, 31, 85], ⟨236, true, (94399/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [61, 78, 80, 30, 16, 36, 8], ⟨17, true, (341989/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [62, 79, 81, 31, 30, 35, 42], ⟨167, true, (24983/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [58, 5, 77, 80, 89, 33, 2], ⟨237, true, (94983/1000000)⟩⟩, ⟨.polynomial 29, [11, 62], ⟨156, true, (244413/1000000)⟩⟩, ⟨.polynomial 1, [99, 11, 89], ⟨12, true, (296979/1000000)⟩⟩]
def state27 : List Endpoint := [⟨12, true, (296979/1000000)⟩, ⟨156, true, (244413/1000000)⟩, ⟨237, true, (94983/1000000)⟩, ⟨167, true, (24983/125000)⟩, ⟨17, true, (341989/1000000)⟩, ⟨236, true, (94399/1000000)⟩, ⟨246, false, (125687/250000)⟩, ⟨56, true, (20791/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨12, true, (296979/1000000)⟩, ⟨156, true, (244413/1000000)⟩, ⟨237, true, (94983/1000000)⟩, ⟨167, true, (24983/125000)⟩, ⟨17, true, (341989/1000000)⟩, ⟨236, true, (94399/1000000)⟩, ⟨246, false, (125687/250000)⟩, ⟨56, true, (20791/200000)⟩, ⟨367, true, (44589/250000)⟩, ⟨356, true, (244383/1000000)⟩, ⟨346, true, (234331/1000000)⟩, ⟨16, true, (110979/1000000)⟩, ⟨128, true, (206257/1000000)⟩, ⟨78, true, (352141/1000000)⟩, ⟨48, true, (83631/200000)⟩, ⟨27, true, (39511/125000)⟩, ⟨24, true, (380049/1000000)⟩, ⟨124, true, (236197/500000)⟩, ⟨127, true, (223811/1000000)⟩, ⟨168, true, (6159/40000)⟩, ⟨358, true, (1/5)⟩, ⟨146, false, (659989/1000000)⟩, ⟨456, false, (550313/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 16, 18, 22, 24, 25, 27, 33, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 31, [60, 58, 10], ⟨34, true, (420331/1000000)⟩⟩, ⟨.polynomial 48, [61, 8, 10], ⟨35, true, (220669/500000)⟩⟩, ⟨.polynomial 32, [62, 57, 10], ⟨37, true, (91089/250000)⟩⟩, ⟨.polynomial 33, [60, 7, 46], ⟨14, true, (527989/1000000)⟩⟩, ⟨.polynomial 58, [15, 58, 23], ⟨18, true, (178977/500000)⟩⟩, ⟨.polynomial 34, [48, 46, 8], ⟨146, true, (48233/125000)⟩⟩, ⟨.polynomial 35, [6, 64, 67, 2, 42], ⟨16, true, (111191/1000000)⟩⟩, ⟨.polynomial 4, [60, 58, 12, 24, 13], ⟨123, true, (52951/500000)⟩⟩]
def state28 : List Endpoint := [⟨123, true, (52951/500000)⟩, ⟨16, true, (111191/1000000)⟩, ⟨146, true, (48233/125000)⟩, ⟨18, true, (178977/500000)⟩, ⟨14, true, (527989/1000000)⟩, ⟨37, true, (91089/250000)⟩, ⟨35, true, (220669/500000)⟩, ⟨34, true, (420331/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 52, [70, 28, 6, 60, 40], ⟨235, true, (12953/125000)⟩⟩, ⟨.polynomial 37, [8, 52, 66, 58, 40], ⟨347, true, (104333/1000000)⟩⟩, ⟨.polynomial 38, [2, 68, 61, 9, 15, 6, 46], ⟨136, true, (143161/1000000)⟩⟩, ⟨.polynomial 39, [62, 25, 61, 7, 23, 69, 47], ⟨168, true, (155323/1000000)⟩⟩, ⟨.polynomial 6, [59, 25, 50, 71, 58, 7, 41], ⟨137, true, (109181/500000)⟩⟩, ⟨.polynomial 10, [71, 25, 67, 30, 27, 64, 48], ⟨468, true, (235351/1000000)⟩⟩, ⟨.polynomial 11, [69, 26, 27, 65, 68, 32, 49], ⟨678, true, (33569/200000)⟩⟩, ⟨.polynomial 40, [14, 66, 64, 76, 11, 20, 48], ⟨246, true, (194553/1000000)⟩⟩]
def state29 : List Endpoint := [⟨246, true, (194553/1000000)⟩, ⟨678, true, (33569/200000)⟩, ⟨468, true, (235351/1000000)⟩, ⟨137, true, (109181/500000)⟩, ⟨168, true, (155323/1000000)⟩, ⟨136, true, (143161/1000000)⟩, ⟨347, true, (104333/1000000)⟩, ⟨235, true, (12953/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 53, [3, 77, 20, 21, 13, 67, 49], ⟨267, true, (65513/500000)⟩⟩, ⟨.polynomial 14, [17, 63, 21, 8, 32, 64, 51], ⟨127, true, (224999/1000000)⟩⟩, ⟨.polynomial 41, [16, 61, 64, 14, 15, 63, 44], ⟨57, true, (154191/1000000)⟩⟩, ⟨.polynomial 54, [35, 54, 15], ⟨124, true, (474631/1000000)⟩⟩, ⟨.polynomial 18, [81, 78, 4], ⟨24, true, (380553/1000000)⟩⟩, ⟨.polynomial 42, [82, 14, 72], ⟨12, true, (297191/1000000)⟩⟩, ⟨.polynomial 55, [83, 77, 5], ⟨27, true, (158513/500000)⟩⟩, ⟨.polynomial 43, [83, 16, 12], ⟨13, true, (43419/125000)⟩⟩]
def state30 : List Endpoint := [⟨13, true, (43419/125000)⟩, ⟨27, true, (158513/500000)⟩, ⟨12, true, (297191/1000000)⟩, ⟨24, true, (380553/1000000)⟩, ⟨124, true, (474631/1000000)⟩, ⟨57, true, (154191/1000000)⟩, ⟨127, true, (224999/1000000)⟩, ⟨267, true, (65513/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 44, [81, 5, 68], ⟨45, true, (340191/1000000)⟩⟩, ⟨.polynomial 59, [0, 39, 49], ⟨58, true, (254673/500000)⟩⟩, ⟨.polynomial 22, [84, 80, 12], ⟨48, true, (421351/1000000)⟩⟩, ⟨.polynomial 45, [20, 81, 15], ⟨18, true, (179757/500000)⟩⟩, ⟨.polynomial 23, [83, 82, 13], ⟨78, true, (70769/200000)⟩⟩, ⟨.polynomial 57, [2, 65], ⟨248, true, (27431/200000)⟩⟩, ⟨.polynomial 25, [2, 65], ⟨128, true, (207201/1000000)⟩⟩, ⟨.polynomial 26, [9], ⟨15, true, (297191/1000000)⟩⟩]
def state31 : List Endpoint := [⟨15, true, (297191/1000000)⟩, ⟨128, true, (207201/1000000)⟩, ⟨248, true, (27431/200000)⟩, ⟨78, true, (70769/200000)⟩, ⟨18, true, (179757/500000)⟩, ⟨48, true, (421351/1000000)⟩, ⟨58, true, (254673/500000)⟩, ⟨45, true, (340191/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [68, 16, 90, 93, 10, 28], ⟨16, true, (111219/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [68, 84, 0, 94, 32, 86, 82], ⟨346, true, (234353/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [69, 85, 1, 95, 32, 25, 81], ⟨356, true, (122463/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [70, 86, 2, 96, 32, 37, 22], ⟨367, true, (179259/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [69, 25, 3, 96, 17, 82, 74], ⟨567, true, (106273/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [67, 23, 91, 95, 12, 11], ⟨56, true, (26231/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [68, 24, 92, 96, 74, 8], ⟨246, false, (25131/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [67, 27, 93, 6, 101, 31, 91], ⟨236, true, (94593/1000000)⟩⟩]
def state32 : List Endpoint := [⟨236, true, (94593/1000000)⟩, ⟨246, false, (25131/50000)⟩, ⟨56, true, (26231/250000)⟩, ⟨567, true, (106273/1000000)⟩, ⟨367, true, (179259/1000000)⟩, ⟨356, true, (122463/500000)⟩, ⟨346, true, (234353/1000000)⟩, ⟨16, true, (111219/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨236, true, (94593/1000000)⟩, ⟨246, false, (25131/50000)⟩, ⟨56, true, (26231/250000)⟩, ⟨567, true, (106273/1000000)⟩, ⟨367, true, (179259/1000000)⟩, ⟨356, true, (122463/500000)⟩, ⟨346, true, (234353/1000000)⟩, ⟨16, true, (111219/1000000)⟩, ⟨15, true, (297191/1000000)⟩, ⟨128, true, (207201/1000000)⟩, ⟨78, true, (70769/200000)⟩, ⟨48, true, (421351/1000000)⟩, ⟨58, true, (254673/500000)⟩, ⟨13, true, (43419/125000)⟩, ⟨27, true, (158513/500000)⟩, ⟨24, true, (380553/1000000)⟩, ⟨124, true, (474631/1000000)⟩, ⟨127, true, (224999/1000000)⟩, ⟨168, true, (155323/1000000)⟩, ⟨136, true, (143161/1000000)⟩, ⟨347, true, (104333/1000000)⟩, ⟨235, true, (12953/125000)⟩, ⟨146, true, (48233/125000)⟩, ⟨14, true, (527989/1000000)⟩, ⟨156, true, (244413/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨146, false, (659989/1000000)⟩, ⟨456, false, (550313/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 16, 17, 19, 20, 22, 28, 29, 30, 31, 34, 36, 41, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [32, 49, 51, 20, 13, 23, 8], ⟨17, true, (342587/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [33, 50, 52, 21, 20, 23, 25], ⟨167, true, (200729/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [29, 5, 48, 51, 60, 23, 2], ⟨237, true, (11883/125000)⟩⟩, ⟨.polynomial 29, [11, 33], ⟨156, true, (61163/250000)⟩⟩, ⟨.polynomial 1, [70, 11, 60], ⟨12, true, (297219/1000000)⟩⟩, ⟨.polynomial 31, [70, 68, 11], ⟨34, true, (420353/1000000)⟩⟩, ⟨.polynomial 48, [71, 8, 11], ⟨35, true, (8857/20000)⟩⟩, ⟨.polynomial 32, [72, 67, 11], ⟨37, true, (365259/1000000)⟩⟩]
def state33 : List Endpoint := [⟨37, true, (365259/1000000)⟩, ⟨35, true, (8857/20000)⟩, ⟨34, true, (420353/1000000)⟩, ⟨12, true, (297219/1000000)⟩, ⟨156, true, (61163/250000)⟩, ⟨237, true, (11883/125000)⟩, ⟨167, true, (200729/1000000)⟩, ⟨17, true, (342587/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 33, [70, 7, 56], ⟨14, true, (528587/1000000)⟩⟩, ⟨.polynomial 58, [16, 68, 27], ⟨18, true, (179771/500000)⟩⟩, ⟨.polynomial 34, [58, 56, 8], ⟨146, true, (386729/1000000)⟩⟩, ⟨.polynomial 35, [6, 74, 77, 2, 52], ⟨16, true, (13913/125000)⟩⟩, ⟨.polynomial 4, [70, 68, 12, 28, 13], ⟨123, true, (106533/1000000)⟩⟩, ⟨.polynomial 52, [80, 38, 6, 70, 50], ⟨235, true, (25967/250000)⟩⟩, ⟨.polynomial 37, [8, 62, 76, 68, 50], ⟨347, true, (20867/200000)⟩⟩, ⟨.polynomial 38, [2, 78, 71, 9, 15, 6, 56], ⟨136, true, (143479/1000000)⟩⟩]
def state34 : List Endpoint := [⟨136, true, (143479/1000000)⟩, ⟨347, true, (20867/200000)⟩, ⟨235, true, (25967/250000)⟩, ⟨123, true, (106533/1000000)⟩, ⟨16, true, (13913/125000)⟩, ⟨146, true, (386729/1000000)⟩, ⟨18, true, (179771/500000)⟩, ⟨14, true, (528587/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 39, [72, 27, 71, 7, 25, 79, 57], ⟨168, true, (77981/500000)⟩⟩, ⟨.polynomial 6, [69, 27, 60, 81, 68, 7, 51], ⟨137, true, (54839/250000)⟩⟩, ⟨.polynomial 10, [81, 27, 77, 34, 29, 74, 58], ⟨468, true, (2959/12500)⟩⟩, ⟨.polynomial 11, [79, 28, 29, 75, 78, 36, 59], ⟨678, true, (42167/250000)⟩⟩, ⟨.polynomial 40, [14, 76, 74, 86, 11, 20, 58], ⟨246, true, (194797/1000000)⟩⟩, ⟨.polynomial 12, [14, 77, 73, 87, 29, 21, 59], ⟨256, true, (82401/500000)⟩⟩, ⟨.polynomial 60, [47, 88, 34, 22, 86, 0, 61], ⟨268, true, (23419/250000)⟩⟩, ⟨.polynomial 53, [5, 89, 22, 23, 15, 79, 61], ⟨267, true, (3287/25000)⟩⟩]
def state35 : List Endpoint := [⟨267, true, (3287/25000)⟩, ⟨268, true, (23419/250000)⟩, ⟨256, true, (82401/500000)⟩, ⟨246, true, (194797/1000000)⟩, ⟨678, true, (42167/250000)⟩, ⟨468, true, (2959/12500)⟩, ⟨137, true, (54839/250000)⟩, ⟨168, true, (77981/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 41, [17, 72, 75, 15, 16, 74, 55], ⟨57, true, (77271/500000)⟩⟩, ⟨.polynomial 54, [40, 65, 16], ⟨124, true, (475733/1000000)⟩⟩, ⟨.polynomial 18, [92, 89, 5], ⟨24, true, (380797/1000000)⟩⟩, ⟨.polynomial 42, [93, 15, 83], ⟨12, true, (37163/125000)⟩⟩, ⟨.polynomial 61, [68, 42, 27], ⟨127, true, (113103/500000)⟩⟩, ⟨.polynomial 55, [95, 89, 5], ⟨27, true, (7937/25000)⟩⟩, ⟨.polynomial 43, [95, 18, 14], ⟨13, true, (347783/1000000)⟩⟩, ⟨.polynomial 44, [93, 6, 80], ⟨45, true, (170271/500000)⟩⟩]
def state36 : List Endpoint := [⟨45, true, (170271/500000)⟩, ⟨13, true, (347783/1000000)⟩, ⟨27, true, (7937/25000)⟩, ⟨127, true, (113103/500000)⟩, ⟨12, true, (37163/125000)⟩, ⟨24, true, (380797/1000000)⟩, ⟨124, true, (475733/1000000)⟩, ⟨57, true, (77271/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨45, true, (170271/500000)⟩, ⟨13, true, (347783/1000000)⟩, ⟨27, true, (7937/25000)⟩, ⟨127, true, (113103/500000)⟩, ⟨12, true, (37163/125000)⟩, ⟨24, true, (380797/1000000)⟩, ⟨124, true, (475733/1000000)⟩, ⟨268, true, (23419/250000)⟩, ⟨246, true, (194797/1000000)⟩, ⟨678, true, (42167/250000)⟩, ⟨468, true, (2959/12500)⟩, ⟨137, true, (54839/250000)⟩, ⟨168, true, (77981/500000)⟩, ⟨136, true, (143479/1000000)⟩, ⟨347, true, (20867/200000)⟩, ⟨235, true, (25967/250000)⟩, ⟨123, true, (106533/1000000)⟩, ⟨16, true, (13913/125000)⟩, ⟨146, true, (386729/1000000)⟩, ⟨14, true, (528587/1000000)⟩, ⟨37, true, (365259/1000000)⟩, ⟨35, true, (8857/20000)⟩, ⟨34, true, (420353/1000000)⟩, ⟨156, true, (61163/250000)⟩, ⟨237, true, (11883/125000)⟩, ⟨48, true, (421351/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨146, false, (659989/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 43, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 59, [0, 25, 29], ⟨58, true, (512893/1000000)⟩⟩, ⟨.polynomial 22, [63, 59, 11], ⟨48, true, (1321/3125)⟩⟩, ⟨.polynomial 45, [19, 60, 14], ⟨18, true, (180133/500000)⟩⟩, ⟨.polynomial 23, [62, 61, 12], ⟨78, true, (88667/250000)⟩⟩, ⟨.polynomial 57, [2, 45], ⟨248, true, (86/625)⟩⟩, ⟨.polynomial 25, [2, 45], ⟨128, true, (103817/500000)⟩⟩, ⟨.polynomial 26, [10], ⟨15, true, (37163/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [48, 15, 69, 72, 11, 26], ⟨16, true, (22263/200000)⟩⟩]
def state37 : List Endpoint := [⟨16, true, (22263/200000)⟩, ⟨15, true, (37163/125000)⟩, ⟨128, true, (103817/500000)⟩, ⟨248, true, (86/625)⟩, ⟨78, true, (88667/250000)⟩, ⟨18, true, (180133/500000)⟩, ⟨48, true, (1321/3125)⟩, ⟨58, true, (512893/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [48, 63, 0, 73, 30, 65, 62], ⟨346, true, (117179/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [49, 64, 1, 74, 30, 24, 61], ⟨356, true, (245389/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [50, 65, 2, 75, 30, 34, 21], ⟨367, true, (2808/15625)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [46, 21, 69, 73, 11, 10], ⟨56, true, (21081/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [47, 22, 70, 74, 53, 7], ⟨246, false, (100513/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [46, 25, 71, 5, 79, 29, 69], ⟨236, true, (94671/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [46, 63, 65, 28, 15, 33, 7], ⟨17, true, (342829/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [47, 64, 66, 29, 28, 33, 38], ⟨167, true, (201121/1000000)⟩⟩]
def state38 : List Endpoint := [⟨167, true, (201121/1000000)⟩, ⟨17, true, (342829/1000000)⟩, ⟨236, true, (94671/1000000)⟩, ⟨246, false, (100513/200000)⟩, ⟨56, true, (21081/200000)⟩, ⟨367, true, (2808/15625)⟩, ⟨356, true, (245389/1000000)⟩, ⟨346, true, (117179/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [43, 0, 62, 64, 73, 32, 2], ⟨237, true, (47571/500000)⟩⟩, ⟨.polynomial 29, [10, 47], ⟨156, true, (48949/200000)⟩⟩, ⟨.polynomial 1, [83, 10, 73], ⟨12, true, (59463/200000)⟩⟩, ⟨.polynomial 31, [83, 81, 10], ⟨34, true, (210179/500000)⟩⟩, ⟨.polynomial 48, [84, 8, 10], ⟨35, true, (221897/500000)⟩⟩, ⟨.polynomial 32, [85, 80, 10], ⟨37, true, (22857/62500)⟩⟩, ⟨.polynomial 33, [83, 7, 70], ⟨14, true, (528829/1000000)⟩⟩, ⟨.polynomial 58, [15, 81, 35], ⟨18, true, (360277/1000000)⟩⟩]
def state39 : List Endpoint := [⟨18, true, (360277/1000000)⟩, ⟨14, true, (528829/1000000)⟩, ⟨37, true, (22857/62500)⟩, ⟨35, true, (221897/500000)⟩, ⟨34, true, (210179/500000)⟩, ⟨12, true, (59463/200000)⟩, ⟨156, true, (48949/200000)⟩, ⟨237, true, (47571/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 34, [72, 70, 8], ⟨146, true, (387121/1000000)⟩⟩, ⟨.polynomial 35, [6, 87, 90, 2, 66], ⟨16, true, (111349/1000000)⟩⟩, ⟨.polynomial 4, [83, 81, 12, 32, 13], ⟨123, true, (53413/500000)⟩⟩, ⟨.polynomial 52, [93, 53, 6, 83, 64], ⟨235, true, (104021/1000000)⟩⟩, ⟨.polynomial 37, [8, 76, 89, 82, 64], ⟨347, true, (6521/62500)⟩⟩, ⟨.polynomial 38, [2, 91, 84, 9, 15, 6, 70], ⟨136, true, (35903/250000)⟩⟩, ⟨.polynomial 39, [85, 28, 37, 7, 24, 92, 71], ⟨168, true, (31351/200000)⟩⟩, ⟨.polynomial 6, [83, 27, 74, 94, 82, 7, 65], ⟨137, true, (27479/125000)⟩⟩]
def state40 : List Endpoint := [⟨137, true, (27479/125000)⟩, ⟨168, true, (31351/200000)⟩, ⟨136, true, (35903/250000)⟩, ⟨347, true, (6521/62500)⟩, ⟨235, true, (104021/1000000)⟩, ⟨123, true, (53413/500000)⟩, ⟨16, true, (111349/1000000)⟩, ⟨146, true, (387121/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨137, true, (27479/125000)⟩, ⟨168, true, (31351/200000)⟩, ⟨136, true, (35903/250000)⟩, ⟨347, true, (6521/62500)⟩, ⟨235, true, (104021/1000000)⟩, ⟨123, true, (53413/500000)⟩, ⟨16, true, (111349/1000000)⟩, ⟨146, true, (387121/1000000)⟩, ⟨14, true, (528829/1000000)⟩, ⟨37, true, (22857/62500)⟩, ⟨35, true, (221897/500000)⟩, ⟨34, true, (210179/500000)⟩, ⟨156, true, (48949/200000)⟩, ⟨237, true, (47571/500000)⟩, ⟨17, true, (342829/1000000)⟩, ⟨236, true, (94671/1000000)⟩, ⟨15, true, (37163/125000)⟩, ⟨128, true, (103817/500000)⟩, ⟨78, true, (88667/250000)⟩, ⟨48, true, (1321/3125)⟩, ⟨58, true, (512893/1000000)⟩, ⟨27, true, (7937/25000)⟩, ⟨127, true, (113103/500000)⟩, ⟨24, true, (380797/1000000)⟩, ⟨124, true, (475733/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨146, false, (659989/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 17, 18, 25, 26, 28, 30, 31, 34, 35, 37, 38, 58, 59, 60, 61, 63, 64, 65, 66, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 10, [58, 17, 54, 24, 19, 51, 36], ⟨468, true, (237343/1000000)⟩⟩, ⟨.polynomial 11, [56, 18, 19, 52, 55, 23, 37], ⟨678, true, (169197/1000000)⟩⟩, ⟨.polynomial 40, [13, 53, 52, 63, 10, 17, 36], ⟨246, true, (38979/200000)⟩⟩, ⟨.polynomial 12, [13, 54, 51, 64, 19, 18, 37], ⟨256, true, (164987/1000000)⟩⟩, ⟨.polynomial 60, [29, 65, 24, 19, 63, 0, 39], ⟨268, true, (23531/250000)⟩⟩, ⟨.polynomial 53, [5, 66, 19, 20, 14, 56, 39], ⟨267, true, (65843/500000)⟩⟩, ⟨.polynomial 41, [16, 50, 53, 14, 15, 52, 35], ⟨57, true, (154731/1000000)⟩⟩, ⟨.polynomial 54, [30, 43, 15], ⟨124, true, (476219/1000000)⟩⟩]
def state41 : List Endpoint := [⟨124, true, (476219/1000000)⟩, ⟨57, true, (154731/1000000)⟩, ⟨267, true, (65843/500000)⟩, ⟨268, true, (23531/250000)⟩, ⟨256, true, (164987/1000000)⟩, ⟨246, true, (38979/200000)⟩, ⟨678, true, (169197/1000000)⟩, ⟨468, true, (237343/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 18, [69, 66, 5], ⟨24, true, (76179/200000)⟩⟩, ⟨.polynomial 42, [70, 15, 60], ⟨12, true, (297349/1000000)⟩⟩, ⟨.polynomial 61, [46, 31, 24], ⟨127, true, (113451/500000)⟩⟩, ⟨.polynomial 55, [72, 66, 5], ⟨27, true, (158843/500000)⟩⟩, ⟨.polynomial 43, [72, 18, 14], ⟨13, true, (347961/1000000)⟩⟩, ⟨.polynomial 44, [70, 6, 58], ⟨45, true, (340731/1000000)⟩⟩, ⟨.polynomial 59, [0, 33, 42], ⟨58, true, (514451/1000000)⟩⟩, ⟨.polynomial 22, [73, 69, 14], ⟨48, true, (423343/1000000)⟩⟩]
def state42 : List Endpoint := [⟨48, true, (423343/1000000)⟩, ⟨58, true, (514451/1000000)⟩, ⟨45, true, (340731/1000000)⟩, ⟨13, true, (347961/1000000)⟩, ⟨27, true, (158843/500000)⟩, ⟨127, true, (113451/500000)⟩, ⟨12, true, (297349/1000000)⟩, ⟨24, true, (76179/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 45, [22, 70, 17], ⟨18, true, (22569/62500)⟩⟩, ⟨.polynomial 23, [72, 71, 15], ⟨78, true, (355197/1000000)⟩⟩, ⟨.polynomial 62, [21, 65, 63], ⟨345, true, (9073/31250)⟩⟩, ⟨.polynomial 57, [3, 56], ⟨248, true, (137803/1000000)⟩⟩, ⟨.polynomial 25, [3, 56], ⟨128, true, (208117/1000000)⟩⟩, ⟨.polynomial 26, [11], ⟨15, true, (297349/1000000)⟩⟩, ⟨.polynomial 63, [3], ⟨135, false, (22177/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [60, 20, 81, 84, 13, 31], ⟨16, true, (55677/500000)⟩⟩]
def state43 : List Endpoint := [⟨16, true, (55677/500000)⟩, ⟨135, false, (22177/31250)⟩, ⟨15, true, (297349/1000000)⟩, ⟨128, true, (208117/1000000)⟩, ⟨248, true, (137803/1000000)⟩, ⟨345, true, (9073/31250)⟩, ⟨78, true, (355197/1000000)⟩, ⟨18, true, (22569/62500)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [60, 75, 0, 85, 35, 77, 74], ⟨346, true, (234359/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [61, 76, 1, 86, 35, 29, 73], ⟨356, true, (245679/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [62, 77, 2, 87, 35, 39, 26], ⟨367, true, (44989/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [60, 26, 81, 85, 13, 12], ⟨56, true, (105621/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [61, 27, 82, 86, 65, 8], ⟨246, false, (25127/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [60, 30, 83, 5, 91, 34, 81], ⟨236, true, (94707/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [60, 75, 77, 33, 17, 38, 8], ⟨17, true, (21433/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [61, 76, 78, 34, 33, 38, 43], ⟨167, true, (201289/1000000)⟩⟩]
def state44 : List Endpoint := [⟨167, true, (201289/1000000)⟩, ⟨17, true, (21433/62500)⟩, ⟨236, true, (94707/1000000)⟩, ⟨246, false, (25127/50000)⟩, ⟨56, true, (105621/1000000)⟩, ⟨367, true, (44989/250000)⟩, ⟨356, true, (245679/1000000)⟩, ⟨346, true, (234359/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨167, true, (201289/1000000)⟩, ⟨17, true, (21433/62500)⟩, ⟨236, true, (94707/1000000)⟩, ⟨246, false, (25127/50000)⟩, ⟨56, true, (105621/1000000)⟩, ⟨367, true, (44989/250000)⟩, ⟨356, true, (245679/1000000)⟩, ⟨346, true, (234359/1000000)⟩, ⟨16, true, (55677/500000)⟩, ⟨135, false, (22177/31250)⟩, ⟨15, true, (297349/1000000)⟩, ⟨128, true, (208117/1000000)⟩, ⟨345, true, (9073/31250)⟩, ⟨78, true, (355197/1000000)⟩, ⟨48, true, (423343/1000000)⟩, ⟨58, true, (514451/1000000)⟩, ⟨27, true, (158843/500000)⟩, ⟨127, true, (113451/500000)⟩, ⟨24, true, (76179/200000)⟩, ⟨124, true, (476219/1000000)⟩, ⟨268, true, (23531/250000)⟩, ⟨168, true, (31351/200000)⟩, ⟨347, true, (6521/62500)⟩, ⟨123, true, (53413/500000)⟩, ⟨358, true, (1/5)⟩, ⟨146, false, (659989/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨345, false, (31657/55000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 20, 21, 23, 24, 27, 33, 35, 37, 57, 58, 59, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [25, 0, 39, 41, 49, 23, 2], ⟨237, true, (23797/250000)⟩⟩, ⟨.polynomial 1, [58, 9, 48], ⟨12, true, (148677/500000)⟩⟩, ⟨.polynomial 31, [58, 56, 9], ⟨34, true, (420359/1000000)⟩⟩, ⟨.polynomial 48, [59, 7, 9], ⟨35, true, (4443/10000)⟩⟩, ⟨.polynomial 32, [60, 55, 9], ⟨37, true, (91489/250000)⟩⟩, ⟨.polynomial 33, [58, 6, 46], ⟨14, true, (16529/31250)⟩⟩, ⟨.polynomial 58, [14, 56, 27], ⟨18, true, (361109/1000000)⟩⟩, ⟨.polynomial 35, [5, 61, 64, 1, 41], ⟨16, true, (13921/125000)⟩⟩]
def state45 : List Endpoint := [⟨16, true, (13921/125000)⟩, ⟨18, true, (361109/1000000)⟩, ⟨14, true, (16529/31250)⟩, ⟨37, true, (91489/250000)⟩, ⟨35, true, (4443/10000)⟩, ⟨34, true, (420359/1000000)⟩, ⟨12, true, (148677/500000)⟩, ⟨237, true, (23797/250000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 4, [57, 55, 10, 27, 11], ⟨123, true, (106957/1000000)⟩⟩, ⟨.polynomial 38, [0, 63, 56, 6, 11, 3, 43], ⟨136, true, (143671/1000000)⟩⟩, ⟨.polynomial 39, [57, 24, 30, 4, 21, 64, 44], ⟨168, true, (157261/1000000)⟩⟩, ⟨.polynomial 6, [55, 24, 47, 66, 54, 4, 40], ⟨137, true, (220177/1000000)⟩⟩, ⟨.polynomial 10, [66, 23, 62, 31, 26, 59, 45], ⟨468, true, (59421/250000)⟩⟩, ⟨.polynomial 11, [64, 24, 26, 60, 63, 30, 46], ⟨678, true, (169563/1000000)⟩⟩, ⟨.polynomial 40, [11, 61, 60, 71, 8, 16, 45], ⟨246, true, (97469/500000)⟩⟩, ⟨.polynomial 12, [11, 62, 59, 72, 25, 17, 46], ⟨256, true, (165081/1000000)⟩⟩]
def state46 : List Endpoint := [⟨256, true, (165081/1000000)⟩, ⟨246, true, (97469/500000)⟩, ⟨678, true, (169563/1000000)⟩, ⟨468, true, (59421/250000)⟩, ⟨137, true, (220177/1000000)⟩, ⟨168, true, (157261/1000000)⟩, ⟨136, true, (143671/1000000)⟩, ⟨123, true, (106957/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 60, [40, 73, 31, 18, 71, 0, 48], ⟨268, true, (23581/250000)⟩⟩, ⟨.polynomial 54, [35, 50, 11], ⟨124, true, (7444/15625)⟩⟩, ⟨.polynomial 42, [75, 10, 65], ⟨12, true, (37171/125000)⟩⟩, ⟨.polynomial 61, [52, 35, 20], ⟨127, true, (227207/1000000)⟩⟩, ⟨.polynomial 43, [76, 12, 10], ⟨13, true, (348039/1000000)⟩⟩, ⟨.polynomial 22, [75, 71, 8], ⟨48, true, (105921/250000)⟩⟩, ⟨.polynomial 45, [14, 72, 11], ⟨18, true, (361629/1000000)⟩⟩, ⟨.polynomial 23, [74, 73, 9], ⟨78, true, (355563/1000000)⟩⟩]
def state47 : List Endpoint := [⟨78, true, (355563/1000000)⟩, ⟨18, true, (361629/1000000)⟩, ⟨48, true, (105921/250000)⟩, ⟨13, true, (348039/1000000)⟩, ⟨127, true, (227207/1000000)⟩, ⟨12, true, (37171/125000)⟩, ⟨124, true, (7444/15625)⟩, ⟨268, true, (23581/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 57, [2, 58], ⟨248, true, (68957/500000)⟩⟩, ⟨.polynomial 25, [2, 58], ⟨128, true, (10421/50000)⟩⟩, ⟨.polynomial 64, [27, 52], ⟨79, true, (129729/500000)⟩⟩, ⟨.polynomial 26, [8], ⟨15, true, (37171/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [62, 13, 82, 85, 9, 22], ⟨16, true, (11137/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [62, 76, 0, 86, 24, 28, 17], ⟨367, true, (180109/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [60, 17, 80, 84, 64, 5], ⟨246, false, (251263/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [59, 20, 81, 2, 89, 22, 79], ⟨236, true, (94723/1000000)⟩⟩]
def state48 : List Endpoint := [⟨236, true, (94723/1000000)⟩, ⟨246, false, (251263/500000)⟩, ⟨367, true, (180109/1000000)⟩, ⟨16, true, (11137/100000)⟩, ⟨15, true, (37171/125000)⟩, ⟨79, true, (129729/500000)⟩, ⟨128, true, (10421/50000)⟩, ⟨248, true, (68957/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨236, true, (94723/1000000)⟩, ⟨246, false, (251263/500000)⟩, ⟨367, true, (180109/1000000)⟩, ⟨16, true, (11137/100000)⟩, ⟨15, true, (37171/125000)⟩, ⟨79, true, (129729/500000)⟩, ⟨128, true, (10421/50000)⟩, ⟨78, true, (355563/1000000)⟩, ⟨48, true, (105921/250000)⟩, ⟨13, true, (348039/1000000)⟩, ⟨127, true, (227207/1000000)⟩, ⟨124, true, (7444/15625)⟩, ⟨268, true, (23581/250000)⟩, ⟨168, true, (157261/1000000)⟩, ⟨14, true, (16529/31250)⟩, ⟨34, true, (420359/1000000)⟩, ⟨135, false, (22177/31250)⟩, ⟨345, true, (9073/31250)⟩, ⟨347, true, (6521/62500)⟩, ⟨19, false, (249/1000)⟩, ⟨345, false, (31657/55000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 14, 15, 21, 26, 29, 41, 44, 54, 58, 59, 60, 61, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [20, 33, 34, 18, 9, 14, 4], ⟨17, true, (342969/1000000)⟩⟩, ⟨.polynomial 1, [48, 4, 38], ⟨12, true, (29737/100000)⟩⟩, ⟨.polynomial 32, [48, 43, 4], ⟨37, true, (366109/1000000)⟩⟩, ⟨.polynomial 33, [46, 2, 35], ⟨14, true, (528969/1000000)⟩⟩, ⟨.polynomial 65, [47, 9, 32], ⟨49, true, (222729/500000)⟩⟩, ⟨.polynomial 58, [8, 45, 18], ⟨18, true, (361631/1000000)⟩⟩, ⟨.polynomial 35, [4, 50, 53, 2, 31], ⟨16, true, (6961/62500)⟩⟩, ⟨.polynomial 4, [46, 44, 7, 18, 8], ⟨123, true, (26753/250000)⟩⟩]
def state49 : List Endpoint := [⟨123, true, (26753/250000)⟩, ⟨16, true, (6961/62500)⟩, ⟨18, true, (361631/1000000)⟩, ⟨49, true, (222729/500000)⟩, ⟨14, true, (528969/1000000)⟩, ⟨37, true, (366109/1000000)⟩, ⟨12, true, (29737/100000)⟩, ⟨17, true, (342969/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 38, [0, 52, 45, 23, 8, 4, 33], ⟨136, true, (143697/1000000)⟩⟩, ⟨.polynomial 39, [46, 17, 21, 5, 15, 53, 34], ⟨168, true, (157507/1000000)⟩⟩, ⟨.polynomial 6, [45, 17, 37, 55, 44, 4, 32], ⟨137, true, (22041/100000)⟩⟩, ⟨.polynomial 10, [55, 17, 51, 22, 19, 48, 35], ⟨468, true, (47573/200000)⟩⟩, ⟨.polynomial 11, [53, 18, 19, 49, 52, 22, 36], ⟨678, true, (42443/250000)⟩⟩, ⟨.polynomial 53, [2, 60, 12, 13, 10, 50, 36], ⟨267, true, (13187/100000)⟩⟩, ⟨.polynomial 42, [61, 7, 51], ⟨12, true, (9293/31250)⟩⟩, ⟨.polynomial 42, [39, 8, 52], ⟨26, false, (229031/1000000)⟩⟩]
def state50 : List Endpoint := [⟨26, false, (229031/1000000)⟩, ⟨12, true, (9293/31250)⟩, ⟨267, true, (13187/100000)⟩, ⟨678, true, (42443/250000)⟩, ⟨468, true, (47573/200000)⟩, ⟨137, true, (22041/100000)⟩, ⟨168, true, (157507/1000000)⟩, ⟨136, true, (143697/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 55, [63, 57, 2], ⟨27, true, (31787/100000)⟩⟩, ⟨.polynomial 43, [63, 10, 8], ⟨13, true, (348073/1000000)⟩⟩, ⟨.polynomial 22, [62, 58, 6], ⟨48, true, (84773/200000)⟩⟩, ⟨.polynomial 23, [60, 59, 6], ⟨78, true, (88943/250000)⟩⟩, ⟨.polynomial 57, [1, 45], ⟨248, true, (137973/1000000)⟩⟩, ⟨.polynomial 26, [6], ⟨15, true, (9293/31250)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [43, 12, 62, 15, 70, 14, 60], ⟨236, true, (9473/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [43, 56, 57, 41, 5, 19, 1], ⟨17, true, (342987/1000000)⟩⟩]
def state51 : List Endpoint := [⟨17, true, (342987/1000000)⟩, ⟨236, true, (9473/100000)⟩, ⟨15, true, (9293/31250)⟩, ⟨248, true, (137973/1000000)⟩, ⟨78, true, (88943/250000)⟩, ⟨48, true, (84773/200000)⟩, ⟨13, true, (348073/1000000)⟩, ⟨27, true, (31787/100000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-9293/31250),[])]
def factor1 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-420359/1000000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-348073/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-84773/200000),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-222729/500000),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[0]), ((-528969/1000000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-137973/1000000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [((22177/31250),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor10 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((22177/31250),[])]
def factor11 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6]), ((229031/1000000),[])]
def factor14 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-9473/100000),[])]
def factor15 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-47573/200000),[])]
def factor16 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-6961/62500),[])]
def factor17 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-143697/1000000),[])]
def factor18 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-31787/100000),[])]
def factor19 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-342987/1000000),[])]
def factor20 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-42443/250000),[])]
def factor21 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-366109/1000000),[])]
def factor26 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-88943/250000),[])]
def factor29 : Polynomial := [(1,[5]),(-1,[3])]
def factor30 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[4]), (-1,[1]), ((-21/250),[])]
def factor35 : Polynomial := [(1,[4]),(-1,[3])]
def factor36 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation37
def terms : SignedPoly := [((-279/500),[]), (1,[(0,2,4)]), (1,[(0,4,5)]), (1,[(2,6,7)]), (-1,[(5,6,7)])]
end CoordinateRelation37
def factor37 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), ((221/500),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[1, 9]), (1,[1, 7]), (1,[6]), (1,[4, 9]), (-1,[4, 7]), (-1,[8])]
namespace CoordinateRelation38
def rel : Relation := Relation.quad (3,8,4,5) [7] false
end CoordinateRelation38
def factor38 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
def factor39 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor41 : Polynomial := [(-1,[5, 12]), (1,[0, 12]), ((249/1000),[])]
def factor42 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6]), ((-93/1000),[])]
def factor43 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor44 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor45 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨12, true, (9293/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((9293/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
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
  · have he := hb (⟨13, true, (348073/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((348073/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (84773/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((84773/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (222729/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((222729/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (528969/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((528969/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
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
  · have he := hb (⟨248, true, (137973/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((137973/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨345, true, (9073/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((9073/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (22177/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((22177/31250):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨26, false, (229031/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,6)) ≤ (((229031/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (9473/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((9473/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (47573/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((47573/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (6961/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((6961/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (143697/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((143697/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨27, true, (31787/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((31787/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (342987/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((342987/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (42443/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((42443/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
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
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (366109/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((366109/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (88943/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((88943/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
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
  · have he := p.projected_bounds.overlap_rational.2.2.1
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation37.terms (by
      have hSpread := p.quad_spread (i := 0) (j := 1) (k := 4) (l := 5) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 0) (b := 2)
          (c := 4) (d := 5) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 0) (b := 2) (c := 4) (d := 5) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 0) (b := 2) (c := 4) (d := 5) (r := 7) hs (by decide +kernel))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (2,5,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (2,5,7)) (sg := false) hs (by decide +kernel)))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (0,4,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (0,4,7)) (sg := true) hs (by decide +kernel)))
      have hu := p.spread_area_ceilings.1
      have hS := hSpread.2 (by
        norm_num [quadArea,octagonXY,sarea] at hu ⊢
        nlinarith only [hu])
      have hg := le_abs_self (sarea (W 5) (W 6) (W 7)-sarea (W 2) (W 6) (W 7))
      norm_num [CoordinateRelation37.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation37.terms) hs (by decide +kernel) hr
    unfold factor37
    norm_num [CoordinateRelation37.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] false (by decide +kernel)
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
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, false, (249/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,1,9)) ≤ (((249/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨26, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,6)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((200603/1000000),(4357/15625)), ((226981/500000),(515541/1000000)), ((72431/100000),(165427/200000)), ((311083/500000),(383933/500000)), ((559807/1000000),(705237/1000000)), ((388713/500000),(834893/1000000)), ((175591/1000000),(219679/1000000)), ((149371/500000),(18507/50000)), ((175349/250000),(207221/250000)), ((117857/200000),(704629/1000000)), ((927957/1000000),1), ((1839/8000),(344001/1000000)), ((141969/1000000),(287399/1000000)), ((477051/500000),1)]

def box0 : Box := [((31/251),(179921/500000)), ((394927/1000000),(31657/55000)), ((92451/200000),(220/251)), ((54737/100000),(220/251)), ((23343/55000),(220/251)), ((320079/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(45263/100000)), ((31/251),(31657/55000)), ((621313/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(179921/500000)⟩, ⟨0,1,true,(394927/1000000)⟩, ⟨0,5,true,(320079/500000)⟩, ⟨1,3,true,(214443/500000)⟩, ⟨2,2,true,(92451/200000)⟩, ⟨3,3,true,(54737/100000)⟩, ⟨3,11,false,(45263/100000)⟩, ⟨4,13,true,(621313/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(173763/500000)), ((394927/1000000),(31657/55000)), ((75049/125000),(863911/1000000)), ((54737/100000),(220/251)), ((23343/55000),(800023/1000000)), ((326237/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((397271/500000),1), ((193119/1000000),(45263/100000)), ((31/251),(31657/55000)), ((621313/1000000),1)]
def cutGroup1 : List Cut := [⟨5,0,false,(173763/500000)⟩, ⟨5,5,true,(326237/500000)⟩, ⟨6,2,true,(75049/125000)⟩, ⟨6,11,true,(193119/1000000)⟩, ⟨7,10,true,(342829/500000)⟩, ⟨8,2,false,(863911/1000000)⟩, ⟨8,10,true,(397271/500000)⟩, ⟨9,4,false,(800023/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(173763/500000)), ((394927/1000000),(31657/55000)), ((75049/125000),(863911/1000000)), ((54737/100000),(220/251)), ((23343/55000),(383933/500000)), ((326237/500000),(855671/1000000)), ((31/251),(651927/1000000)), ((201989/1000000),(818777/1000000)), ((31/251),(220/251)), ((31/251),(220/251)), ((397271/500000),1), ((193119/1000000),(45263/100000)), ((31/251),(500261/1000000)), ((414743/500000),1)]
def cutGroup2 : List Cut := [⟨10,4,false,(383933/500000)⟩, ⟨11,13,true,(342489/500000)⟩, ⟨12,5,false,(855671/1000000)⟩, ⟨12,12,false,(500261/1000000)⟩, ⟨12,13,true,(414743/500000)⟩, ⟨13,7,false,(818777/1000000)⟩, ⟨14,7,true,(201989/1000000)⟩, ⟨15,6,false,(651927/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(173763/500000)), ((394927/1000000),(31657/55000)), ((75049/125000),(863911/1000000)), ((54737/100000),(220/251)), ((23343/55000),(383933/500000)), ((326237/500000),(855671/1000000)), ((76059/500000),(492043/1000000)), ((45419/200000),(538671/1000000)), ((93691/200000),(220/251)), ((394641/1000000),(780923/1000000)), ((397271/500000),1), ((193119/1000000),(45263/100000)), ((31/251),(500261/1000000)), ((414743/500000),1)]
def cutGroup3 : List Cut := [⟨16,6,true,(76059/500000)⟩, ⟨17,6,false,(492043/1000000)⟩, ⟨17,7,false,(538671/1000000)⟩, ⟨18,9,true,(370573/1000000)⟩, ⟨19,8,true,(93691/200000)⟩, ⟨20,9,true,(394641/1000000)⟩, ⟨21,9,false,(780923/1000000)⟩, ⟨22,7,true,(45419/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(173763/500000)), ((394927/1000000),(31657/55000)), ((75049/125000),(863911/1000000)), ((54737/100000),(855671/1000000)), ((23343/55000),(383933/500000)), ((326237/500000),(855671/1000000)), ((76059/500000),(39267/125000)), ((45419/200000),(210347/500000)), ((555969/1000000),(220/251)), ((25899/50000),(780923/1000000)), ((397271/500000),1), ((193119/1000000),(45263/100000)), ((31/251),(500261/1000000)), ((414743/500000),1)]
def cutGroup4 : List Cut := [⟨23,6,false,(39267/125000)⟩, ⟨23,7,false,(233977/500000)⟩, ⟨24,8,true,(555969/1000000)⟩, ⟨25,9,true,(418719/1000000)⟩, ⟨26,9,true,(452161/1000000)⟩, ⟨27,7,false,(210347/500000)⟩, ⟨28,9,true,(25899/50000)⟩, ⟨29,3,false,(855671/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((198301/1000000),(173763/500000)), ((394927/1000000),(31657/55000)), ((165633/250000),(26829/31250)), ((54737/100000),(383933/500000)), ((54737/100000),(383933/500000)), ((326237/500000),(855671/1000000)), ((76059/500000),(39267/125000)), ((45419/200000),(210347/500000)), ((555969/1000000),(220/251)), ((25899/50000),(780923/1000000)), ((397271/500000),1), ((198301/1000000),(45263/100000)), ((4421/31250),(500261/1000000)), ((414743/500000),1)]
def cutGroup5 : List Cut := [⟨30,0,true,(198301/1000000)⟩, ⟨30,2,true,(165633/250000)⟩, ⟨31,11,true,(198301/1000000)⟩, ⟨32,2,false,(26829/31250)⟩, ⟨33,12,true,(4421/31250)⟩, ⟨34,4,true,(478927/1000000)⟩, ⟨35,3,false,(383933/500000)⟩, ⟨35,4,true,(54737/100000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((200603/1000000),(4357/15625)), ((226981/500000),(515541/1000000)), ((165633/250000),(26829/31250)), ((614801/1000000),(383933/500000)), ((54737/100000),(1919/2500)), ((388713/500000),(855671/1000000)), ((76059/500000),(39267/125000)), ((45419/200000),(210347/500000)), ((555969/1000000),(863003/1000000)), ((25899/50000),(780923/1000000)), ((397271/500000),1), ((198301/1000000),(45263/100000)), ((4421/31250),(500261/1000000)), ((414743/500000),1)]
def cutGroup6 : List Cut := [⟨36,1,false,(515541/1000000)⟩, ⟨36,3,true,(614801/1000000)⟩, ⟨37,8,false,(863003/1000000)⟩, ⟨38,4,false,(1919/2500)⟩, ⟨39,0,true,(200603/1000000)⟩, ⟨0,0,false,(4357/15625)⟩, ⟨0,1,true,(226981/500000)⟩, ⟨0,5,true,(388713/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((200603/1000000),(4357/15625)), ((226981/500000),(515541/1000000)), ((72431/100000),(165427/200000)), ((311083/500000),(383933/500000)), ((54737/100000),(1919/2500)), ((388713/500000),(855671/1000000)), ((76059/500000),(39267/125000)), ((45419/200000),(210347/500000)), ((555969/1000000),(863003/1000000)), ((25899/50000),(780923/1000000)), ((99639/125000),1), ((1839/8000),(344001/1000000)), ((141969/1000000),(499421/1000000)), ((414743/500000),1)]
def cutGroup7 : List Cut := [⟨3,3,true,(311083/500000)⟩, ⟨3,11,false,(344001/1000000)⟩, ⟨40,12,true,(141969/1000000)⟩, ⟨41,12,false,(499421/1000000)⟩, ⟨6,2,true,(72431/100000)⟩, ⟨6,11,true,(1839/8000)⟩, ⟨7,10,true,(99639/125000)⟩, ⟨8,2,false,(165427/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((200603/1000000),(4357/15625)), ((226981/500000),(515541/1000000)), ((72431/100000),(165427/200000)), ((311083/500000),(383933/500000)), ((559807/1000000),(705237/1000000)), ((388713/500000),(834893/1000000)), ((175591/1000000),(39267/125000)), ((129381/500000),(210347/500000)), ((555969/1000000),(863003/1000000)), ((25899/50000),(780923/1000000)), ((927957/1000000),1), ((1839/8000),(344001/1000000)), ((141969/1000000),(287399/1000000)), ((477051/500000),1)]
def cutGroup8 : List Cut := [⟨8,10,true,(927957/1000000)⟩, ⟨9,4,false,(705237/1000000)⟩, ⟨12,4,true,(559807/1000000)⟩, ⟨12,5,false,(834893/1000000)⟩, ⟨12,12,false,(287399/1000000)⟩, ⟨12,13,true,(477051/500000)⟩, ⟨42,7,true,(129381/500000)⟩, ⟨16,6,true,(175591/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((200603/1000000),(4357/15625)), ((226981/500000),(515541/1000000)), ((72431/100000),(165427/200000)), ((311083/500000),(383933/500000)), ((559807/1000000),(705237/1000000)), ((388713/500000),(834893/1000000)), ((175591/1000000),(219679/1000000)), ((149371/500000),(18507/50000)), ((555969/1000000),(207221/250000)), ((130623/250000),(704629/1000000)), ((927957/1000000),1), ((1839/8000),(344001/1000000)), ((141969/1000000),(287399/1000000)), ((477051/500000),1)]
def cutGroup9 : List Cut := [⟨43,8,false,(207221/250000)⟩, ⟨44,7,false,(197629/500000)⟩, ⟨44,9,true,(260949/500000)⟩, ⟨45,9,true,(130623/250000)⟩, ⟨21,9,false,(704629/1000000)⟩, ⟨22,7,true,(149371/500000)⟩, ⟨23,6,false,(219679/1000000)⟩, ⟨23,7,false,(18507/50000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨24,8,true,(175349/250000)⟩, ⟨26,9,true,(117857/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) :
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
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor27.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor27 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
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
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  exact coordinate_false p hs hstate51

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rppmpm
