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

/-! The scalar contradiction of the AB/EF route rppmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rppmpp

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

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (0,8,7) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (6,5,8) false, Bracket.fact (6,5,3) false, Bracket.fact (6,5,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,2,8) true, Bracket.fact (4,6,1) false, Bracket.fact (7,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (2,6,8) false, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) true, Bracket.fact (3,5,7) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) true :: Bracket.fact (3,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (6,5,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (2,6,8) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 5, .central false, .hull 2, false, false⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨7, .hull 4, .central false, .hull 2, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central false, .hull 4, .hull 6, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,2) false) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,5,8) false) :: (Bracket.fact (6,5,3) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨2, .central false, .hull 3, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .hull 4, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central false, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
  let tb17 := (Bracket.fact (7,9,4) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (0,4,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb19 := (Bracket.fact (0,4,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb20 := (Bracket.fact (2,5,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (0,8,7) true) := by
    apply Bracket.fact_intro (0,8,7) true
    exact p.entry_cap_outside (k := 0) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb21 := (Bracket.fact (0,8,7) true) :: tb20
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

def seeds : List Endpoint := [⟨158, false, (2908323117/3465055000)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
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
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [[(-1,[23, 125]), (1,[25, 123]), (-1,[12, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,1,6⟩
def clause : Clause := [[(-1,[24, 126]), (1,[12, 246]), (-1,[26, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,5,1,7⟩
def clause : Clause := [[(1,[25, 127]), (-1,[12, 257]), (-1,[27, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,1,6⟩
def clause : Clause := [[(1,[35, 156]), (-1,[15, 356]), (-1,[56, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 1 0 3 4 6
def clause : Clause := [[(-1,[34, 126]), (1,[346, 12]), (-1,[46, 123]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 1 0 3 5 8
def clause : Clause := [[(1,[35, 128]), (-1,[358, 12]), (-1,[58, 123]), (-1,[38, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 1 0 3 6 7
def clause : Clause := [[(-1,[36, 127]), (1,[367, 12]), (-1,[67, 123]), (-1,[37, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(-1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 7 0 3 5 1
def clause : Clause := [[(1,[35, 127]), (-1,[135, 27]), (-1,[15, 237]), (-1,[13, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [[(-1,[23, 156]), (-1,[235, 16]), (-1,[35, 126]), (1,[25, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 7 8 0 2 3 5
def clause : Clause := [[(-1,[23, 578]), (-1,[235, 78]), (1,[35, 278]), (-1,[25, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[(0,5,1)]),(-1,[(0,2,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := earSupportTerms (1,5,4,6,0) false (1399489/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨0,2,4,1,6⟩
def clause : Clause := [[(1,[24, 16]), (-1,[12, 46]), (-1,[26, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨5,3,1,6,7⟩
def clause : Clause := [[(-1,[135, 567]), (1,[356, 157]), (-1,[357, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 0 5 2 3 1 8
def clause : Clause := [[(-1,[123, 58]), (-1,[138, 25]), (1,[128, 35]), (-1,[238, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 0 8 3 4 5 6
def clause : Clause := [[(-1,[345, 68]), (-1,[456, 38]), (-1,[356, 48]), (1,[346, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 2 3 0 4 5 8
def clause : Clause := [[(-1,[45, 238]), (1,[458, 23]), (1,[58, 234]), (-1,[48, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 2 6 0 3 4 1
def clause : Clause := [[(-1,[34, 126]), (-1,[134, 26]), (-1,[14, 236]), (1,[13, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 2 6 0 3 1 7
def clause : Clause := [[(1,[13, 267]), (-1,[137, 26]), (-1,[17, 236]), (-1,[37, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (1,[247, 35]), (-1,[47, 235]), (-1,[27, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 1 6 0 2 5 8
def clause : Clause := [[(1,[25, 168]), (-1,[258, 16]), (-1,[58, 126]), (-1,[28, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [[(1,[23]), (1,[35]), (-1,[25]), (-1,[235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [[(1,[23]), (1,[13]), (-1,[12]), (-1,[123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [[(1,[12]), (-1,[16]), (-1,[26]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [[(-1,[26]), (-1,[67]), (1,[27]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨0,4,1,6,8⟩
def clause : Clause := [[(-1,[14, 68]), (-1,[46, 18]), (1,[48, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 3 5 0 2 1 8
def clause : Clause := [[(-1,[12, 358]), (1,[128, 35]), (-1,[18, 235]), (-1,[28, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,4,5,8)
def clause : Clause := [[(-1,[45]), (1,[58]), (-1,[48]), (1,[458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [[(1,[56, 78]), (-1,[57, 68]), (-1,[58, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(-1,[36, 567]), (1,[56, 367]), (-1,[67, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.supportPent (0,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 0 4 2 1 6 8
def clause : Clause := [[(-1,[126, 48]), (1,[168, 24]), (-1,[268, 14]), (-1,[128, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 4 8 0 2 3 5
def clause : Clause := [[(1,[23, 458]), (-1,[235, 48]), (1,[35, 248]), (-1,[25, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C34.terms (by simpa [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.1) (by decide +kernel),
    signed_clause hs C35.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C36.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C37.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval]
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
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    signed_clause hs C66.terms (by simpa [C66.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [11, 57, 33], ⟨16, false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [61, 48, 59, 55, 10], ⟨25, true, (153241/500000)⟩⟩, ⟨.polynomial 1, [62, 49, 60, 56, 14], ⟨13, true, (9161/31250)⟩⟩, ⟨.polynomial 2, [57, 46, 0, 48, 11], ⟨15, true, (109379/1000000)⟩⟩, ⟨.polynomial 3, [55, 45, 54, 50, 10], ⟨56, true, (120173/1000000)⟩⟩, ⟨.polynomial 4, [65, 40, 63, 44, 17], ⟨123, true, (9167/62500)⟩⟩, ⟨.polynomial 5, [65, 39, 63, 42, 17], ⟨246, true, (75469/500000)⟩⟩, ⟨.polynomial 6, [65, 41, 63, 42, 19], ⟨127, true, (8699/62500)⟩⟩]
def state0 : List Endpoint := [⟨127, true, (8699/62500)⟩, ⟨246, true, (75469/500000)⟩, ⟨123, true, (9167/62500)⟩, ⟨56, true, (120173/1000000)⟩, ⟨15, true, (109379/1000000)⟩, ⟨13, true, (9161/31250)⟩, ⟨25, true, (153241/500000)⟩, ⟨16, false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [68, 34, 62, 45, 11], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 8, [7, 36, 63, 43, 12], ⟨57, true, (123567/1000000)⟩⟩, ⟨.polynomial 9, [6, 38, 5, 39, 20], ⟨156, true, (93007/1000000)⟩⟩, ⟨.polynomial 10, [2, 32, 57, 41, 17], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 11, [51, 61, 39, 71, 46, 67, 19], ⟨237, true, (112813/1000000)⟩⟩, ⟨.polynomial 12, [68, 46, 63, 7, 66, 49, 24], ⟨346, true, (182411/1000000)⟩⟩, ⟨.polynomial 13, [2, 72, 60, 8, 5, 49, 24], ⟨128, true, (87549/500000)⟩⟩, ⟨.polynomial 14, [68, 7, 57, 9, 67, 48, 26], ⟨367, true, (60603/500000)⟩⟩]
def state1 : List Endpoint := [⟨367, true, (60603/500000)⟩, ⟨128, true, (87549/500000)⟩, ⟨346, true, (182411/1000000)⟩, ⟨237, true, (112813/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨156, true, (93007/1000000)⟩, ⟨57, true, (123567/1000000)⟩, ⟨38, true, (243/2500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [66, 1, 57, 52, 64, 49, 27], ⟨468, true, (188511/1000000)⟩⟩, ⟨.polynomial 16, [59, 2, 57, 50, 58, 9, 28], ⟨678, true, (63653/500000)⟩⟩, ⟨.polynomial 17, [72, 51, 47, 75, 14, 56, 27], ⟨256, true, (17301/100000)⟩⟩, ⟨.polynomial 18, [7, 76, 65, 57, 10, 0, 29], ⟨268, true, (103191/1000000)⟩⟩, ⟨.polynomial 19, [49, 76, 16, 7, 17, 54, 30], ⟨127, true, (4507/25000)⟩⟩, ⟨.polynomial 20, [81, 10, 60, 65, 75, 54, 33], ⟨136, true, (143679/1000000)⟩⟩, ⟨.polynomial 21, [82, 36, 61, 62, 20, 45, 32], ⟨278, true, (32799/250000)⟩⟩, ⟨.polynomial 22, [80, 73, 16], ⟨24, true, (168469/500000)⟩⟩]
def state2 : List Endpoint := [⟨24, true, (168469/500000)⟩, ⟨278, true, (32799/250000)⟩, ⟨136, true, (143679/1000000)⟩, ⟨127, true, (4507/25000)⟩, ⟨268, true, (103191/1000000)⟩, ⟨256, true, (17301/100000)⟩, ⟨678, true, (63653/500000)⟩, ⟨468, true, (188511/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [81, 19, 5], ⟨25, true, (386183/1000000)⟩⟩, ⟨.polynomial 24, [78, 75, 11], ⟨34, true, (368411/1000000)⟩⟩, ⟨.polynomial 25, [79, 70, 4], ⟨13, true, (329679/1000000)⟩⟩, ⟨.polynomial 26, [80, 69, 11], ⟨37, true, (153603/500000)⟩⟩, ⟨.polynomial 27, [77, 18, 50], ⟨45, true, (309567/1000000)⟩⟩, ⟨.polynomial 28, [79, 70, 12], ⟨48, true, (374511/1000000)⟩⟩, ⟨.polynomial 29, [72, 71, 12], ⟨78, true, (156653/500000)⟩⟩, ⟨.polynomial 30, [18, 65, 58], ⟨235, true, (298813/1000000)⟩⟩]
def state3 : List Endpoint := [⟨235, true, (298813/1000000)⟩, ⟨78, true, (156653/500000)⟩, ⟨48, true, (374511/1000000)⟩, ⟨45, true, (309567/1000000)⟩, ⟨37, true, (153603/500000)⟩, ⟨13, true, (329679/1000000)⟩, ⟨34, true, (368411/1000000)⟩, ⟨25, true, (386183/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [66, 9, 46], ⟨258, true, (79299/250000)⟩⟩, ⟨.polynomial 32, [3, 46], ⟨248, true, (30477/250000)⟩⟩, ⟨.polynomial 33, [2, 36], ⟨234, true, (97267/1000000)⟩⟩, ⟨.polynomial 34, [93], ⟨15, true, (279/1000)⟩⟩, ⟨.polynomial 35, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 36, [], ⟨458, false, (249/1000)⟩⟩, ⟨.polynomial 37, [], ⟨19, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [50, 72, 83, 96, 15, 75], ⟨246, true, (163371/1000000)⟩⟩]
def state4 : List Endpoint := [⟨246, true, (163371/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨234, true, (97267/1000000)⟩, ⟨248, true, (30477/250000)⟩, ⟨258, true, (79299/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨246, true, (163371/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨234, true, (97267/1000000)⟩, ⟨248, true, (30477/250000)⟩, ⟨258, true, (79299/250000)⟩, ⟨235, true, (298813/1000000)⟩, ⟨78, true, (156653/500000)⟩, ⟨48, true, (374511/1000000)⟩, ⟨45, true, (309567/1000000)⟩, ⟨37, true, (153603/500000)⟩, ⟨13, true, (329679/1000000)⟩, ⟨34, true, (368411/1000000)⟩, ⟨25, true, (386183/1000000)⟩, ⟨127, true, (4507/25000)⟩, ⟨268, true, (103191/1000000)⟩, ⟨256, true, (17301/100000)⟩, ⟨237, true, (112813/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨57, true, (123567/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨56, true, (120173/1000000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 27, 28, 30, 31, 35, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 67, 69, 70, 71, 72, 73, 74, 77, 81, 82, 84, 86, 89, 90, 93, 94, 97, 98, 100] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [35, 54, 59, 65, 14, 5, 52], ⟨346, true, (14103/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [36, 55, 60, 66, 65, 9, 51], ⟨356, true, (102641/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [37, 56, 61, 67, 14, 21, 50], ⟨367, true, (28643/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [38, 57, 62, 68, 24, 58, 43], ⟨567, true, (99559/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [38, 2, 27, 67, 14, 55, 49], ⟨468, true, (7027/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [39, 3, 28, 68, 65, 25], ⟨568, true, (169239/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [38, 52, 27, 67, 28, 57, 26], ⟨378, true, (47101/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [38, 2, 64, 69, 18, 67], ⟨56, true, (30987/250000)⟩⟩]
def state5 : List Endpoint := [⟨56, true, (30987/250000)⟩, ⟨378, true, (47101/500000)⟩, ⟨568, true, (169239/500000)⟩, ⟨468, true, (7027/31250)⟩, ⟨567, true, (99559/1000000)⟩, ⟨367, true, (28643/200000)⟩, ⟨356, true, (102641/250000)⟩, ⟨346, true, (14103/62500)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [39, 3, 65, 70, 42, 61, 28], ⟨356, false, (79083/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,5, true⟩, [40, 4, 66, 71, 41, 11], ⟨456, false, (550313/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [39, 4, 67, 2, 77, 18, 66], ⟨236, true, (114837/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [40, 49, 20, 32, 78, 19, 67], ⟨237, true, (20821/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [40, 61, 67, 0, 27, 76], ⟨57, true, (133411/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,1, true⟩, [41, 62, 68, 1, 79, 26, 17], ⟨17, true, (285259/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,6, true⟩, [40, 54, 62, 63, 3, 32, 68], ⟨267, true, (51903/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [5, 11, 57, 61, 21, 22, 32], ⟨278, true, (71371/500000)⟩⟩]
def state6 : List Endpoint := [⟨278, true, (71371/500000)⟩, ⟨267, true, (51903/500000)⟩, ⟨17, true, (285259/1000000)⟩, ⟨57, true, (133411/1000000)⟩, ⟨237, true, (20821/125000)⟩, ⟨236, true, (114837/1000000)⟩, ⟨456, false, (550313/1000000)⟩, ⟨356, false, (79083/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 38, [20, 40], ⟨156, true, (229677/1000000)⟩⟩, ⟨.polynomial 39, [82, 79, 17], ⟨24, true, (349371/1000000)⟩⟩, ⟨.polynomial 40, [83, 10, 36], ⟨25, true, (194979/500000)⟩⟩, ⟨.polynomial 41, [84, 77, 4], ⟨27, true, (144903/500000)⟩⟩, ⟨.polynomial 42, [83, 82, 19], ⟨34, true, (6432/15625)⟩⟩, ⟨.polynomial 43, [84, 79, 18], ⟨37, true, (65843/200000)⟩⟩, ⟨.polynomial 44, [83, 9, 68], ⟨45, true, (319411/1000000)⟩⟩, ⟨.polynomial 45, [84, 9, 67], ⟨14, true, (471259/1000000)⟩⟩]
def state7 : List Endpoint := [⟨14, true, (471259/1000000)⟩, ⟨45, true, (319411/1000000)⟩, ⟨37, true, (65843/200000)⟩, ⟨34, true, (6432/15625)⟩, ⟨27, true, (144903/500000)⟩, ⟨25, true, (194979/500000)⟩, ⟨24, true, (349371/1000000)⟩, ⟨156, true, (229677/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 46, [86, 81, 19], ⟨48, true, (25679/62500)⟩⟩, ⟨.polynomial 47, [13, 80, 74], ⟨235, true, (44071/125000)⟩⟩, ⟨.polynomial 48, [81, 10, 64], ⟨258, true, (164371/500000)⟩⟩, ⟨.polynomial 49, [73, 69, 23], ⟨456, true, (285559/1000000)⟩⟩, ⟨.polynomial 50, [95, 88, 9, 50, 62], ⟨28, true, (116881/1000000)⟩⟩, ⟨.polynomial 51, [95, 91, 94, 5, 66], ⟨16, true, (101121/1000000)⟩⟩, ⟨.polynomial 3, [7, 87, 92, 90, 61], ⟨56, true, (31291/250000)⟩⟩, ⟨.polynomial 52, [98, 81, 44, 5, 65], ⟨123, true, (35529/200000)⟩⟩]
def state8 : List Endpoint := [⟨123, true, (35529/200000)⟩, ⟨56, true, (31291/250000)⟩, ⟨16, true, (101121/1000000)⟩, ⟨28, true, (116881/1000000)⟩, ⟨456, true, (285559/1000000)⟩, ⟨258, true, (164371/500000)⟩, ⟨235, true, (44071/125000)⟩, ⟨48, true, (25679/62500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 7, [99, 52, 96, 88, 60], ⟨38, true, (97783/1000000)⟩⟩, ⟨.polynomial 8, [14, 82, 97, 88, 61], ⟨57, true, (133877/1000000)⟩⟩, ⟨.polynomial 53, [84, 30, 83, 17, 25], ⟨157, true, (2011/20000)⟩⟩, ⟨.polynomial 10, [2, 80, 95, 86, 66], ⟨358, true, (97791/1000000)⟩⟩, ⟨.polynomial 54, [4, 96, 83, 17, 92, 40, 70], ⟨128, true, (211637/1000000)⟩⟩, ⟨.polynomial 55, [90, 94, 9, 4, 35, 12, 66], ⟨346, true, (237417/1000000)⟩⟩, ⟨.polynomial 56, [15, 94, 13, 12, 40, 41, 67], ⟨234, true, (64211/500000)⟩⟩, ⟨.polynomial 14, [102, 55, 97, 7, 17, 93, 74], ⟨367, true, (73723/500000)⟩⟩]
def state9 : List Endpoint := [⟨367, true, (73723/500000)⟩, ⟨234, true, (64211/500000)⟩, ⟨346, true, (237417/1000000)⟩, ⟨128, true, (211637/1000000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨157, true, (2011/20000)⟩, ⟨57, true, (133877/1000000)⟩, ⟨38, true, (97783/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨367, true, (73723/500000)⟩, ⟨234, true, (64211/500000)⟩, ⟨346, true, (237417/1000000)⟩, ⟨128, true, (211637/1000000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨157, true, (2011/20000)⟩, ⟨57, true, (133877/1000000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨56, true, (31291/250000)⟩, ⟨16, true, (101121/1000000)⟩, ⟨28, true, (116881/1000000)⟩, ⟨258, true, (164371/500000)⟩, ⟨235, true, (44071/125000)⟩, ⟨48, true, (25679/62500)⟩, ⟨14, true, (471259/1000000)⟩, ⟨37, true, (65843/200000)⟩, ⟨34, true, (6432/15625)⟩, ⟨27, true, (144903/500000)⟩, ⟨25, true, (194979/500000)⟩, ⟨24, true, (349371/1000000)⟩, ⟨156, true, (229677/1000000)⟩, ⟨17, true, (285259/1000000)⟩, ⟨237, true, (20821/125000)⟩, ⟨236, true, (114837/1000000)⟩, ⟨378, true, (47101/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨78, true, (156653/500000)⟩, ⟨13, true, (329679/1000000)⟩, ⟨127, true, (4507/25000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 26, 28, 29, 33, 41, 42, 43, 44, 49, 53, 56, 64, 65, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 16, [62, 3, 29, 58, 61, 31, 41], ⟨678, true, (75663/500000)⟩⟩, ⟨.polynomial 57, [17, 59, 57, 69, 15, 24, 40], ⟨246, true, (199809/1000000)⟩⟩, ⟨.polynomial 17, [69, 60, 56, 70, 30, 25, 41], ⟨256, true, (206143/1000000)⟩⟩, ⟨.polynomial 58, [55, 71, 24, 26, 18, 61, 42], ⟨267, true, (109129/1000000)⟩⟩, ⟨.polynomial 19, [58, 21, 32, 26, 34, 63, 44], ⟨127, true, (228331/1000000)⟩⟩, ⟨.polynomial 59, [24, 58, 69, 17, 22, 62, 45], ⟨247, true, (23063/200000)⟩⟩, ⟨.polynomial 20, [76, 26, 18, 15, 73, 64, 48], ⟨136, true, (35233/200000)⟩⟩, ⟨.polynomial 60, [18, 16, 70, 65, 17, 27, 49], ⟨168, true, (90311/500000)⟩⟩]
def state10 : List Endpoint := [⟨168, true, (90311/500000)⟩, ⟨136, true, (35233/200000)⟩, ⟨247, true, (23063/200000)⟩, ⟨127, true, (228331/1000000)⟩, ⟨267, true, (109129/1000000)⟩, ⟨256, true, (206143/1000000)⟩, ⟨246, true, (199809/1000000)⟩, ⟨678, true, (75663/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 21, [78, 52, 20, 37, 26, 32, 48], ⟨278, true, (35561/200000)⟩⟩, ⟨.polynomial 61, [36, 27, 49], ⟨235, false, (735537/1000000)⟩⟩, ⟨.polynomial 62, [37, 79, 49], ⟨123, false, (62999/100000)⟩⟩, ⟨.polynomial 22, [79, 76, 9], ⟨24, true, (385809/1000000)⟩⟩, ⟨.polynomial 23, [80, 20, 9], ⟨25, true, (424307/1000000)⟩⟩, ⟨.polynomial 63, [81, 22, 71], ⟨12, true, (287121/1000000)⟩⟩, ⟨.polynomial 64, [82, 76, 10], ⟨27, true, (295129/1000000)⟩⟩, ⟨.polynomial 24, [81, 80, 17], ⟨34, true, (423417/1000000)⟩⟩]
def state11 : List Endpoint := [⟨34, true, (423417/1000000)⟩, ⟨27, true, (295129/1000000)⟩, ⟨12, true, (287121/1000000)⟩, ⟨25, true, (424307/1000000)⟩, ⟨24, true, (385809/1000000)⟩, ⟨123, false, (62999/100000)⟩, ⟨235, false, (735537/1000000)⟩, ⟨278, true, (35561/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 26, [82, 78, 16], ⟨37, true, (166723/500000)⟩⟩, ⟨.polynomial 27, [81, 23, 68], ⟨45, true, (319877/1000000)⟩⟩, ⟨.polynomial 65, [27, 79, 10], ⟨18, true, (374743/1000000)⟩⟩, ⟨.polynomial 29, [81, 80, 18], ⟨78, true, (168663/500000)⟩⟩, ⟨.polynomial 31, [79, 11, 64], ⟨258, true, (72761/200000)⟩⟩, ⟨.polynomial 66, [10], ⟨234, false, (62999/100000)⟩⟩, ⟨.polynomial 34, [8], ⟨15, true, (287121/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [66, 21, 88, 91, 9, 37], ⟨16, true, (12777/125000)⟩⟩]
def state12 : List Endpoint := [⟨16, true, (12777/125000)⟩, ⟨15, true, (287121/1000000)⟩, ⟨234, false, (62999/100000)⟩, ⟨258, true, (72761/200000)⟩, ⟨78, true, (168663/500000)⟩, ⟨18, true, (374743/1000000)⟩, ⟨45, true, (319877/1000000)⟩, ⟨37, true, (166723/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [65, 82, 0, 92, 9, 19], ⟨267, true, (112323/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [66, 83, 1, 93, 9, 26, 81], ⟨346, true, (63809/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [67, 84, 2, 94, 93, 38, 80], ⟨356, true, (441249/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [68, 85, 3, 95, 10, 49, 79], ⟨367, true, (32389/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [69, 86, 4, 96, 34, 87, 33], ⟨567, true, (103391/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [69, 2, 37, 95, 42, 84, 79], ⟨468, true, (12651/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [70, 3, 38, 96, 93, 34], ⟨568, true, (363341/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [69, 82, 37, 95, 38, 86, 35], ⟨378, true, (9429/100000)⟩⟩]
def state13 : List Endpoint := [⟨378, true, (9429/100000)⟩, ⟨568, true, (363341/1000000)⟩, ⟨468, true, (12651/50000)⟩, ⟨567, true, (103391/1000000)⟩, ⟨367, true, (32389/200000)⟩, ⟨356, true, (441249/1000000)⟩, ⟨346, true, (63809/250000)⟩, ⟨267, true, (112323/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨378, true, (9429/100000)⟩, ⟨568, true, (363341/1000000)⟩, ⟨468, true, (12651/50000)⟩, ⟨567, true, (103391/1000000)⟩, ⟨367, true, (32389/200000)⟩, ⟨356, true, (441249/1000000)⟩, ⟨346, true, (63809/250000)⟩, ⟨267, true, (112323/1000000)⟩, ⟨15, true, (287121/1000000)⟩, ⟨234, false, (62999/100000)⟩, ⟨258, true, (72761/200000)⟩, ⟨78, true, (168663/500000)⟩, ⟨18, true, (374743/1000000)⟩, ⟨45, true, (319877/1000000)⟩, ⟨12, true, (287121/1000000)⟩, ⟨25, true, (424307/1000000)⟩, ⟨24, true, (385809/1000000)⟩, ⟨235, false, (735537/1000000)⟩, ⟨168, true, (90311/500000)⟩, ⟨136, true, (35233/200000)⟩, ⟨247, true, (23063/200000)⟩, ⟨127, true, (228331/1000000)⟩, ⟨256, true, (206143/1000000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨57, true, (133877/1000000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨235, true, (44071/125000)⟩, ⟨14, true, (471259/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 18, 19, 20, 22, 24, 25, 26, 27, 29, 36, 38, 39, 44, 46, 57, 58, 59, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [36, 2, 59, 63, 13, 61], ⟨56, true, (125221/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [37, 3, 60, 64, 28, 13], ⟨16, true, (104487/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [38, 4, 61, 65, 40, 57, 25], ⟨356, false, (126531/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [37, 4, 62, 2, 70, 29, 61], ⟨236, true, (120541/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [38, 46, 15, 28, 71, 30, 62], ⟨237, true, (3014/15625)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [22, 56, 62, 0, 20, 70], ⟨57, true, (35349/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [39, 55, 63, 26, 20, 33, 14], ⟨17, true, (311939/1000000)⟩⟩, ⟨.polynomial 38, [15, 38], ⟨156, true, (118181/500000)⟩⟩]
def state14 : List Endpoint := [⟨156, true, (118181/500000)⟩, ⟨17, true, (311939/1000000)⟩, ⟨57, true, (35349/250000)⟩, ⟨237, true, (3014/15625)⟩, ⟨236, true, (120541/1000000)⟩, ⟨356, false, (126531/200000)⟩, ⟨16, true, (104487/1000000)⟩, ⟨56, true, (125221/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 40, [74, 7, 30], ⟨25, true, (106091/250000)⟩⟩, ⟨.polynomial 0, [75, 7, 65], ⟨12, true, (290487/1000000)⟩⟩, ⟨.polynomial 41, [76, 70, 17], ⟨27, true, (298323/1000000)⟩⟩, ⟨.polynomial 42, [75, 74, 17], ⟨34, true, (110309/250000)⟩⟩, ⟨.polynomial 67, [76, 10, 31], ⟨13, true, (93413/250000)⟩⟩, ⟨.polynomial 43, [77, 73, 17], ⟨37, true, (69589/200000)⟩⟩, ⟨.polynomial 44, [76, 8, 63], ⟨45, true, (81849/250000)⟩⟩, ⟨.polynomial 45, [77, 8, 62], ⟨14, true, (497939/1000000)⟩⟩]
def state15 : List Endpoint := [⟨14, true, (497939/1000000)⟩, ⟨45, true, (81849/250000)⟩, ⟨37, true, (69589/200000)⟩, ⟨13, true, (93413/250000)⟩, ⟨34, true, (110309/250000)⟩, ⟨27, true, (298323/1000000)⟩, ⟨12, true, (290487/1000000)⟩, ⟨25, true, (106091/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 46, [79, 75, 18], ⟨48, true, (21951/50000)⟩⟩, ⟨.polynomial 68, [15, 76, 35], ⟨18, true, (378109/1000000)⟩⟩, ⟨.polynomial 47, [13, 75, 69], ⟨235, true, (23681/62500)⟩⟩, ⟨.polynomial 49, [68, 64, 22], ⟨456, true, (289391/1000000)⟩⟩, ⟨.polynomial 50, [87, 81, 11, 45, 58], ⟨28, true, (120979/1000000)⟩⟩, ⟨.polynomial 3, [6, 80, 84, 82, 57], ⟨56, true, (2523/20000)⟩⟩, ⟨.polynomial 69, [6, 81, 85, 4, 58], ⟨16, true, (54099/500000)⟩⟩, ⟨.polynomial 52, [90, 75, 10, 4, 61], ⟨123, true, (206557/1000000)⟩⟩]
def state16 : List Endpoint := [⟨123, true, (206557/1000000)⟩, ⟨16, true, (54099/500000)⟩, ⟨56, true, (2523/20000)⟩, ⟨28, true, (120979/1000000)⟩, ⟨456, true, (289391/1000000)⟩, ⟨235, true, (23681/62500)⟩, ⟨18, true, (378109/1000000)⟩, ⟨48, true, (21951/50000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 7, [91, 47, 89, 82, 41], ⟨38, true, (6257/62500)⟩⟩, ⟨.polynomial 70, [1, 78, 83, 79, 34], ⟨138, true, (18629/200000)⟩⟩, ⟨.polynomial 8, [17, 77, 91, 83, 43], ⟨57, true, (141403/1000000)⟩⟩, ⟨.polynomial 53, [79, 30, 78, 19, 24], ⟨157, true, (20821/200000)⟩⟩, ⟨.polynomial 10, [3, 76, 89, 81, 64], ⟨358, true, (98079/1000000)⟩⟩, ⟨.polynomial 54, [5, 90, 3, 20, 87, 37, 67], ⟨128, true, (239111/1000000)⟩⟩, ⟨.polynomial 55, [85, 89, 10, 5, 35, 13, 64], ⟨346, true, (66793/250000)⟩⟩, ⟨.polynomial 56, [16, 89, 14, 12, 60, 61, 65], ⟨234, true, (76891/500000)⟩⟩]
def state17 : List Endpoint := [⟨234, true, (76891/500000)⟩, ⟨346, true, (66793/250000)⟩, ⟨128, true, (239111/1000000)⟩, ⟨358, true, (98079/1000000)⟩, ⟨157, true, (20821/200000)⟩, ⟨57, true, (141403/1000000)⟩, ⟨138, true, (18629/200000)⟩, ⟨38, true, (6257/62500)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 14, [96, 53, 92, 8, 18, 88, 71], ⟨367, true, (167979/1000000)⟩⟩, ⟨.polynomial 16, [93, 3, 44, 89, 92, 54, 72], ⟨678, true, (86343/500000)⟩⟩, ⟨.polynomial 57, [22, 90, 88, 100, 18, 30, 71], ⟨246, true, (53231/250000)⟩⟩, ⟨.polynomial 17, [100, 91, 87, 101, 43, 31, 72], ⟨256, true, (210037/1000000)⟩⟩, ⟨.polynomial 58, [86, 102, 29, 32, 22, 92, 73], ⟨267, true, (59553/500000)⟩⟩, ⟨.polynomial 19, [89, 26, 45, 32, 24, 94, 75], ⟨127, true, (247289/1000000)⟩⟩, ⟨.polynomial 59, [54, 89, 100, 19, 27, 93, 76], ⟨247, true, (4927/40000)⟩⟩, ⟨.polynomial 71, [29, 10, 21, 20, 18, 91, 77], ⟨128, true, (254537/1000000)⟩⟩]
def state18 : List Endpoint := [⟨128, true, (254537/1000000)⟩, ⟨247, true, (4927/40000)⟩, ⟨127, true, (247289/1000000)⟩, ⟨267, true, (59553/500000)⟩, ⟨256, true, (210037/1000000)⟩, ⟨246, true, (53231/250000)⟩, ⟨678, true, (86343/500000)⟩, ⟨367, true, (167979/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨128, true, (254537/1000000)⟩, ⟨247, true, (4927/40000)⟩, ⟨127, true, (247289/1000000)⟩, ⟨267, true, (59553/500000)⟩, ⟨256, true, (210037/1000000)⟩, ⟨246, true, (53231/250000)⟩, ⟨678, true, (86343/500000)⟩, ⟨367, true, (167979/1000000)⟩, ⟨234, true, (76891/500000)⟩, ⟨346, true, (66793/250000)⟩, ⟨358, true, (98079/1000000)⟩, ⟨157, true, (20821/200000)⟩, ⟨57, true, (141403/1000000)⟩, ⟨38, true, (6257/62500)⟩, ⟨16, true, (54099/500000)⟩, ⟨56, true, (2523/20000)⟩, ⟨28, true, (120979/1000000)⟩, ⟨235, true, (23681/62500)⟩, ⟨48, true, (21951/50000)⟩, ⟨14, true, (497939/1000000)⟩, ⟨25, true, (106091/250000)⟩, ⟨156, true, (118181/500000)⟩, ⟨237, true, (3014/15625)⟩, ⟨378, true, (9429/100000)⟩, ⟨258, true, (72761/200000)⟩, ⟨78, true, (168663/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 17, 18, 19, 21, 23, 24, 31, 32, 35, 40, 50, 51, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 20, [65, 21, 17, 14, 63, 54, 38], ⟨136, true, (18481/100000)⟩⟩, ⟨.polynomial 60, [25, 15, 60, 55, 17, 22, 39], ⟨168, true, (48007/250000)⟩⟩, ⟨.polynomial 21, [67, 42, 19, 27, 22, 25, 38], ⟨278, true, (10067/50000)⟩⟩, ⟨.polynomial 61, [31, 23, 39], ⟨235, false, (701131/1000000)⟩⟩, ⟨.polynomial 22, [68, 65, 9], ⟨24, true, (99731/250000)⟩⟩, ⟨.polynomial 23, [69, 20, 9], ⟨25, true, (429187/1000000)⟩⟩, ⟨.polynomial 63, [70, 20, 60], ⟨12, true, (147099/500000)⟩⟩, ⟨.polynomial 64, [71, 65, 10], ⟨27, true, (152553/500000)⟩⟩]
def state19 : List Endpoint := [⟨27, true, (152553/500000)⟩, ⟨12, true, (147099/500000)⟩, ⟨25, true, (429187/1000000)⟩, ⟨24, true, (99731/250000)⟩, ⟨235, false, (701131/1000000)⟩, ⟨278, true, (10067/50000)⟩, ⟨168, true, (48007/250000)⟩, ⟨136, true, (18481/100000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 24, [70, 69, 17], ⟨34, true, (113293/250000)⟩⟩, ⟨.polynomial 26, [71, 67, 16], ⟨37, true, (353979/1000000)⟩⟩, ⟨.polynomial 27, [70, 22, 57], ⟨45, true, (327403/1000000)⟩⟩, ⟨.polynomial 72, [29, 43, 38], ⟨45, false, (27459/40000)⟩⟩, ⟨.polynomial 65, [26, 69, 10], ⟨18, true, (196613/500000)⟩⟩, ⟨.polynomial 29, [71, 70, 19], ⟨78, true, (179343/500000)⟩⟩, ⟨.polynomial 31, [69, 11, 54], ⟨258, true, (19367/50000)⟩⟩, ⟨.polynomial 34, [8], ⟨15, true, (147099/500000)⟩⟩]
def state20 : List Endpoint := [⟨15, true, (147099/500000)⟩, ⟨258, true, (19367/50000)⟩, ⟨78, true, (179343/500000)⟩, ⟨18, true, (196613/500000)⟩, ⟨45, false, (27459/40000)⟩, ⟨45, true, (327403/1000000)⟩, ⟨37, true, (353979/1000000)⟩, ⟨34, true, (113293/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [53, 70, 30, 80, 7, 24, 68], ⟨346, true, (276097/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [54, 71, 31, 81, 80, 34, 67], ⟨356, true, (228139/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [55, 72, 32, 82, 8, 40, 66], ⟨367, true, (173939/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [56, 73, 33, 83, 31, 74, 30], ⟨567, true, (105769/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [56, 2, 35, 82, 38, 71, 66], ⟨468, true, (34141/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [57, 3, 36, 83, 80, 31], ⟨568, true, (11731/31250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [10, 69, 34, 82, 35, 73, 32], ⟨378, true, (94651/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [57, 2, 80, 84, 12, 82], ⟨56, true, (126151/1000000)⟩⟩]
def state21 : List Endpoint := [⟨56, true, (126151/1000000)⟩, ⟨378, true, (94651/1000000)⟩, ⟨568, true, (11731/31250)⟩, ⟨468, true, (34141/125000)⟩, ⟨567, true, (105769/1000000)⟩, ⟨367, true, (173939/1000000)⟩, ⟨356, true, (228139/500000)⟩, ⟨346, true, (276097/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [58, 3, 81, 85, 43, 11], ⟨16, true, (22013/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [59, 4, 82, 86, 61, 78, 35], ⟨356, false, (632619/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [58, 4, 83, 2, 91, 43, 82], ⟨236, true, (61667/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [59, 67, 13, 39, 92, 44, 83], ⟨237, true, (52499/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [24, 77, 83, 0, 22, 91], ⟨57, true, (74491/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [25, 78, 84, 1, 45, 42, 61], ⟨78, false, (614647/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [61, 77, 85, 31, 23, 49, 14], ⟨17, true, (160829/500000)⟩⟩, ⟨.polynomial 38, [15, 60], ⟨156, true, (60547/250000)⟩⟩]
def state22 : List Endpoint := [⟨156, true, (60547/250000)⟩, ⟨17, true, (160829/500000)⟩, ⟨78, false, (614647/1000000)⟩, ⟨57, true, (74491/500000)⟩, ⟨237, true, (52499/250000)⟩, ⟨236, true, (61667/500000)⟩, ⟨356, false, (632619/1000000)⟩, ⟨16, true, (22013/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 40, [96, 8, 36], ⟨25, true, (107297/250000)⟩⟩, ⟨.polynomial 0, [97, 8, 87], ⟨12, true, (59213/200000)⟩⟩, ⟨.polynomial 42, [96, 95, 17], ⟨34, true, (462097/1000000)⟩⟩, ⟨.polynomial 67, [97, 10, 34], ⟨13, true, (3103/8000)⟩⟩, ⟨.polynomial 43, [98, 94, 17], ⟨37, true, (359939/1000000)⟩⟩, ⟨.polynomial 44, [97, 8, 84], ⟨45, true, (167491/500000)⟩⟩, ⟨.polynomial 45, [98, 7, 83], ⟨14, true, (253829/500000)⟩⟩, ⟨.polynomial 46, [100, 96, 18], ⟨48, true, (57391/125000)⟩⟩]
def state23 : List Endpoint := [⟨48, true, (57391/125000)⟩, ⟨14, true, (253829/500000)⟩, ⟨45, true, (167491/500000)⟩, ⟨37, true, (359939/1000000)⟩, ⟨13, true, (3103/8000)⟩, ⟨34, true, (462097/1000000)⟩, ⟨12, true, (59213/200000)⟩, ⟨25, true, (107297/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨48, true, (57391/125000)⟩, ⟨14, true, (253829/500000)⟩, ⟨45, true, (167491/500000)⟩, ⟨37, true, (359939/1000000)⟩, ⟨13, true, (3103/8000)⟩, ⟨34, true, (462097/1000000)⟩, ⟨12, true, (59213/200000)⟩, ⟨25, true, (107297/250000)⟩, ⟨156, true, (60547/250000)⟩, ⟨17, true, (160829/500000)⟩, ⟨78, false, (614647/1000000)⟩, ⟨57, true, (74491/500000)⟩, ⟨237, true, (52499/250000)⟩, ⟨236, true, (61667/500000)⟩, ⟨356, false, (632619/1000000)⟩, ⟨16, true, (22013/200000)⟩, ⟨378, true, (94651/1000000)⟩, ⟨567, true, (105769/1000000)⟩, ⟨356, true, (228139/500000)⟩, ⟨15, true, (147099/500000)⟩, ⟨258, true, (19367/50000)⟩, ⟨78, true, (179343/500000)⟩, ⟨27, true, (152553/500000)⟩, ⟨24, true, (99731/250000)⟩, ⟨235, false, (701131/1000000)⟩, ⟨168, true, (48007/250000)⟩, ⟨128, true, (254537/1000000)⟩, ⟨127, true, (247289/1000000)⟩, ⟨358, true, (98079/1000000)⟩, ⟨38, true, (6257/62500)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 22, 24, 25, 26, 32, 35, 36, 38, 40, 42, 50, 53, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 68, [15, 61, 25], ⟨18, true, (395093/1000000)⟩⟩, ⟨.polynomial 47, [13, 60, 54], ⟨235, true, (98999/250000)⟩⟩, ⟨.polynomial 49, [53, 49, 19], ⟨456, true, (291769/1000000)⟩⟩, ⟨.polynomial 50, [72, 66, 10, 32, 43], ⟨28, true, (122657/1000000)⟩⟩, ⟨.polynomial 69, [5, 65, 69, 3, 42], ⟨16, true, (13937/125000)⟩⟩, ⟨.polynomial 73, [16, 66, 68, 67, 15], ⟨56, true, (31887/250000)⟩⟩, ⟨.polynomial 52, [75, 60, 10, 4, 46], ⟨123, true, (13767/62500)⟩⟩, ⟨.polynomial 7, [76, 35, 74, 67, 31], ⟨38, true, (105063/1000000)⟩⟩]
def state24 : List Endpoint := [⟨38, true, (105063/1000000)⟩, ⟨123, true, (13767/62500)⟩, ⟨56, true, (31887/250000)⟩, ⟨16, true, (13937/125000)⟩, ⟨28, true, (122657/1000000)⟩, ⟨456, true, (291769/1000000)⟩, ⟨235, true, (98999/250000)⟩, ⟨18, true, (395093/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 53, [62, 25, 61, 16, 22], ⟨157, true, (53281/500000)⟩⟩, ⟨.polynomial 10, [1, 59, 72, 64, 47], ⟨358, true, (9869/100000)⟩⟩, ⟨.polynomial 55, [67, 71, 7, 2, 28, 10, 46], ⟨346, true, (287087/1000000)⟩⟩, ⟨.polynomial 56, [13, 71, 11, 9, 42, 43, 47], ⟨234, true, (172237/1000000)⟩⟩, ⟨.polynomial 14, [78, 39, 74, 5, 15, 70, 53], ⟨367, true, (44391/250000)⟩⟩, ⟨.polynomial 16, [75, 39, 34, 71, 74, 40, 54], ⟨678, true, (23081/125000)⟩⟩, ⟨.polynomial 57, [19, 72, 70, 82, 15, 27, 53], ⟨246, true, (219787/1000000)⟩⟩, ⟨.polynomial 17, [82, 73, 69, 83, 34, 28, 54], ⟨256, true, (8503/40000)⟩⟩]
def state25 : List Endpoint := [⟨256, true, (8503/40000)⟩, ⟨246, true, (219787/1000000)⟩, ⟨678, true, (23081/125000)⟩, ⟨367, true, (44391/250000)⟩, ⟨234, true, (172237/1000000)⟩, ⟨346, true, (287087/1000000)⟩, ⟨358, true, (9869/100000)⟩, ⟨157, true, (53281/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 58, [68, 84, 25, 29, 19, 74, 55], ⟨267, true, (123933/1000000)⟩⟩, ⟨.polynomial 19, [71, 39, 36, 29, 21, 76, 57], ⟨127, true, (12969/50000)⟩⟩, ⟨.polynomial 59, [41, 71, 82, 16, 40, 75, 58], ⟨247, true, (15917/125000)⟩⟩, ⟨.polynomial 71, [25, 9, 18, 17, 15, 73, 59], ⟨128, true, (27123/100000)⟩⟩, ⟨.polynomial 20, [89, 28, 18, 15, 87, 78, 62], ⟨136, true, (19017/100000)⟩⟩, ⟨.polynomial 60, [41, 16, 84, 79, 17, 29, 63], ⟨168, true, (199181/1000000)⟩⟩, ⟨.polynomial 21, [91, 66, 20, 43, 29, 38, 62], ⟨278, true, (218267/1000000)⟩⟩, ⟨.polynomial 61, [55, 30, 63], ⟨235, false, (696307/1000000)⟩⟩]
def state26 : List Endpoint := [⟨235, false, (696307/1000000)⟩, ⟨278, true, (218267/1000000)⟩, ⟨168, true, (199181/1000000)⟩, ⟨136, true, (19017/100000)⟩, ⟨128, true, (27123/100000)⟩, ⟨247, true, (15917/125000)⟩, ⟨127, true, (12969/50000)⟩, ⟨267, true, (123933/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 22, [92, 89, 9], ⟨24, true, (405787/1000000)⟩⟩, ⟨.polynomial 23, [93, 19, 9], ⟨25, true, (433123/1000000)⟩⟩, ⟨.polynomial 63, [94, 21, 84], ⟨12, true, (37187/125000)⟩⟩, ⟨.polynomial 64, [95, 89, 10], ⟨27, true, (309933/1000000)⟩⟩, ⟨.polynomial 24, [94, 93, 17], ⟨34, true, (473087/1000000)⟩⟩, ⟨.polynomial 26, [95, 91, 16], ⟨37, true, (90891/250000)⟩⟩, ⟨.polynomial 72, [30, 66, 61], ⟨45, false, (666367/1000000)⟩⟩, ⟨.polynomial 65, [26, 92, 9], ⟨18, true, (403677/1000000)⟩⟩]
def state27 : List Endpoint := [⟨18, true, (403677/1000000)⟩, ⟨45, false, (666367/1000000)⟩, ⟨37, true, (90891/250000)⟩, ⟨34, true, (473087/1000000)⟩, ⟨27, true, (309933/1000000)⟩, ⟨12, true, (37187/125000)⟩, ⟨25, true, (433123/1000000)⟩, ⟨24, true, (405787/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨18, true, (403677/1000000)⟩, ⟨45, false, (666367/1000000)⟩, ⟨37, true, (90891/250000)⟩, ⟨34, true, (473087/1000000)⟩, ⟨27, true, (309933/1000000)⟩, ⟨12, true, (37187/125000)⟩, ⟨25, true, (433123/1000000)⟩, ⟨24, true, (405787/1000000)⟩, ⟨235, false, (696307/1000000)⟩, ⟨278, true, (218267/1000000)⟩, ⟨168, true, (199181/1000000)⟩, ⟨136, true, (19017/100000)⟩, ⟨128, true, (27123/100000)⟩, ⟨247, true, (15917/125000)⟩, ⟨127, true, (12969/50000)⟩, ⟨678, true, (23081/125000)⟩, ⟨234, true, (172237/1000000)⟩, ⟨358, true, (9869/100000)⟩, ⟨157, true, (53281/500000)⟩, ⟨38, true, (105063/1000000)⟩, ⟨56, true, (31887/250000)⟩, ⟨16, true, (13937/125000)⟩, ⟨235, true, (98999/250000)⟩, ⟨48, true, (57391/125000)⟩, ⟨14, true, (253829/500000)⟩, ⟨78, false, (614647/1000000)⟩, ⟨57, true, (74491/500000)⟩, ⟨237, true, (52499/250000)⟩, ⟨567, true, (105769/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 20, 22, 23, 24, 26, 27, 30, 32, 33, 42, 43, 44, 49, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 29, [61, 60, 15], ⟨78, true, (46331/125000)⟩⟩, ⟨.polynomial 31, [59, 10, 44], ⟨258, true, (404267/1000000)⟩⟩, ⟨.polynomial 74, [30, 45, 17], ⟨568, true, (383417/1000000)⟩⟩, ⟨.polynomial 75, [7, 28], ⟨28, true, (30929/250000)⟩⟩, ⟨.polynomial 34, [9], ⟨15, true, (37187/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [45, 62, 26, 72, 8, 21, 60], ⟨346, true, (145453/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [46, 63, 27, 73, 72, 28, 59], ⟨356, true, (11651/25000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [47, 64, 28, 74, 9, 34, 58], ⟨367, true, (36231/200000)⟩⟩]
def state28 : List Endpoint := [⟨367, true, (36231/200000)⟩, ⟨356, true, (11651/25000)⟩, ⟨346, true, (145453/500000)⟩, ⟨15, true, (37187/125000)⟩, ⟨28, true, (30929/250000)⟩, ⟨568, true, (383417/1000000)⟩, ⟨258, true, (404267/1000000)⟩, ⟨78, true, (46331/125000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [48, 65, 29, 75, 34, 66, 26], ⟨567, true, (53961/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [48, 2, 29, 74, 32, 63, 58], ⟨468, true, (287673/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [11, 60, 36, 73, 29, 64, 27], ⟨378, true, (95477/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [48, 1, 71, 75, 35, 11], ⟨16, true, (112557/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [49, 2, 72, 76, 51, 68, 29], ⟨356, false, (19767/31250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [48, 10, 73, 33, 81, 35, 72], ⟨236, true, (125149/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [49, 57, 13, 40, 82, 36, 73], ⟨237, true, (221129/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [23, 67, 73, 0, 21, 81], ⟨57, true, (7527/50000)⟩⟩]
def state29 : List Endpoint := [⟨57, true, (7527/50000)⟩, ⟨237, true, (221129/1000000)⟩, ⟨236, true, (125149/1000000)⟩, ⟨356, false, (19767/31250)⟩, ⟨16, true, (112557/1000000)⟩, ⟨378, true, (95477/1000000)⟩, ⟨468, true, (287673/1000000)⟩, ⟨567, true, (53961/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [24, 68, 74, 1, 12, 35, 51], ⟨78, false, (305903/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [51, 67, 75, 30, 22, 41, 12], ⟨17, true, (162911/500000)⟩⟩, ⟨.polynomial 38, [13, 50], ⟨156, true, (244903/1000000)⟩⟩, ⟨.polynomial 0, [86, 7, 76], ⟨12, true, (298557/1000000)⟩⟩, ⟨.polynomial 42, [85, 84, 14], ⟨34, true, (238453/500000)⟩⟩, ⟨.polynomial 67, [86, 9, 32], ⟨13, true, (395727/1000000)⟩⟩, ⟨.polynomial 43, [87, 83, 14], ⟨37, true, (73431/200000)⟩⟩, ⟨.polynomial 44, [86, 7, 73], ⟨45, true, (16827/50000)⟩⟩]
def state30 : List Endpoint := [⟨45, true, (16827/50000)⟩, ⟨37, true, (73431/200000)⟩, ⟨13, true, (395727/1000000)⟩, ⟨34, true, (238453/500000)⟩, ⟨12, true, (298557/1000000)⟩, ⟨156, true, (244903/1000000)⟩, ⟨17, true, (162911/500000)⟩, ⟨78, false, (305903/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 45, [87, 6, 72], ⟨14, true, (255911/500000)⟩⟩, ⟨.polynomial 46, [89, 85, 15], ⟨48, true, (473673/1000000)⟩⟩, ⟨.polynomial 68, [14, 86, 36], ⟨18, true, (202369/500000)⟩⟩, ⟨.polynomial 47, [12, 85, 79], ⟨235, true, (407129/1000000)⟩⟩, ⟨.polynomial 49, [78, 74, 19], ⟨456, true, (146961/500000)⟩⟩, ⟨.polynomial 50, [97, 91, 35, 48, 68], ⟨28, true, (125553/1000000)⟩⟩, ⟨.polynomial 69, [5, 90, 94, 3, 67], ⟨16, true, (56601/500000)⟩⟩, ⟨.polynomial 73, [15, 91, 93, 92, 14], ⟨56, true, (128377/1000000)⟩⟩]
def state31 : List Endpoint := [⟨56, true, (128377/1000000)⟩, ⟨16, true, (56601/500000)⟩, ⟨28, true, (125553/1000000)⟩, ⟨456, true, (146961/500000)⟩, ⟨235, true, (407129/1000000)⟩, ⟨18, true, (202369/500000)⟩, ⟨48, true, (473673/1000000)⟩, ⟨14, true, (255911/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 52, [100, 85, 10, 4, 71], ⟨123, true, (114423/500000)⟩⟩, ⟨.polynomial 7, [101, 50, 99, 92, 41], ⟨38, true, (105873/1000000)⟩⟩, ⟨.polynomial 53, [87, 25, 86, 15, 21], ⟨157, true, (108419/1000000)⟩⟩, ⟨.polynomial 10, [1, 84, 97, 89, 72], ⟨358, true, (9879/100000)⟩⟩, ⟨.polynomial 55, [92, 96, 7, 2, 29, 10, 71], ⟨346, true, (18779/62500)⟩⟩, ⟨.polynomial 56, [13, 96, 11, 9, 67, 68, 72], ⟨234, true, (18499/100000)⟩⟩, ⟨.polynomial 14, [103, 52, 99, 5, 15, 95, 78], ⟨367, true, (183547/1000000)⟩⟩, ⟨.polynomial 16, [100, 51, 38, 96, 99, 53, 79], ⟨678, true, (193391/1000000)⟩⟩]
def state32 : List Endpoint := [⟨678, true, (193391/1000000)⟩, ⟨367, true, (183547/1000000)⟩, ⟨234, true, (18499/100000)⟩, ⟨346, true, (18779/62500)⟩, ⟨358, true, (9879/100000)⟩, ⟨157, true, (108419/1000000)⟩, ⟨38, true, (105873/1000000)⟩, ⟨123, true, (114423/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨678, true, (193391/1000000)⟩, ⟨367, true, (183547/1000000)⟩, ⟨234, true, (18499/100000)⟩, ⟨346, true, (18779/62500)⟩, ⟨358, true, (9879/100000)⟩, ⟨157, true, (108419/1000000)⟩, ⟨38, true, (105873/1000000)⟩, ⟨56, true, (128377/1000000)⟩, ⟨16, true, (56601/500000)⟩, ⟨28, true, (125553/1000000)⟩, ⟨235, true, (407129/1000000)⟩, ⟨18, true, (202369/500000)⟩, ⟨48, true, (473673/1000000)⟩, ⟨14, true, (255911/500000)⟩, ⟨37, true, (73431/200000)⟩, ⟨13, true, (395727/1000000)⟩, ⟨34, true, (238453/500000)⟩, ⟨12, true, (298557/1000000)⟩, ⟨156, true, (244903/1000000)⟩, ⟨17, true, (162911/500000)⟩, ⟨78, false, (305903/500000)⟩, ⟨57, true, (7527/50000)⟩, ⟨237, true, (221129/1000000)⟩, ⟨236, true, (125149/1000000)⟩, ⟨378, true, (95477/1000000)⟩, ⟨567, true, (53961/500000)⟩, ⟨15, true, (37187/125000)⟩, ⟨258, true, (404267/1000000)⟩, ⟨78, true, (46331/125000)⟩, ⟨27, true, (309933/1000000)⟩, ⟨25, true, (433123/1000000)⟩, ⟨24, true, (405787/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 31, 35, 38, 39, 44, 46, 47, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 57, [16, 60, 58, 70, 13, 23, 41], ⟨246, true, (224059/1000000)⟩⟩, ⟨.polynomial 17, [70, 61, 57, 71, 27, 24, 42], ⟨256, true, (214009/1000000)⟩⟩, ⟨.polynomial 58, [56, 72, 21, 25, 16, 62, 43], ⟨267, true, (3957/31250)⟩⟩, ⟨.polynomial 19, [59, 32, 29, 25, 18, 64, 45], ⟨127, true, (267119/1000000)⟩⟩, ⟨.polynomial 59, [35, 59, 70, 14, 33, 63, 46], ⟨247, true, (64963/500000)⟩⟩, ⟨.polynomial 71, [22, 9, 16, 15, 14, 61, 47], ⟨128, true, (56489/200000)⟩⟩, ⟨.polynomial 20, [77, 24, 16, 14, 75, 66, 50], ⟨136, true, (193341/1000000)⟩⟩, ⟨.polynomial 60, [34, 15, 72, 67, 16, 25, 51], ⟨168, true, (102213/500000)⟩⟩]
def state33 : List Endpoint := [⟨168, true, (102213/500000)⟩, ⟨136, true, (193341/1000000)⟩, ⟨128, true, (56489/200000)⟩, ⟨247, true, (64963/500000)⟩, ⟨127, true, (267119/1000000)⟩, ⟨267, true, (3957/31250)⟩, ⟨256, true, (214009/1000000)⟩, ⟨246, true, (224059/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 21, [79, 54, 18, 36, 38, 32, 50], ⟨278, true, (229213/1000000)⟩⟩, ⟨.polynomial 61, [43, 39, 51], ⟨235, false, (173093/250000)⟩⟩, ⟨.polynomial 22, [80, 77, 9], ⟨24, true, (410059/1000000)⟩⟩, ⟨.polynomial 23, [81, 18, 9], ⟨25, true, (217693/500000)⟩⟩, ⟨.polynomial 63, [82, 20, 72], ⟨12, true, (149601/500000)⟩⟩, ⟨.polynomial 64, [83, 77, 10], ⟨27, true, (19539/62500)⟩⟩, ⟨.polynomial 24, [82, 81, 17], ⟨34, true, (7601/15625)⟩⟩, ⟨.polynomial 26, [83, 79, 16], ⟨37, true, (369547/1000000)⟩⟩]
def state34 : List Endpoint := [⟨37, true, (369547/1000000)⟩, ⟨34, true, (7601/15625)⟩, ⟨27, true, (19539/62500)⟩, ⟨12, true, (149601/500000)⟩, ⟨25, true, (217693/500000)⟩, ⟨24, true, (410059/1000000)⟩, ⟨235, false, (173093/250000)⟩, ⟨278, true, (229213/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 72, [28, 54, 49], ⟨45, false, (325911/500000)⟩⟩, ⟨.polynomial 65, [25, 80, 9], ⟨18, true, (102657/250000)⟩⟩, ⟨.polynomial 29, [82, 81, 18], ⟨78, true, (379391/1000000)⟩⟩, ⟨.polynomial 31, [80, 10, 65], ⟨258, true, (415213/1000000)⟩⟩, ⟨.polynomial 74, [45, 66, 20], ⟨568, true, (394313/1000000)⟩⟩, ⟨.polynomial 75, [7, 41], ⟨28, true, (62829/500000)⟩⟩, ⟨.polynomial 34, [9], ⟨15, true, (149601/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [66, 83, 31, 93, 8, 25, 81], ⟨346, true, (4704/15625)⟩⟩]
def state35 : List Endpoint := [⟨346, true, (4704/15625)⟩, ⟨15, true, (149601/500000)⟩, ⟨28, true, (62829/500000)⟩, ⟨568, true, (394313/1000000)⟩, ⟨258, true, (415213/1000000)⟩, ⟨78, true, (379391/1000000)⟩, ⟨18, true, (102657/250000)⟩, ⟨45, false, (325911/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [67, 84, 32, 94, 93, 34, 80], ⟨356, true, (94479/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [68, 85, 33, 95, 9, 47, 79], ⟨367, true, (185807/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [69, 86, 34, 96, 47, 87, 31], ⟨567, true, (21731/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [69, 2, 34, 95, 39, 84, 79], ⟨468, true, (298167/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [11, 81, 49, 94, 34, 85, 32], ⟨378, true, (47831/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [69, 1, 92, 96, 42, 11], ⟨16, true, (113929/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [70, 2, 93, 97, 72, 89, 34], ⟨356, false, (632531/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [69, 10, 94, 38, 102, 41, 93], ⟨236, true, (12633/100000)⟩⟩]
def state36 : List Endpoint := [⟨236, true, (12633/100000)⟩, ⟨356, false, (632531/1000000)⟩, ⟨16, true, (113929/1000000)⟩, ⟨378, true, (47831/500000)⟩, ⟨468, true, (298167/1000000)⟩, ⟨567, true, (21731/200000)⟩, ⟨367, true, (185807/1000000)⟩, ⟨356, true, (94479/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨236, true, (12633/100000)⟩, ⟨356, false, (632531/1000000)⟩, ⟨16, true, (113929/1000000)⟩, ⟨378, true, (47831/500000)⟩, ⟨468, true, (298167/1000000)⟩, ⟨567, true, (21731/200000)⟩, ⟨367, true, (185807/1000000)⟩, ⟨356, true, (94479/200000)⟩, ⟨346, true, (4704/15625)⟩, ⟨15, true, (149601/500000)⟩, ⟨28, true, (62829/500000)⟩, ⟨258, true, (415213/1000000)⟩, ⟨78, true, (379391/1000000)⟩, ⟨27, true, (19539/62500)⟩, ⟨12, true, (149601/500000)⟩, ⟨25, true, (217693/500000)⟩, ⟨24, true, (410059/1000000)⟩, ⟨235, false, (173093/250000)⟩, ⟨168, true, (102213/500000)⟩, ⟨136, true, (193341/1000000)⟩, ⟨128, true, (56489/200000)⟩, ⟨247, true, (64963/500000)⟩, ⟨127, true, (267119/1000000)⟩, ⟨358, true, (9879/100000)⟩, ⟨38, true, (105873/1000000)⟩, ⟨235, true, (407129/1000000)⟩, ⟨14, true, (255911/500000)⟩, ⟨57, true, (7527/50000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 36, 38, 42, 45, 53, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [34, 42, 12, 27, 67, 25, 58], ⟨237, true, (22897/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [18, 52, 58, 0, 16, 66], ⟨57, true, (1517/10000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [19, 53, 59, 1, 12, 26, 36], ⟨78, false, (152483/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [36, 52, 60, 24, 17, 29, 12], ⟨17, true, (327859/1000000)⟩⟩, ⟨.polynomial 38, [13, 35], ⟨156, true, (246307/1000000)⟩⟩, ⟨.polynomial 0, [71, 7, 61], ⟨12, true, (299929/1000000)⟩⟩, ⟨.polynomial 42, [70, 69, 14], ⟨34, true, (30441/62500)⟩⟩, ⟨.polynomial 67, [71, 9, 26], ⟨13, true, (40027/100000)⟩⟩]
def state37 : List Endpoint := [⟨13, true, (40027/100000)⟩, ⟨34, true, (30441/62500)⟩, ⟨12, true, (299929/1000000)⟩, ⟨156, true, (246307/1000000)⟩, ⟨17, true, (327859/1000000)⟩, ⟨78, false, (152483/250000)⟩, ⟨57, true, (1517/10000)⟩, ⟨237, true, (22897/100000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 43, [72, 68, 14], ⟨37, true, (371807/1000000)⟩⟩, ⟨.polynomial 45, [71, 5, 56], ⟨14, true, (513859/1000000)⟩⟩, ⟨.polynomial 46, [73, 69, 14], ⟨48, true, (484167/1000000)⟩⟩, ⟨.polynomial 68, [13, 70, 29], ⟨18, true, (82271/200000)⟩⟩, ⟨.polynomial 47, [11, 69, 63], ⟨235, true, (41497/100000)⟩⟩, ⟨.polynomial 49, [62, 58, 18], ⟨456, true, (58931/200000)⟩⟩, ⟨.polynomial 50, [81, 75, 29, 38, 52], ⟨28, true, (126227/1000000)⟩⟩, ⟨.polynomial 69, [5, 74, 78, 3, 51], ⟨16, true, (114271/1000000)⟩⟩]
def state38 : List Endpoint := [⟨16, true, (114271/1000000)⟩, ⟨28, true, (126227/1000000)⟩, ⟨456, true, (58931/200000)⟩, ⟨235, true, (41497/100000)⟩, ⟨18, true, (82271/200000)⟩, ⟨48, true, (484167/1000000)⟩, ⟨14, true, (513859/1000000)⟩, ⟨37, true, (371807/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 73, [14, 75, 77, 76, 13], ⟨56, true, (32237/250000)⟩⟩, ⟨.polynomial 52, [84, 69, 9, 4, 55], ⟨123, true, (234537/1000000)⟩⟩, ⟨.polynomial 7, [85, 41, 83, 76, 35], ⟨38, true, (13311/125000)⟩⟩, ⟨.polynomial 53, [71, 24, 70, 14, 20], ⟨157, true, (109119/1000000)⟩⟩, ⟨.polynomial 10, [1, 68, 81, 73, 56], ⟨358, true, (49433/500000)⟩⟩, ⟨.polynomial 55, [76, 80, 7, 2, 28, 10, 55], ⟨346, true, (309849/1000000)⟩⟩, ⟨.polynomial 14, [86, 44, 82, 4, 13, 78, 61], ⟨367, true, (187427/1000000)⟩⟩, ⟨.polynomial 16, [83, 43, 35, 79, 82, 45, 62], ⟨678, true, (99667/500000)⟩⟩]
def state39 : List Endpoint := [⟨678, true, (99667/500000)⟩, ⟨367, true, (187427/1000000)⟩, ⟨346, true, (309849/1000000)⟩, ⟨358, true, (49433/500000)⟩, ⟨157, true, (109119/1000000)⟩, ⟨38, true, (13311/125000)⟩, ⟨123, true, (234537/1000000)⟩, ⟨56, true, (32237/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 57, [17, 80, 78, 90, 14, 24, 61], ⟨246, true, (45359/200000)⟩⟩, ⟨.polynomial 17, [90, 81, 77, 91, 34, 25, 62], ⟨256, true, (53717/250000)⟩⟩, ⟨.polynomial 58, [76, 92, 22, 26, 17, 82, 63], ⟨267, true, (32063/250000)⟩⟩, ⟨.polynomial 19, [79, 40, 36, 26, 19, 84, 65], ⟨127, true, (272011/1000000)⟩⟩, ⟨.polynomial 59, [44, 79, 90, 15, 41, 83, 66], ⟨247, true, (13159/100000)⟩⟩, ⟨.polynomial 71, [23, 8, 17, 16, 14, 81, 67], ⟨128, true, (144853/500000)⟩⟩, ⟨.polynomial 20, [97, 25, 17, 14, 95, 86, 70], ⟨136, true, (9773/50000)⟩⟩, ⟨.polynomial 60, [42, 15, 92, 87, 16, 26, 71], ⟨168, true, (207361/1000000)⟩⟩]
def state40 : List Endpoint := [⟨168, true, (207361/1000000)⟩, ⟨136, true, (9773/50000)⟩, ⟨128, true, (144853/500000)⟩, ⟨247, true, (13159/100000)⟩, ⟨127, true, (272011/1000000)⟩, ⟨267, true, (32063/250000)⟩, ⟨256, true, (53717/250000)⟩, ⟨246, true, (45359/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨168, true, (207361/1000000)⟩, ⟨136, true, (9773/50000)⟩, ⟨128, true, (144853/500000)⟩, ⟨247, true, (13159/100000)⟩, ⟨127, true, (272011/1000000)⟩, ⟨267, true, (32063/250000)⟩, ⟨256, true, (53717/250000)⟩, ⟨246, true, (45359/200000)⟩, ⟨678, true, (99667/500000)⟩, ⟨367, true, (187427/1000000)⟩, ⟨346, true, (309849/1000000)⟩, ⟨358, true, (49433/500000)⟩, ⟨157, true, (109119/1000000)⟩, ⟨38, true, (13311/125000)⟩, ⟨56, true, (32237/250000)⟩, ⟨16, true, (114271/1000000)⟩, ⟨235, true, (41497/100000)⟩, ⟨48, true, (484167/1000000)⟩, ⟨14, true, (513859/1000000)⟩, ⟨78, false, (152483/250000)⟩, ⟨57, true, (1517/10000)⟩, ⟨237, true, (22897/100000)⟩, ⟨378, true, (47831/500000)⟩, ⟨567, true, (21731/200000)⟩, ⟨356, true, (94479/200000)⟩, ⟨78, true, (379391/1000000)⟩, ⟨25, true, (217693/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 21, 22, 29, 30, 31, 35, 37, 39, 44, 47, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 21, [65, 41, 16, 25, 26, 22, 37], ⟨278, true, (118503/500000)⟩⟩, ⟨.polynomial 61, [30, 27, 38], ⟨235, false, (690109/1000000)⟩⟩, ⟨.polynomial 22, [66, 64, 9], ⟨24, true, (82559/200000)⟩⟩, ⟨.polynomial 23, [67, 17, 9], ⟨25, true, (27301/62500)⟩⟩, ⟨.polynomial 63, [68, 19, 59], ⟨12, true, (300271/1000000)⟩⟩, ⟨.polynomial 64, [69, 64, 10], ⟨27, true, (78563/250000)⟩⟩, ⟨.polynomial 24, [69, 68, 16], ⟨34, true, (495849/1000000)⟩⟩, ⟨.polynomial 76, [70, 21, 31], ⟨35, true, (694343/1000000)⟩⟩]
def state41 : List Endpoint := [⟨35, true, (694343/1000000)⟩, ⟨34, true, (495849/1000000)⟩, ⟨27, true, (78563/250000)⟩, ⟨12, true, (300271/1000000)⟩, ⟨25, true, (27301/62500)⟩, ⟨24, true, (82559/200000)⟩, ⟨235, false, (690109/1000000)⟩, ⟨278, true, (118503/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 26, [71, 67, 17], ⟨37, true, (373427/1000000)⟩⟩, ⟨.polynomial 72, [26, 42, 37], ⟨45, false, (40083/62500)⟩⟩, ⟨.polynomial 65, [25, 68, 10], ⟨18, true, (51829/125000)⟩⟩, ⟨.polynomial 29, [70, 69, 19], ⟨78, true, (192667/500000)⟩⟩, ⟨.polynomial 31, [68, 11, 53], ⟨258, true, (211503/500000)⟩⟩, ⟨.polynomial 74, [36, 54, 21], ⟨568, true, (400989/1000000)⟩⟩, ⟨.polynomial 75, [8, 33], ⟨28, true, (15861/125000)⟩⟩, ⟨.polynomial 34, [10], ⟨15, true, (300271/1000000)⟩⟩]
def state42 : List Endpoint := [⟨15, true, (300271/1000000)⟩, ⟨28, true, (15861/125000)⟩, ⟨568, true, (400989/1000000)⟩, ⟨258, true, (211503/500000)⟩, ⟨78, true, (192667/500000)⟩, ⟨18, true, (51829/125000)⟩, ⟨45, false, (40083/62500)⟩, ⟨37, true, (373427/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [54, 71, 31, 80, 8, 32, 67], ⟨356, true, (95389/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [55, 72, 32, 81, 8, 38, 66], ⟨367, true, (189023/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [56, 73, 33, 82, 38, 74, 30], ⟨567, true, (54527/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [56, 2, 33, 82, 36, 71, 66], ⟨468, true, (305853/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [10, 68, 40, 81, 33, 72, 31], ⟨378, true, (47903/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [56, 1, 79, 83, 39, 10], ⟨16, true, (28669/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [57, 2, 80, 84, 59, 76, 33], ⟨356, false, (316261/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [56, 9, 81, 37, 88, 39, 80], ⟨236, true, (63581/500000)⟩⟩]
def state43 : List Endpoint := [⟨236, true, (63581/500000)⟩, ⟨356, false, (316261/500000)⟩, ⟨16, true, (28669/250000)⟩, ⟨378, true, (47903/500000)⟩, ⟨468, true, (305853/1000000)⟩, ⟨567, true, (54527/500000)⟩, ⟨367, true, (189023/1000000)⟩, ⟨356, true, (95389/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [57, 65, 12, 44, 89, 40, 81], ⟨237, true, (58637/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [23, 75, 81, 0, 90, 62], ⟨37, false, (627727/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [24, 76, 82, 1, 22, 18], ⟨57, true, (38109/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [25, 77, 83, 2, 12, 40, 60], ⟨78, false, (608809/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [60, 76, 84, 31, 23, 46, 12], ⟨17, true, (164529/500000)⟩⟩, ⟨.polynomial 38, [13, 59], ⟨156, true, (247187/1000000)⟩⟩, ⟨.polynomial 0, [94, 8, 85], ⟨12, true, (75169/250000)⟩⟩, ⟨.polynomial 77, [94, 45, 14], ⟨35, true, (698893/1000000)⟩⟩]
def state44 : List Endpoint := [⟨35, true, (698893/1000000)⟩, ⟨12, true, (75169/250000)⟩, ⟨156, true, (247187/1000000)⟩, ⟨17, true, (164529/500000)⟩, ⟨78, false, (608809/1000000)⟩, ⟨57, true, (38109/250000)⟩, ⟨37, false, (627727/1000000)⟩, ⟨237, true, (58637/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 67, [95, 10, 33], ⟨13, true, (6299/15625)⟩⟩, ⟨.polynomial 43, [96, 92, 15], ⟨37, true, (375023/1000000)⟩⟩, ⟨.polynomial 45, [95, 5, 80], ⟨14, true, (257529/500000)⟩⟩, ⟨.polynomial 46, [97, 93, 15], ⟨48, true, (491853/1000000)⟩⟩, ⟨.polynomial 68, [14, 94, 36], ⟨18, true, (415037/1000000)⟩⟩, ⟨.polynomial 47, [12, 93, 87], ⟨235, true, (105137/250000)⟩⟩, ⟨.polynomial 49, [86, 82, 19], ⟨456, true, (147527/500000)⟩⟩, ⟨.polynomial 69, [4, 97, 101, 2, 74], ⟨16, true, (57437/500000)⟩⟩]
def state45 : List Endpoint := [⟨16, true, (57437/500000)⟩, ⟨456, true, (147527/500000)⟩, ⟨235, true, (105137/250000)⟩, ⟨18, true, (415037/1000000)⟩, ⟨48, true, (491853/1000000)⟩, ⟨14, true, (257529/500000)⟩, ⟨37, true, (375023/1000000)⟩, ⟨13, true, (6299/15625)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨16, true, (57437/500000)⟩, ⟨456, true, (147527/500000)⟩, ⟨235, true, (105137/250000)⟩, ⟨18, true, (415037/1000000)⟩, ⟨48, true, (491853/1000000)⟩, ⟨14, true, (257529/500000)⟩, ⟨37, true, (375023/1000000)⟩, ⟨13, true, (6299/15625)⟩, ⟨35, true, (698893/1000000)⟩, ⟨12, true, (75169/250000)⟩, ⟨156, true, (247187/1000000)⟩, ⟨17, true, (164529/500000)⟩, ⟨78, false, (608809/1000000)⟩, ⟨57, true, (38109/250000)⟩, ⟨37, false, (627727/1000000)⟩, ⟨237, true, (58637/250000)⟩, ⟨236, true, (63581/500000)⟩, ⟨356, false, (316261/500000)⟩, ⟨378, true, (47903/500000)⟩, ⟨567, true, (54527/500000)⟩, ⟨356, true, (95389/200000)⟩, ⟨15, true, (300271/1000000)⟩, ⟨28, true, (15861/125000)⟩, ⟨258, true, (211503/500000)⟩, ⟨78, true, (192667/500000)⟩, ⟨34, true, (495849/1000000)⟩, ⟨27, true, (78563/250000)⟩, ⟨25, true, (27301/62500)⟩, ⟨24, true, (82559/200000)⟩, ⟨235, false, (690109/1000000)⟩, ⟨128, true, (144853/500000)⟩, ⟨127, true, (272011/1000000)⟩, ⟨358, true, (49433/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 23, 24, 25, 27, 28, 33, 34, 36, 37, 38, 42, 44, 51, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 73, [13, 64, 66, 65, 12], ⟨56, true, (129299/1000000)⟩⟩, ⟨.polynomial 52, [72, 58, 8, 3, 44], ⟨123, true, (11923/50000)⟩⟩, ⟨.polynomial 7, [73, 34, 10, 65, 31], ⟨38, true, (107507/1000000)⟩⟩, ⟨.polynomial 8, [30, 59, 11, 65, 32], ⟨57, true, (153049/1000000)⟩⟩, ⟨.polynomial 53, [61, 23, 60, 14, 21], ⟨157, true, (54759/500000)⟩⟩, ⟨.polynomial 10, [2, 58, 71, 63, 46], ⟨358, true, (6187/62500)⟩⟩, ⟨.polynomial 55, [66, 70, 7, 3, 26, 10, 45], ⟨346, true, (39617/125000)⟩⟩, ⟨.polynomial 14, [76, 38, 72, 5, 13, 68, 51], ⟨367, true, (23751/125000)⟩⟩]
def state46 : List Endpoint := [⟨367, true, (23751/125000)⟩, ⟨346, true, (39617/125000)⟩, ⟨358, true, (6187/62500)⟩, ⟨157, true, (54759/500000)⟩, ⟨57, true, (153049/1000000)⟩, ⟨38, true, (107507/1000000)⟩, ⟨123, true, (11923/50000)⟩, ⟨56, true, (129299/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 16, [73, 38, 32, 69, 72, 39, 52], ⟨678, true, (203217/1000000)⟩⟩, ⟨.polynomial 57, [34, 70, 68, 79, 14, 25, 51], ⟨246, true, (228913/1000000)⟩⟩, ⟨.polynomial 17, [18, 71, 67, 80, 31, 26, 52], ⟨256, true, (216141/1000000)⟩⟩, ⟨.polynomial 58, [66, 81, 22, 27, 17, 72, 53], ⟨267, true, (2587/20000)⟩⟩, ⟨.polynomial 19, [69, 38, 33, 27, 19, 74, 55], ⟨127, true, (137647/500000)⟩⟩, ⟨.polynomial 59, [41, 69, 80, 15, 39, 73, 56], ⟨247, true, (66351/500000)⟩⟩, ⟨.polynomial 71, [23, 8, 17, 16, 36, 71, 57], ⟨128, true, (147269/500000)⟩⟩, ⟨.polynomial 20, [86, 25, 17, 15, 23, 76, 60], ⟨136, true, (197529/1000000)⟩⟩]
def state47 : List Endpoint := [⟨136, true, (197529/1000000)⟩, ⟨128, true, (147269/500000)⟩, ⟨247, true, (66351/500000)⟩, ⟨127, true, (137647/500000)⟩, ⟨267, true, (2587/20000)⟩, ⟨256, true, (216141/1000000)⟩, ⟨246, true, (228913/1000000)⟩, ⟨678, true, (203217/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 60, [39, 16, 82, 77, 38, 26, 61], ⟨168, true, (209419/1000000)⟩⟩, ⟨.polynomial 21, [88, 64, 19, 41, 44, 35, 60], ⟨278, true, (97/400)⟩⟩, ⟨.polynomial 61, [53, 45, 61], ⟨235, false, (688679/1000000)⟩⟩, ⟨.polynomial 22, [89, 87, 9], ⟨24, true, (414913/1000000)⟩⟩, ⟨.polynomial 63, [90, 20, 81], ⟨12, true, (150437/500000)⟩⟩, ⟨.polynomial 64, [91, 86, 9], ⟨27, true, (6307/20000)⟩⟩, ⟨.polynomial 24, [91, 90, 15], ⟨34, true, (62867/125000)⟩⟩, ⟨.polynomial 76, [92, 22, 43], ⟨35, true, (174811/250000)⟩⟩]
def state48 : List Endpoint := [⟨35, true, (174811/250000)⟩, ⟨34, true, (62867/125000)⟩, ⟨27, true, (6307/20000)⟩, ⟨12, true, (150437/500000)⟩, ⟨24, true, (414913/1000000)⟩, ⟨235, false, (688679/1000000)⟩, ⟨278, true, (97/400)⟩, ⟨168, true, (209419/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 26, [93, 89, 16], ⟨37, true, (47001/125000)⟩⟩, ⟨.polynomial 72, [29, 64, 59], ⟨45, false, (316821/500000)⟩⟩, ⟨.polynomial 65, [26, 90, 9], ⟨18, true, (417293/1000000)⟩⟩, ⟨.polynomial 29, [92, 91, 18], ⟨78, true, (389217/1000000)⟩⟩, ⟨.polynomial 31, [90, 10, 75], ⟨258, true, (857/2000)⟩⟩, ⟨.polynomial 74, [48, 76, 20], ⟨568, true, (405271/1000000)⟩⟩, ⟨.polynomial 75, [8, 42], ⟨28, true, (63839/500000)⟩⟩, ⟨.polynomial 34, [10], ⟨15, true, (150437/500000)⟩⟩]
def state49 : List Endpoint := [⟨15, true, (150437/500000)⟩, ⟨28, true, (63839/500000)⟩, ⟨568, true, (405271/1000000)⟩, ⟨258, true, (857/2000)⟩, ⟨78, true, (389217/1000000)⟩, ⟨18, true, (417293/1000000)⟩, ⟨45, false, (316821/500000)⟩, ⟨37, true, (47001/125000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨15, true, (150437/500000)⟩, ⟨28, true, (63839/500000)⟩, ⟨568, true, (405271/1000000)⟩, ⟨258, true, (857/2000)⟩, ⟨78, true, (389217/1000000)⟩, ⟨18, true, (417293/1000000)⟩, ⟨45, false, (316821/500000)⟩, ⟨37, true, (47001/125000)⟩, ⟨35, true, (174811/250000)⟩, ⟨34, true, (62867/125000)⟩, ⟨27, true, (6307/20000)⟩, ⟨12, true, (150437/500000)⟩, ⟨24, true, (414913/1000000)⟩, ⟨235, false, (688679/1000000)⟩, ⟨168, true, (209419/1000000)⟩, ⟨136, true, (197529/1000000)⟩, ⟨128, true, (147269/500000)⟩, ⟨247, true, (66351/500000)⟩, ⟨127, true, (137647/500000)⟩, ⟨256, true, (216141/1000000)⟩, ⟨678, true, (203217/1000000)⟩, ⟨358, true, (6187/62500)⟩, ⟨157, true, (54759/500000)⟩, ⟨57, true, (153049/1000000)⟩, ⟨38, true, (107507/1000000)⟩, ⟨56, true, (129299/1000000)⟩, ⟨16, true, (57437/500000)⟩, ⟨235, true, (105137/250000)⟩, ⟨48, true, (491853/1000000)⟩, ⟨14, true, (257529/500000)⟩, ⟨78, false, (608809/1000000)⟩, ⟨37, false, (627727/1000000)⟩, ⟨237, true, (58637/250000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 23, 26, 27, 28, 29, 31, 32, 34, 36, 37, 44, 46, 47, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [44, 61, 26, 70, 8, 27, 57], ⟨356, true, (24059/50000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [45, 62, 27, 71, 8, 33, 56], ⟨367, true, (47811/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [46, 63, 28, 72, 25, 64, 24], ⟨567, true, (109429/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [46, 2, 28, 72, 31, 61, 56], ⟨468, true, (311963/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [10, 58, 27, 71, 28, 62, 25], ⟨378, true, (12001/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [46, 1, 69, 73, 34, 10], ⟨16, true, (7197/62500)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [47, 2, 70, 74, 49, 66, 27], ⟨356, false, (316253/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [46, 9, 71, 32, 78, 34, 70], ⟨236, true, (63877/500000)⟩⟩]
def state50 : List Endpoint := [⟨236, true, (63877/500000)⟩, ⟨356, false, (316253/500000)⟩, ⟨16, true, (7197/62500)⟩, ⟨378, true, (12001/125000)⟩, ⟨468, true, (311963/1000000)⟩, ⟨567, true, (109429/1000000)⟩, ⟨367, true, (47811/250000)⟩, ⟨356, true, (24059/50000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [47, 55, 12, 31, 79, 35, 71], ⟨237, true, (238451/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [39, 29, 73, 74, 32, 75], ⟨56, true, (8087/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,7, true⟩, [40, 30, 74, 75, 41, 5], ⟨367, false, (210641/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [24, 67, 73, 2, 82, 54], ⟨37, false, (62721/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [25, 68, 74, 3, 13, 36, 51], ⟨78, false, (608009/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [51, 67, 75, 30, 24, 42, 13], ⟨17, true, (164871/500000)⟩⟩, ⟨.polynomial 38, [14, 50], ⟨156, true, (61921/250000)⟩⟩, ⟨.polynomial 40, [85, 5, 34], ⟨25, true, (438533/1000000)⟩⟩]
def state51 : List Endpoint := [⟨25, true, (438533/1000000)⟩, ⟨156, true, (61921/250000)⟩, ⟨17, true, (164871/500000)⟩, ⟨78, false, (608009/1000000)⟩, ⟨37, false, (62721/100000)⟩, ⟨367, false, (210641/500000)⟩, ⟨56, true, (8087/62500)⟩, ⟨237, true, (238451/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 0, [86, 10, 77], ⟨12, true, (9411/31250)⟩⟩, ⟨.polynomial 77, [86, 7, 16], ⟨35, true, (175893/250000)⟩⟩, ⟨.polynomial 67, [87, 12, 33], ⟨13, true, (405681/1000000)⟩⟩, ⟨.polynomial 43, [88, 84, 17], ⟨37, true, (94311/250000)⟩⟩, ⟨.polynomial 45, [87, 6, 72], ⟨14, true, (257871/500000)⟩⟩, ⟨.polynomial 46, [89, 85, 17], ⟨48, true, (497963/1000000)⟩⟩, ⟨.polynomial 68, [16, 86, 36], ⟨18, true, (417571/1000000)⟩⟩, ⟨.polynomial 47, [14, 85, 79], ⟨235, true, (424451/1000000)⟩⟩]
def state52 : List Endpoint := [⟨235, true, (424451/1000000)⟩, ⟨18, true, (417571/1000000)⟩, ⟨48, true, (497963/1000000)⟩, ⟨14, true, (257871/500000)⟩, ⟨37, true, (94311/250000)⟩, ⟨13, true, (405681/1000000)⟩, ⟨35, true, (175893/250000)⟩, ⟨12, true, (9411/31250)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 49, [78, 74, 21], ⟨456, true, (295429/1000000)⟩⟩, ⟨.polynomial 69, [4, 89, 93, 2, 66], ⟨16, true, (115271/1000000)⟩⟩, ⟨.polynomial 52, [97, 83, 7, 2, 69], ⟨123, true, (241487/1000000)⟩⟩, ⟨.polynomial 7, [98, 48, 9, 90, 40], ⟨38, true, (108379/1000000)⟩⟩, ⟨.polynomial 8, [12, 84, 10, 90, 41], ⟨57, true, (154231/1000000)⟩⟩, ⟨.polynomial 53, [86, 26, 85, 14, 22], ⟨157, true, (54923/500000)⟩⟩, ⟨.polynomial 78, [99, 27, 95, 29, 19], ⟨56, true, (130379/1000000)⟩⟩, ⟨.polynomial 10, [3, 84, 97, 89, 72], ⟨358, true, (991/10000)⟩⟩]
def state53 : List Endpoint := [⟨358, true, (991/10000)⟩, ⟨56, true, (130379/1000000)⟩, ⟨157, true, (54923/500000)⟩, ⟨57, true, (154231/1000000)⟩, ⟨38, true, (108379/1000000)⟩, ⟨123, true, (241487/1000000)⟩, ⟨16, true, (115271/1000000)⟩, ⟨456, true, (295429/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 55, [92, 96, 7, 4, 31, 10, 71], ⟨346, true, (323007/1000000)⟩⟩, ⟨.polynomial 14, [102, 51, 98, 6, 13, 94, 77], ⟨367, true, (191839/1000000)⟩⟩, ⟨.polynomial 16, [99, 50, 38, 95, 98, 52, 78], ⟨678, true, (6431/31250)⟩⟩, ⟨.polynomial 57, [44, 96, 94, 105, 14, 27, 77], ⟨246, true, (115253/500000)⟩⟩, ⟨.polynomial 17, [18, 97, 93, 106, 36, 28, 78], ⟨256, true, (108593/500000)⟩⟩, ⟨.polynomial 58, [92, 107, 23, 29, 17, 98, 79], ⟨267, true, (13009/100000)⟩⟩, ⟨.polynomial 19, [95, 48, 38, 29, 19, 100, 81], ⟨127, true, (277597/1000000)⟩⟩, ⟨.polynomial 59, [51, 95, 106, 15, 49, 99, 82], ⟨247, true, (16687/125000)⟩⟩]
def state54 : List Endpoint := [⟨247, true, (16687/125000)⟩, ⟨127, true, (277597/1000000)⟩, ⟨267, true, (13009/100000)⟩, ⟨256, true, (108593/500000)⟩, ⟨246, true, (115253/500000)⟩, ⟨678, true, (6431/31250)⟩, ⟨367, true, (191839/1000000)⟩, ⟨346, true, (323007/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨247, true, (16687/125000)⟩, ⟨127, true, (277597/1000000)⟩, ⟨267, true, (13009/100000)⟩, ⟨256, true, (108593/500000)⟩, ⟨246, true, (115253/500000)⟩, ⟨678, true, (6431/31250)⟩, ⟨367, true, (191839/1000000)⟩, ⟨346, true, (323007/1000000)⟩, ⟨358, true, (991/10000)⟩, ⟨56, true, (130379/1000000)⟩, ⟨157, true, (54923/500000)⟩, ⟨57, true, (154231/1000000)⟩, ⟨38, true, (108379/1000000)⟩, ⟨16, true, (115271/1000000)⟩, ⟨235, true, (424451/1000000)⟩, ⟨18, true, (417571/1000000)⟩, ⟨48, true, (497963/1000000)⟩, ⟨14, true, (257871/500000)⟩, ⟨35, true, (175893/250000)⟩, ⟨12, true, (9411/31250)⟩, ⟨25, true, (438533/1000000)⟩, ⟨156, true, (61921/250000)⟩, ⟨78, false, (608009/1000000)⟩, ⟨37, false, (62721/100000)⟩, ⟨237, true, (238451/1000000)⟩, ⟨378, true, (12001/125000)⟩, ⟨567, true, (109429/1000000)⟩, ⟨356, true, (24059/50000)⟩, ⟨28, true, (63839/500000)⟩, ⟨258, true, (857/2000)⟩, ⟨78, true, (389217/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 22, 23, 24, 25, 27, 28, 31, 35, 37, 39, 41, 43, 44, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 71, [19, 8, 15, 14, 28, 55, 41], ⟨128, true, (149043/500000)⟩⟩, ⟨.polynomial 20, [70, 22, 15, 14, 19, 60, 44], ⟨136, true, (199121/1000000)⟩⟩, ⟨.polynomial 60, [31, 15, 66, 61, 30, 23, 45], ⟨168, true, (42191/200000)⟩⟩, ⟨.polynomial 21, [72, 48, 17, 33, 23, 28, 44], ⟨278, true, (49277/200000)⟩⟩, ⟨.polynomial 61, [37, 24, 45], ⟨235, false, (343481/500000)⟩⟩, ⟨.polynomial 22, [73, 71, 9], ⟨24, true, (208253/500000)⟩⟩, ⟨.polynomial 23, [74, 15, 9], ⟨25, true, (88113/200000)⟩⟩, ⟨.polynomial 63, [75, 20, 66], ⟨12, true, (301271/1000000)⟩⟩]
def state55 : List Endpoint := [⟨12, true, (301271/1000000)⟩, ⟨25, true, (88113/200000)⟩, ⟨24, true, (208253/500000)⟩, ⟨235, false, (343481/500000)⟩, ⟨278, true, (49277/200000)⟩, ⟨168, true, (42191/200000)⟩, ⟨136, true, (199121/1000000)⟩, ⟨128, true, (149043/500000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 64, [76, 71, 10], ⟨27, true, (31609/100000)⟩⟩, ⟨.polynomial 24, [76, 75, 16], ⟨34, true, (509007/1000000)⟩⟩, ⟨.polynomial 76, [77, 19, 37], ⟨35, true, (704559/1000000)⟩⟩, ⟨.polynomial 26, [78, 74, 17], ⟨37, true, (377839/1000000)⟩⟩, ⟨.polynomial 72, [28, 49, 44], ⟨45, false, (156883/250000)⟩⟩, ⟨.polynomial 65, [26, 75, 10], ⟨18, true, (209613/500000)⟩⟩, ⟨.polynomial 29, [77, 76, 19], ⟨78, true, (24487/62500)⟩⟩, ⟨.polynomial 31, [75, 11, 60], ⟨258, true, (86477/200000)⟩⟩]
def state56 : List Endpoint := [⟨258, true, (86477/200000)⟩, ⟨78, true, (24487/62500)⟩, ⟨18, true, (209613/500000)⟩, ⟨45, false, (156883/250000)⟩, ⟨37, true, (377839/1000000)⟩, ⟨35, true, (704559/1000000)⟩, ⟨34, true, (509007/1000000)⟩, ⟨27, true, (31609/100000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 74, [42, 61, 21], ⟨568, true, (408221/1000000)⟩⟩, ⟨.polynomial 75, [8, 39], ⟨28, true, (5129/40000)⟩⟩, ⟨.polynomial 34, [10], ⟨15, true, (301271/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [61, 78, 32, 87, 8, 33, 74], ⟨356, true, (484539/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [62, 79, 33, 88, 8, 44, 73], ⟨367, true, (38561/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [63, 80, 34, 89, 32, 81, 31], ⟨567, true, (109753/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [63, 2, 31, 89, 38, 78, 73], ⟨468, true, (316869/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [10, 75, 34, 88, 35, 79, 31], ⟨378, true, (96183/1000000)⟩⟩]
def state57 : List Endpoint := [⟨378, true, (96183/1000000)⟩, ⟨468, true, (316869/1000000)⟩, ⟨567, true, (109753/1000000)⟩, ⟨367, true, (38561/200000)⟩, ⟨356, true, (484539/1000000)⟩, ⟨15, true, (301271/1000000)⟩, ⟨28, true, (5129/40000)⟩, ⟨568, true, (408221/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [63, 1, 86, 90, 41, 10], ⟨16, true, (4619/40000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [64, 2, 87, 91, 66, 83, 33], ⟨356, false, (632493/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [63, 9, 88, 35, 95, 40, 87], ⟨236, true, (16021/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [64, 72, 12, 38, 96, 41, 88], ⟨237, true, (120579/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,7, true⟩, [50, 33, 90, 91, 51, 4], ⟨367, false, (673/1600)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [24, 83, 89, 1, 98, 70], ⟨37, false, (626587/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [25, 84, 90, 2, 12, 42, 67], ⟨78, false, (303573/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [67, 83, 91, 31, 23, 48, 12], ⟨17, true, (330177/1000000)⟩⟩]
def state58 : List Endpoint := [⟨17, true, (330177/1000000)⟩, ⟨78, false, (303573/500000)⟩, ⟨37, false, (626587/1000000)⟩, ⟨367, false, (673/1600)⟩, ⟨237, true, (120579/500000)⟩, ⟨236, true, (16021/125000)⟩, ⟨356, false, (632493/1000000)⟩, ⟨16, true, (4619/40000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨17, true, (330177/1000000)⟩, ⟨78, false, (303573/500000)⟩, ⟨37, false, (626587/1000000)⟩, ⟨367, false, (673/1600)⟩, ⟨237, true, (120579/500000)⟩, ⟨236, true, (16021/125000)⟩, ⟨356, false, (632493/1000000)⟩, ⟨16, true, (4619/40000)⟩, ⟨468, true, (316869/1000000)⟩, ⟨567, true, (109753/1000000)⟩, ⟨367, true, (38561/200000)⟩, ⟨356, true, (484539/1000000)⟩, ⟨15, true, (301271/1000000)⟩, ⟨28, true, (5129/40000)⟩, ⟨258, true, (86477/200000)⟩, ⟨78, true, (24487/62500)⟩, ⟨34, true, (509007/1000000)⟩, ⟨27, true, (31609/100000)⟩, ⟨25, true, (88113/200000)⟩, ⟨24, true, (208253/500000)⟩, ⟨235, false, (343481/500000)⟩, ⟨168, true, (42191/200000)⟩, ⟨136, true, (199121/1000000)⟩, ⟨128, true, (149043/500000)⟩, ⟨127, true, (277597/1000000)⟩, ⟨358, true, (991/10000)⟩, ⟨56, true, (130379/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 22, 23, 25, 26, 27, 29, 30, 31, 33, 40, 41, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 38, [12, 30], ⟨156, true, (248011/1000000)⟩⟩, ⟨.polynomial 0, [65, 8, 56], ⟨12, true, (12059/40000)⟩⟩, ⟨.polynomial 77, [65, 28, 13], ⟨35, true, (353959/500000)⟩⟩, ⟨.polynomial 67, [66, 10, 25], ⟨13, true, (101899/250000)⟩⟩, ⟨.polynomial 43, [67, 63, 14], ⟨37, true, (75761/200000)⟩⟩, ⟨.polynomial 45, [66, 5, 51], ⟨14, true, (516177/1000000)⟩⟩, ⟨.polynomial 46, [68, 64, 14], ⟨48, true, (502869/1000000)⟩⟩, ⟨.polynomial 68, [14, 65, 28], ⟨18, true, (41943/100000)⟩⟩]
def state59 : List Endpoint := [⟨18, true, (41943/100000)⟩, ⟨48, true, (502869/1000000)⟩, ⟨14, true, (516177/1000000)⟩, ⟨37, true, (75761/200000)⟩, ⟨13, true, (101899/250000)⟩, ⟨35, true, (353959/500000)⟩, ⟨12, true, (12059/40000)⟩, ⟨156, true, (248011/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 47, [12, 64, 58], ⟨235, true, (213579/500000)⟩⟩, ⟨.polynomial 69, [3, 67, 71, 1, 44], ⟨16, true, (57777/500000)⟩⟩, ⟨.polynomial 52, [75, 61, 6, 1, 47], ⟨123, true, (243673/1000000)⟩⟩, ⟨.polynomial 7, [76, 36, 8, 68, 31], ⟨38, true, (109253/1000000)⟩⟩, ⟨.polynomial 8, [30, 62, 9, 68, 32], ⟨57, true, (3887/25000)⟩⟩, ⟨.polynomial 53, [64, 22, 63, 12, 19], ⟨157, true, (110113/1000000)⟩⟩, ⟨.polynomial 78, [77, 23, 73, 25, 17], ⟨56, true, (131397/1000000)⟩⟩, ⟨.polynomial 10, [3, 62, 75, 67, 50], ⟨358, true, (12401/125000)⟩⟩]
def state60 : List Endpoint := [⟨358, true, (12401/125000)⟩, ⟨56, true, (131397/1000000)⟩, ⟨157, true, (110113/1000000)⟩, ⟨57, true, (3887/25000)⟩, ⟨38, true, (109253/1000000)⟩, ⟨123, true, (243673/1000000)⟩, ⟨16, true, (57777/500000)⟩, ⟨235, true, (213579/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 14, [79, 40, 75, 5, 11, 71, 54], ⟨367, true, (193137/1000000)⟩⟩, ⟨.polynomial 16, [76, 40, 32, 72, 75, 41, 55], ⟨678, true, (519/2500)⟩⟩, ⟨.polynomial 57, [34, 73, 71, 82, 12, 23, 54], ⟨246, true, (23177/100000)⟩⟩, ⟨.polynomial 17, [16, 74, 70, 83, 31, 24, 55], ⟨256, true, (13629/62500)⟩⟩, ⟨.polynomial 18, [4, 84, 80, 25, 8, 0, 57], ⟨268, true, (139189/1000000)⟩⟩, ⟨.polynomial 58, [70, 85, 21, 26, 16, 76, 57], ⟨267, true, (65301/500000)⟩⟩, ⟨.polynomial 19, [73, 39, 34, 26, 18, 78, 59], ⟨127, true, (279197/1000000)⟩⟩, ⟨.polynomial 59, [42, 73, 84, 14, 40, 77, 60], ⟨247, true, (16757/125000)⟩⟩]
def state61 : List Endpoint := [⟨247, true, (16757/125000)⟩, ⟨127, true, (279197/1000000)⟩, ⟨267, true, (65301/500000)⟩, ⟨268, true, (139189/1000000)⟩, ⟨256, true, (13629/62500)⟩, ⟨246, true, (23177/100000)⟩, ⟨678, true, (519/2500)⟩, ⟨367, true, (193137/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 71, [22, 8, 16, 15, 37, 75, 61], ⟨128, true, (300621/1000000)⟩⟩, ⟨.polynomial 20, [90, 24, 16, 15, 22, 80, 64], ⟨136, true, (100189/500000)⟩⟩, ⟨.polynomial 60, [40, 16, 86, 81, 39, 25, 65], ⟨168, true, (212039/1000000)⟩⟩, ⟨.polynomial 61, [56, 45, 64], ⟨235, false, (68493/100000)⟩⟩, ⟨.polynomial 22, [92, 90, 9], ⟨24, true, (41777/100000)⟩⟩, ⟨.polynomial 23, [93, 14, 9], ⟨25, true, (442461/1000000)⟩⟩, ⟨.polynomial 63, [94, 20, 85], ⟨12, true, (150777/500000)⟩⟩, ⟨.polynomial 64, [95, 90, 9], ⟨27, true, (158301/500000)⟩⟩]
def state62 : List Endpoint := [⟨27, true, (158301/500000)⟩, ⟨12, true, (150777/500000)⟩, ⟨25, true, (442461/1000000)⟩, ⟨24, true, (41777/100000)⟩, ⟨235, false, (68493/100000)⟩, ⟨168, true, (212039/1000000)⟩, ⟨136, true, (100189/500000)⟩, ⟨128, true, (300621/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨27, true, (158301/500000)⟩, ⟨12, true, (150777/500000)⟩, ⟨25, true, (442461/1000000)⟩, ⟨24, true, (41777/100000)⟩, ⟨235, false, (68493/100000)⟩, ⟨168, true, (212039/1000000)⟩, ⟨136, true, (100189/500000)⟩, ⟨128, true, (300621/1000000)⟩, ⟨247, true, (16757/125000)⟩, ⟨127, true, (279197/1000000)⟩, ⟨268, true, (139189/1000000)⟩, ⟨678, true, (519/2500)⟩, ⟨367, true, (193137/1000000)⟩, ⟨358, true, (12401/125000)⟩, ⟨56, true, (131397/1000000)⟩, ⟨157, true, (110113/1000000)⟩, ⟨57, true, (3887/25000)⟩, ⟨38, true, (109253/1000000)⟩, ⟨16, true, (57777/500000)⟩, ⟨235, true, (213579/500000)⟩, ⟨48, true, (502869/1000000)⟩, ⟨14, true, (516177/1000000)⟩, ⟨17, true, (330177/1000000)⟩, ⟨78, false, (303573/500000)⟩, ⟨37, false, (626587/1000000)⟩, ⟨237, true, (120579/500000)⟩, ⟨567, true, (109753/1000000)⟩, ⟨356, true, (484539/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 32, 33, 34, 36, 41, 43, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 76, [63, 14, 27], ⟨35, true, (88617/125000)⟩⟩, ⟨.polynomial 26, [64, 60, 13], ⟨37, true, (379137/1000000)⟩⟩, ⟨.polynomial 72, [22, 36, 31], ⟨45, false, (311313/500000)⟩⟩, ⟨.polynomial 65, [21, 61, 8], ⟨18, true, (420593/1000000)⟩⟩, ⟨.polynomial 29, [63, 62, 15], ⟨78, true, (246/625)⟩⟩, ⟨.polynomial 74, [31, 47, 16], ⟨568, true, (410353/1000000)⟩⟩, ⟨.polynomial 79, [28, 34], ⟨79, true, (249811/1000000)⟩⟩, ⟨.polynomial 34, [8], ⟨15, true, (150777/500000)⟩⟩]
def state63 : List Endpoint := [⟨15, true, (150777/500000)⟩, ⟨79, true, (249811/1000000)⟩, ⟨568, true, (410353/1000000)⟩, ⟨78, true, (246/625)⟩, ⟨18, true, (420593/1000000)⟩, ⟨45, false, (311313/500000)⟩, ⟨37, true, (379137/1000000)⟩, ⟨35, true, (88617/125000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [47, 63, 26, 72, 7, 27, 60], ⟨356, true, (2431/5000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [48, 64, 27, 73, 7, 34, 59], ⟨367, true, (1939/10000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [49, 65, 28, 74, 26, 66, 25], ⟨567, true, (110079/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [49, 2, 25, 74, 31, 64, 59], ⟨468, true, (160179/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [9, 61, 28, 73, 29, 65, 25], ⟨378, true, (48177/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [49, 1, 71, 75, 34, 9], ⟨16, true, (57849/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [48, 8, 72, 28, 79, 33, 71], ⟨236, true, (25691/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [49, 57, 10, 31, 80, 34, 72], ⟨237, true, (243057/1000000)⟩⟩]
def state64 : List Endpoint := [⟨237, true, (243057/1000000)⟩, ⟨236, true, (25691/200000)⟩, ⟨16, true, (57849/500000)⟩, ⟨378, true, (48177/500000)⟩, ⟨468, true, (160179/500000)⟩, ⟨567, true, (110079/1000000)⟩, ⟨367, true, (1939/10000)⟩, ⟨356, true, (2431/5000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 3,7, true⟩, [39, 27, 74, 75, 40, 3], ⟨367, false, (419873/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [50, 66, 73, 25, 18, 38, 9], ⟨17, true, (330481/1000000)⟩⟩, ⟨.polynomial 38, [10, 49], ⟨156, true, (62061/250000)⟩⟩, ⟨.polynomial 77, [82, 33, 10], ⟨35, true, (710597/1000000)⟩⟩, ⟨.polynomial 67, [83, 6, 26], ⟨13, true, (102269/250000)⟩⟩, ⟨.polynomial 43, [84, 80, 11], ⟨37, true, (3799/10000)⟩⟩, ⟨.polynomial 45, [83, 4, 69], ⟨14, true, (516481/1000000)⟩⟩, ⟨.polynomial 46, [85, 81, 11], ⟨48, true, (253179/500000)⟩⟩]
def state65 : List Endpoint := [⟨48, true, (253179/500000)⟩, ⟨14, true, (516481/1000000)⟩, ⟨37, true, (3799/10000)⟩, ⟨13, true, (102269/250000)⟩, ⟨35, true, (710597/1000000)⟩, ⟨156, true, (62061/250000)⟩, ⟨17, true, (330481/1000000)⟩, ⟨367, false, (419873/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 80, [85, 17, 68], ⟨49, true, (435811/1000000)⟩⟩, ⟨.polynomial 68, [11, 83, 30], ⟨18, true, (420737/1000000)⟩⟩, ⟨.polynomial 47, [10, 82, 77], ⟨235, true, (429057/1000000)⟩⟩, ⟨.polynomial 49, [76, 72, 16], ⟨456, true, (296079/1000000)⟩⟩, ⟨.polynomial 69, [5, 86, 90, 2, 64], ⟨16, true, (115753/1000000)⟩⟩, ⟨.polynomial 52, [94, 81, 8, 2, 67], ⟨123, true, (245281/1000000)⟩⟩, ⟨.polynomial 7, [95, 43, 10, 87, 34], ⟨38, true, (21991/200000)⟩⟩, ⟨.polynomial 8, [33, 82, 11, 87, 35], ⟨57, true, (78281/500000)⟩⟩]
def state66 : List Endpoint := [⟨57, true, (78281/500000)⟩, ⟨38, true, (21991/200000)⟩, ⟨123, true, (245281/1000000)⟩, ⟨16, true, (115753/1000000)⟩, ⟨456, true, (296079/1000000)⟩, ⟨235, true, (429057/1000000)⟩, ⟨18, true, (420737/1000000)⟩, ⟨49, true, (435811/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨57, true, (78281/500000)⟩, ⟨38, true, (21991/200000)⟩, ⟨123, true, (245281/1000000)⟩, ⟨16, true, (115753/1000000)⟩, ⟨456, true, (296079/1000000)⟩, ⟨235, true, (429057/1000000)⟩, ⟨49, true, (435811/1000000)⟩, ⟨48, true, (253179/500000)⟩, ⟨14, true, (516481/1000000)⟩, ⟨37, true, (3799/10000)⟩, ⟨35, true, (710597/1000000)⟩, ⟨156, true, (62061/250000)⟩, ⟨17, true, (330481/1000000)⟩, ⟨367, false, (419873/1000000)⟩, ⟨236, true, (25691/200000)⟩, ⟨378, true, (48177/500000)⟩, ⟨567, true, (110079/1000000)⟩, ⟨356, true, (2431/5000)⟩, ⟨78, true, (246/625)⟩, ⟨27, true, (158301/500000)⟩, ⟨25, true, (442461/1000000)⟩, ⟨24, true, (41777/100000)⟩, ⟨128, true, (300621/1000000)⟩, ⟨127, true, (279197/1000000)⟩, ⟨268, true, (139189/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 17, 19, 21, 23, 27, 32, 34, 35, 39, 41, 42, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 78, [56, 16, 52, 17, 13], ⟨56, true, (132073/1000000)⟩⟩, ⟨.polynomial 10, [2, 42, 54, 47, 32], ⟨358, true, (49647/500000)⟩⟩, ⟨.polynomial 81, [50, 9, 26, 10, 24, 57, 38], ⟨168, true, (26619/125000)⟩⟩, ⟨.polynomial 55, [50, 54, 7, 4, 20, 10, 32], ⟨346, true, (331129/1000000)⟩⟩, ⟨.polynomial 14, [60, 27, 56, 6, 13, 52, 38], ⟨367, true, (9703/50000)⟩⟩, ⟨.polynomial 16, [57, 27, 23, 53, 56, 28, 39], ⟨678, true, (1671/8000)⟩⟩, ⟨.polynomial 58, [49, 63, 18, 20, 15, 54, 38], ⟨267, true, (130959/1000000)⟩⟩, ⟨.polynomial 59, [28, 51, 61, 12, 26, 54, 40], ⟨247, true, (2101/15625)⟩⟩]
def state67 : List Endpoint := [⟨247, true, (2101/15625)⟩, ⟨267, true, (130959/1000000)⟩, ⟨678, true, (1671/8000)⟩, ⟨367, true, (9703/50000)⟩, ⟨346, true, (331129/1000000)⟩, ⟨168, true, (26619/125000)⟩, ⟨358, true, (49647/500000)⟩, ⟨56, true, (132073/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 82, [13, 15, 28, 54, 34, 33, 41], ⟨248, true, (224079/1000000)⟩⟩, ⟨.polynomial 20, [67, 20, 14, 12, 19, 57, 44], ⟨136, true, (50303/250000)⟩⟩, ⟨.polynomial 21, [68, 47, 15, 28, 30, 25, 43], ⟨278, true, (251181/1000000)⟩⟩, ⟨.polynomial 63, [68, 14, 59], ⟨12, true, (301753/1000000)⟩⟩, ⟨.polynomial 63, [46, 15, 60], ⟨26, false, (112327/500000)⟩⟩, ⟨.polynomial 64, [70, 65, 6], ⟨27, true, (316959/1000000)⟩⟩, ⟨.polynomial 24, [70, 69, 10], ⟨34, true, (517129/1000000)⟩⟩, ⟨.polynomial 76, [71, 14, 32], ⟨35, true, (711273/1000000)⟩⟩]
def state68 : List Endpoint := [⟨35, true, (711273/1000000)⟩, ⟨34, true, (517129/1000000)⟩, ⟨27, true, (316959/1000000)⟩, ⟨26, false, (112327/500000)⟩, ⟨12, true, (301753/1000000)⟩, ⟨278, true, (251181/1000000)⟩, ⟨136, true, (50303/250000)⟩, ⟨248, true, (224079/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 26, [72, 68, 11], ⟨37, true, (19003/50000)⟩⟩, ⟨.polynomial 65, [20, 68, 14], ⟨18, true, (84341/200000)⟩⟩, ⟨.polynomial 29, [70, 69, 12], ⟨78, true, (3159/8000)⟩⟩, ⟨.polynomial 83, [11, 68, 61], ⟨245, true, (20029/62500)⟩⟩, ⟨.polynomial 31, [69, 9, 57], ⟨258, true, (437181/1000000)⟩⟩, ⟨.polynomial 74, [37, 58, 15], ⟨568, true, (205977/500000)⟩⟩, ⟨.polynomial 34, [10], ⟨15, true, (301753/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [57, 71, 26, 80, 7, 28, 68], ⟨356, true, (48721/100000)⟩⟩]
def state69 : List Endpoint := [⟨356, true, (48721/100000)⟩, ⟨15, true, (301753/1000000)⟩, ⟨568, true, (205977/500000)⟩, ⟨258, true, (437181/1000000)⟩, ⟨245, true, (20029/62500)⟩, ⟨78, true, (3159/8000)⟩, ⟨18, true, (84341/200000)⟩, ⟨37, true, (19003/50000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨356, true, (48721/100000)⟩, ⟨15, true, (301753/1000000)⟩, ⟨568, true, (205977/500000)⟩, ⟨258, true, (437181/1000000)⟩, ⟨245, true, (20029/62500)⟩, ⟨78, true, (3159/8000)⟩, ⟨18, true, (84341/200000)⟩, ⟨37, true, (19003/50000)⟩, ⟨35, true, (711273/1000000)⟩, ⟨34, true, (517129/1000000)⟩, ⟨27, true, (316959/1000000)⟩, ⟨26, false, (112327/500000)⟩, ⟨12, true, (301753/1000000)⟩, ⟨136, true, (50303/250000)⟩, ⟨248, true, (224079/1000000)⟩, ⟨247, true, (2101/15625)⟩, ⟨358, true, (49647/500000)⟩, ⟨56, true, (132073/1000000)⟩, ⟨57, true, (78281/500000)⟩, ⟨456, true, (296079/1000000)⟩, ⟨235, true, (429057/1000000)⟩, ⟨49, true, (435811/1000000)⟩, ⟨48, true, (253179/500000)⟩, ⟨14, true, (516481/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 22, 23, 24, 28, 29, 30, 31, 32, 51, 52, 53, 54, 55, 57, 61, 62, 63, 64, 65, 66, 68, 70, 71, 72, 73, 74, 75, 77, 79, 80, 82] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [29, 0, 17, 45, 22, 37, 34], ⟨468, true, (32277/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [30, 37, 19, 8, 23, 38, 35], ⟨478, true, (136859/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [30, 1, 44, 46, 25, 8], ⟨16, true, (115873/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [31, 2, 45, 47, 32, 41, 19], ⟨356, false, (632469/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [30, 6, 46, 21, 50, 24, 45], ⟨236, true, (128657/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [31, 35, 10, 23, 51, 25, 46], ⟨237, true, (244399/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, true⟩, [32, 36, 11, 24, 33, 30], ⟨157, false, (442169/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [32, 42, 47, 22, 19, 30, 8], ⟨17, true, (165347/500000)⟩⟩]
def state70 : List Endpoint := [⟨17, true, (165347/500000)⟩, ⟨157, false, (442169/1000000)⟩, ⟨237, true, (244399/1000000)⟩, ⟨236, true, (128657/1000000)⟩, ⟨356, false, (632469/1000000)⟩, ⟨16, true, (115873/1000000)⟩, ⟨478, true, (136859/1000000)⟩, ⟨468, true, (32277/100000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-301753/1000000),[])]
def factor1 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-517129/1000000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-711273/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-253179/500000),[])]
def factor4 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-435811/1000000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2]), (-1,[1]), ((-429057/1000000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-224079/1000000),[])]
def factor9 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-437181/1000000),[])]
def factor10 : Polynomial := [((42471/62500),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor11 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6]), ((112327/500000),[])]
def factor15 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-128657/1000000),[])]
def factor16 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-32277/100000),[])]
def factor17 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((703921/1000000),[]), (1,[3, 6])]
def factor18 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-115873/1000000),[])]
def factor19 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-50303/250000),[])]
def factor20 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-316959/1000000),[])]
def factor21 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-244399/1000000),[])]
def factor22 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-136859/1000000),[])]
def factor23 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-165347/500000),[])]
def factor24 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((632469/1000000),[])]
def factor28 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-3159/8000),[])]
def factor31 : Polynomial := [(1,[5]),(-1,[3])]
def factor32 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation38
def terms : SignedPoly := [((-279/500),[]), (1,[(0,2,4)]), (1,[(0,4,5)]), (1,[(2,6,7)]), (-1,[(5,6,7)])]
end CoordinateRelation38
def factor38 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), ((221/500),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[1, 9]), (1,[1, 7]), (1,[6]), (1,[4, 9]), (-1,[4, 7]), (-1,[8])]
namespace CoordinateRelation39
def rel : Relation := Relation.quad (0,2,7,5) [6] false
end CoordinateRelation39
def factor39 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (-1,[4, 9]), (1,[0, 4]), (1,[8]), ((-449/1000),[])]
namespace CoordinateRelation40
def rel : Relation := Relation.quad (0,6,4,5) [7] false
end CoordinateRelation40
def factor40 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[7]), (1,[3, 6]), (-1,[0, 6])]
namespace CoordinateRelation41
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation41
def factor41 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
namespace CoordinateRelation42
def terms : SignedPoly := earSupportTerms (1,0,2,7,5) true (200817241/100000000)
end CoordinateRelation42
def factor42 : Polynomial := [((-41580/63001),[4, 9]), ((8493687000241/6300100000000),[5, 8]), ((-8493687000241/6300100000000),[4, 5]), ((41580/63001),[8]), ((200817241/100000000),[0, 4]), ((-200817241/100000000),[0, 8])]
namespace CoordinateRelation43
def terms : SignedPoly := earSupportTerms (1,0,2,7,5) true (200817241/100000000)
end CoordinateRelation43
def factor43 : Polynomial := [((-156600341/100000000),[4, 5]), ((156600341/100000000),[0, 4]), ((200817241/100000000),[5, 8]), ((-200817241/100000000),[0, 8])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state70, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨12, true, (301753/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((301753/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨34, true, (517129/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((517129/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (711273/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((711273/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (253179/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((253179/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (435811/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((435811/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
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
  · have he := hb (⟨235, true, (429057/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((429057/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (224079/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((224079/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨258, true, (437181/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((437181/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, true, (20029/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((20029/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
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
  · have he := hb (⟨149, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨26, false, (112327/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,6)) ≤ (((112327/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (128657/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((128657/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (32277/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((32277/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨456, true, (296079/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((296079/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (115873/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((115873/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (50303/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((50303/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨27, true, (316959/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((316959/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (244399/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((244399/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (136859/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((136859/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (165347/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((165347/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, false, (632469/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((632469/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (3159/8000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((3159/8000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation38.terms (by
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
      norm_num [CoordinateRelation38.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation38.terms) hs (by decide +kernel) hr
    unfold factor38
    norm_num [CoordinateRelation38.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,2,7,5) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (0,6,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation40.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation40.rel.index facts true).getD [] = (CoordinateRelation40.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation40.rel.terms) hs (by decide +kernel) hr
    unfold factor40
    norm_num [CoordinateRelation40.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation41.terms (by simpa [CoordinateRelation41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation41.terms) hs (by decide +kernel) hr
    unfold factor41
    norm_num [CoordinateRelation41.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 1 0 2 7 5 true (5493/10000) (5629/10000) (3049/10000) (200817241/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (1,0,2) true (5493/10000) (301753/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨12, true, (301753/1000000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,7) true (5629/10000) (316959/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨27, true, (316959/1000000)⟩) (by decide +kernel)))
      (square_floor hs (2,7,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨257, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation42.terms) hs (by decide +kernel) hr
    have hU := hb (⟨15, false, (41580/63001)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,5,1)) ≤ (((41580/63001):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (5,1,7)) :=
      Bracket.read_sound (b := (5,1,7)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (5,1,7)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor42
    norm_num [CoordinateRelation42.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 1 0 2 7 5 true (5493/10000) (5629/10000) (3049/10000) (200817241/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (1,0,2) true (5493/10000) (301753/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨12, true, (301753/1000000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,7) true (5629/10000) (316959/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨27, true, (316959/1000000)⟩) (by decide +kernel)))
      (square_floor hs (2,7,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨257, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation43.terms) hs (by decide +kernel) hr
    have hU := hb (⟨157, false, (442169/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,1,7)) ≤ (((442169/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,5,1)) :=
      Bracket.read_sound (b := (0,5,1)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,5,1)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor43
    norm_num [CoordinateRelation43.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]

def terminalBox : Box := [((50161/200000),(352237/1000000)), ((20037/50000),(223719/500000)), ((829797/1000000),(215289/250000)), ((3737/5000),(831387/1000000)), ((3737/5000),(831387/1000000)), ((3737/5000),(434311/500000)), ((77527/500000),(19777/100000)), ((278057/1000000),(333807/1000000)), ((582833/1000000),(42923/62500)), ((120519/200000),(48897/62500)), ((48693/50000),1), ((100497/500000),(324403/1000000)), ((149477/1000000),(28951/62500)), ((809617/1000000),1)]

def box0 : Box := [((31/251),(352237/1000000)), ((20037/50000),(31657/55000)), ((62143/100000),(220/251)), ((629863/1000000),(220/251)), ((23343/55000),(220/251)), ((647763/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((761881/1000000),1), ((31/251),(370137/1000000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(352237/1000000)⟩, ⟨0,1,true,(20037/50000)⟩, ⟨0,5,true,(647763/1000000)⟩, ⟨1,3,true,(540363/1000000)⟩, ⟨2,2,true,(62143/100000)⟩, ⟨3,3,true,(629863/1000000)⟩, ⟨3,11,false,(370137/1000000)⟩, ⟨4,10,true,(761881/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(352237/1000000)), ((20037/50000),(223719/500000)), ((829797/1000000),(220/251)), ((629863/1000000),(220/251)), ((23343/55000),(84337/100000)), ((647763/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((842549/1000000),1), ((195479/1000000),(370137/1000000)), ((31/251),(31657/55000)), ((124371/200000),1)]
def cutGroup1 : List Cut := [⟨5,13,true,(124371/200000)⟩, ⟨6,2,true,(325999/500000)⟩, ⟨6,11,true,(195479/1000000)⟩, ⟨7,1,false,(223719/500000)⟩, ⟨7,2,true,(829797/1000000)⟩, ⟨8,10,true,(395021/500000)⟩, ⟨9,10,true,(842549/1000000)⟩, ⟨10,4,false,(84337/100000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(352237/1000000)), ((20037/50000),(223719/500000)), ((829797/1000000),(10793/12500)), ((148377/200000),(220/251)), ((23343/55000),(84337/100000)), ((647763/1000000),(870809/1000000)), ((31/251),(220/251)), ((31/251),(402139/500000)), ((31/251),(220/251)), ((31/251),(220/251)), ((48693/50000),1), ((195479/1000000),(41261/125000)), ((31/251),(31657/55000)), ((809617/1000000),1)]
def cutGroup2 : List Cut := [⟨11,2,false,(10793/12500)⟩, ⟨11,3,true,(148377/200000)⟩, ⟨11,10,true,(48693/50000)⟩, ⟨11,11,false,(41261/125000)⟩, ⟨12,13,true,(752387/1000000)⟩, ⟨13,5,false,(870809/1000000)⟩, ⟨13,13,true,(809617/1000000)⟩, ⟨14,7,false,(402139/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(352237/1000000)), ((20037/50000),(223719/500000)), ((829797/1000000),(10793/12500)), ((148377/200000),(220/251)), ((23343/55000),(84337/100000)), ((647763/1000000),(870809/1000000)), ((77527/500000),(356673/1000000)), ((278057/1000000),(481397/1000000)), ((31/251),(220/251)), ((528201/1000000),(220/251)), ((48693/50000),1), ((195479/1000000),(41261/125000)), ((31/251),(31657/55000)), ((809617/1000000),1)]
def cutGroup3 : List Cut := [⟨15,7,true,(278057/1000000)⟩, ⟨16,6,false,(263023/500000)⟩, ⟨17,7,false,(620543/1000000)⟩, ⟨18,6,true,(77527/500000)⟩, ⟨19,6,false,(356673/1000000)⟩, ⟨19,7,false,(481397/1000000)⟩, ⟨20,9,true,(18531/50000)⟩, ⟨21,9,true,(528201/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(352237/1000000)), ((20037/50000),(223719/500000)), ((829797/1000000),(10793/12500)), ((148377/200000),(220/251)), ((23343/55000),(831387/1000000)), ((185897/250000),(870809/1000000)), ((77527/500000),(19777/100000)), ((278057/1000000),(45149/125000)), ((110629/250000),(4749/6250)), ((528201/1000000),(48897/62500)), ((48693/50000),1), ((195479/1000000),(41261/125000)), ((31/251),(31657/55000)), ((809617/1000000),1)]
def cutGroup4 : List Cut := [⟨22,8,false,(799037/1000000)⟩, ⟨23,8,true,(110629/250000)⟩, ⟨24,9,false,(48897/62500)⟩, ⟨25,5,true,(185897/250000)⟩, ⟨25,6,false,(19777/100000)⟩, ⟨25,7,false,(45149/125000)⟩, ⟨26,8,false,(4749/6250)⟩, ⟨27,4,false,(831387/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((246453/1000000),(352237/1000000)), ((20037/50000),(223719/500000)), ((829797/1000000),(215289/250000)), ((3737/5000),(870809/1000000)), ((23343/55000),(831387/1000000)), ((185897/250000),(870809/1000000)), ((77527/500000),(19777/100000)), ((278057/1000000),(45149/125000)), ((253123/500000),(4749/6250)), ((120519/200000),(48897/62500)), ((48693/50000),1), ((100497/500000),(324403/1000000)), ((31/251),(31657/55000)), ((809617/1000000),1)]
def cutGroup5 : List Cut := [⟨28,0,true,(246453/1000000)⟩, ⟨29,8,true,(253123/500000)⟩, ⟨30,9,true,(120519/200000)⟩, ⟨31,3,false,(870809/1000000)⟩, ⟨32,11,true,(100497/500000)⟩, ⟨33,2,false,(215289/250000)⟩, ⟨33,3,true,(3737/5000)⟩, ⟨33,11,false,(324403/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((246453/1000000),(352237/1000000)), ((20037/50000),(223719/500000)), ((829797/1000000),(215289/250000)), ((3737/5000),(831387/1000000)), ((3737/5000),(831387/1000000)), ((185897/250000),(434311/500000)), ((77527/500000),(19777/100000)), ((278057/1000000),(45149/125000)), ((253123/500000),(42923/62500)), ((120519/200000),(48897/62500)), ((48693/50000),1), ((100497/500000),(324403/1000000)), ((149477/1000000),(28951/62500)), ((809617/1000000),1)]
def cutGroup6 : List Cut := [⟨34,3,false,(434311/500000)⟩, ⟨34,4,true,(122919/250000)⟩, ⟨34,12,false,(28951/62500)⟩, ⟨35,5,false,(434311/500000)⟩, ⟨36,12,true,(149477/1000000)⟩, ⟨37,3,false,(831387/1000000)⟩, ⟨37,4,true,(3737/5000)⟩, ⟨38,8,false,(42923/62500)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨39,8,true,(524097/1000000)⟩, ⟨40,0,true,(50161/200000)⟩, ⟨40,7,false,(333807/1000000)⟩, ⟨41,5,true,(3737/5000)⟩, ⟨42,8,true,(271629/500000)⟩, ⟨43,8,true,(582833/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state70, e.Holds (areaVars W)) :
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
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state70, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor0.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor0 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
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
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  exact coordinate_false p hs hstate70

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rppmpp
