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
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rppmpp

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

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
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

def seeds : List Endpoint := [⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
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
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [[(-1,[23, 125]), (1,[25, 123]), (-1,[12, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,4,1,6⟩
def clause : Clause := [[(-1,[24, 126]), (1,[12, 246]), (-1,[26, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,5,1,7⟩
def clause : Clause := [[(1,[25, 127]), (-1,[12, 257]), (-1,[27, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,1,6⟩
def clause : Clause := [[(1,[35, 156]), (-1,[15, 356]), (-1,[56, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 1 0 3 4 6
def clause : Clause := [[(-1,[34, 126]), (1,[346, 12]), (-1,[46, 123]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 1 0 3 5 8
def clause : Clause := [[(1,[35, 128]), (-1,[358, 12]), (-1,[58, 123]), (-1,[38, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 1 0 3 6 7
def clause : Clause := [[(-1,[36, 127]), (1,[367, 12]), (-1,[67, 123]), (-1,[37, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(-1,[46, 128]), (1,[468, 12]), (-1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 1 0 6 7 8
def clause : Clause := [[(-1,[67, 128]), (1,[678, 12]), (-1,[78, 126]), (-1,[68, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(-1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[(0,5,1)]),(-1,[(0,2,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := earSupportTerms (1,5,4,6,0) false (1399489/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨0,2,4,1,6⟩
def clause : Clause := [[(1,[24, 16]), (-1,[12, 46]), (-1,[26, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨5,3,1,6,7⟩
def clause : Clause := [[(-1,[135, 567]), (1,[356, 157]), (-1,[357, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (1,[136, 25]), (-1,[126, 35]), (-1,[236, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 0 5 2 3 1 8
def clause : Clause := [[(-1,[123, 58]), (-1,[138, 25]), (1,[128, 35]), (-1,[238, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 0 8 3 4 5 6
def clause : Clause := [[(-1,[345, 68]), (-1,[456, 38]), (-1,[356, 48]), (1,[346, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 2 3 0 4 5 8
def clause : Clause := [[(-1,[45, 238]), (1,[458, 23]), (1,[58, 234]), (-1,[48, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 2 6 0 3 4 1
def clause : Clause := [[(-1,[34, 126]), (-1,[134, 26]), (-1,[14, 236]), (1,[13, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 2 6 0 3 1 7
def clause : Clause := [[(1,[13, 267]), (-1,[137, 26]), (-1,[17, 236]), (-1,[37, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (1,[247, 35]), (-1,[47, 235]), (-1,[27, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 7 8 0 2 3 5
def clause : Clause := [[(-1,[23, 578]), (-1,[235, 78]), (1,[35, 278]), (-1,[25, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [[(1,[23]), (1,[35]), (-1,[25]), (-1,[235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [[(1,[23]), (1,[13]), (-1,[12]), (-1,[123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [[(1,[12]), (-1,[16]), (-1,[26]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [[(-1,[26]), (-1,[67]), (1,[27]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 1 6 0 2 5 8
def clause : Clause := [[(1,[25, 168]), (-1,[258, 16]), (-1,[58, 126]), (-1,[28, 156])]]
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
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 3 5 0 2 1 8
def clause : Clause := [[(-1,[12, 358]), (1,[128, 35]), (-1,[18, 235]), (-1,[28, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 0 5 2 1 6 8
def clause : Clause := [[(-1,[126, 58]), (1,[168, 25]), (-1,[268, 15]), (-1,[128, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.supportPent (0,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨0,1,6,7,8⟩
def clause : Clause := [[(1,[16, 78]), (-1,[17, 68]), (-1,[18, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 4 8 0 2 3 5
def clause : Clause := [[(1,[23, 458]), (-1,[235, 48]), (1,[35, 248]), (-1,[25, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C31.terms (by simpa [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.1) (by decide +kernel),
    signed_clause hs C32.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C33.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C34.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval]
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
    signed_clause hs C36.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C37.terms (by
      have hS := p.triangle_spread (i := 3) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    signed_clause hs C65.terms (by simpa [C65.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 55, 31], ⟨16, false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [5, 49, 40], ⟨468, false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [60, 47, 58, 54, 9], ⟨25, true, (153241/500000)⟩⟩, ⟨.polynomial 2, [61, 48, 59, 55, 14], ⟨13, true, (9161/31250)⟩⟩, ⟨.polynomial 3, [56, 45, 0, 47, 10], ⟨15, true, (109379/1000000)⟩⟩, ⟨.polynomial 4, [54, 44, 53, 49, 9], ⟨56, true, (120173/1000000)⟩⟩, ⟨.polynomial 5, [64, 39, 62, 43, 17], ⟨123, true, (9167/62500)⟩⟩, ⟨.polynomial 6, [64, 38, 62, 41, 17], ⟨246, true, (75469/500000)⟩⟩]
def state0 : List Endpoint := [⟨246, true, (75469/500000)⟩, ⟨123, true, (9167/62500)⟩, ⟨56, true, (120173/1000000)⟩, ⟨15, true, (109379/1000000)⟩, ⟨13, true, (9161/31250)⟩, ⟨25, true, (153241/500000)⟩, ⟨468, false, (566989/1000000)⟩, ⟨16, false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [64, 40, 62, 41, 19], ⟨127, true, (8699/62500)⟩⟩, ⟨.polynomial 8, [67, 33, 61, 44, 11], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 9, [7, 35, 62, 42, 12], ⟨57, true, (123567/1000000)⟩⟩, ⟨.polynomial 10, [6, 37, 5, 38, 19], ⟨156, true, (93007/1000000)⟩⟩, ⟨.polynomial 11, [2, 32, 56, 40, 16], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 12, [50, 60, 38, 70, 45, 66, 18], ⟨237, true, (112813/1000000)⟩⟩, ⟨.polynomial 13, [67, 45, 62, 7, 65, 48, 24], ⟨346, true, (182411/1000000)⟩⟩, ⟨.polynomial 14, [2, 71, 59, 8, 5, 48, 23], ⟨128, true, (87549/500000)⟩⟩]
def state1 : List Endpoint := [⟨128, true, (87549/500000)⟩, ⟨346, true, (182411/1000000)⟩, ⟨237, true, (112813/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨156, true, (93007/1000000)⟩, ⟨57, true, (123567/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨127, true, (8699/62500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [67, 7, 56, 9, 66, 47, 26], ⟨367, true, (60603/500000)⟩⟩, ⟨.polynomial 16, [65, 1, 56, 51, 63, 48, 27], ⟨468, true, (188511/1000000)⟩⟩, ⟨.polynomial 17, [58, 2, 56, 49, 57, 9, 28], ⟨678, true, (63653/500000)⟩⟩, ⟨.polynomial 18, [71, 50, 46, 74, 14, 55, 26], ⟨256, true, (17301/100000)⟩⟩, ⟨.polynomial 19, [47, 74, 15, 6, 16, 52, 28], ⟨127, true, (4507/25000)⟩⟩, ⟨.polynomial 20, [79, 9, 58, 63, 73, 52, 32], ⟨136, true, (143679/1000000)⟩⟩, ⟨.polynomial 21, [77, 70, 14], ⟨24, true, (168469/500000)⟩⟩, ⟨.polynomial 22, [78, 17, 3], ⟨25, true, (386183/1000000)⟩⟩]
def state2 : List Endpoint := [⟨25, true, (386183/1000000)⟩, ⟨24, true, (168469/500000)⟩, ⟨136, true, (143679/1000000)⟩, ⟨127, true, (4507/25000)⟩, ⟨256, true, (17301/100000)⟩, ⟨678, true, (63653/500000)⟩, ⟨468, true, (188511/1000000)⟩, ⟨367, true, (60603/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [75, 72, 9], ⟨34, true, (368411/1000000)⟩⟩, ⟨.polynomial 24, [76, 67, 3], ⟨13, true, (329679/1000000)⟩⟩, ⟨.polynomial 25, [77, 66, 9], ⟨37, true, (153603/500000)⟩⟩, ⟨.polynomial 26, [74, 16, 48], ⟨45, true, (309567/1000000)⟩⟩, ⟨.polynomial 27, [76, 67, 10], ⟨48, true, (374511/1000000)⟩⟩, ⟨.polynomial 28, [69, 68, 10], ⟨78, true, (156653/500000)⟩⟩, ⟨.polynomial 29, [16, 62, 55], ⟨235, true, (298813/1000000)⟩⟩, ⟨.polynomial 30, [0, 32], ⟨234, true, (97267/1000000)⟩⟩]
def state3 : List Endpoint := [⟨234, true, (97267/1000000)⟩, ⟨235, true, (298813/1000000)⟩, ⟨78, true, (156653/500000)⟩, ⟨48, true, (374511/1000000)⟩, ⟨45, true, (309567/1000000)⟩, ⟨37, true, (153603/500000)⟩, ⟨13, true, (329679/1000000)⟩, ⟨34, true, (368411/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [88], ⟨15, true, (279/1000)⟩⟩, ⟨.polynomial 32, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 33, [], ⟨458, false, (249/1000)⟩⟩, ⟨.polynomial 34, [], ⟨19, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [47, 16, 30, 91, 26, 71, 23], ⟨368, true, (94689/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [47, 68, 79, 92, 14, 71], ⟨246, true, (163371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [48, 69, 80, 93, 13, 6, 67], ⟨346, true, (14103/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [49, 70, 81, 94, 91, 8, 66], ⟨356, true, (102641/250000)⟩⟩]
def state4 : List Endpoint := [⟨356, true, (102641/250000)⟩, ⟨346, true, (14103/62500)⟩, ⟨246, true, (163371/1000000)⟩, ⟨368, true, (94689/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨356, true, (102641/250000)⟩, ⟨346, true, (14103/62500)⟩, ⟨246, true, (163371/1000000)⟩, ⟨368, true, (94689/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨235, true, (298813/1000000)⟩, ⟨78, true, (156653/500000)⟩, ⟨48, true, (374511/1000000)⟩, ⟨45, true, (309567/1000000)⟩, ⟨37, true, (153603/500000)⟩, ⟨13, true, (329679/1000000)⟩, ⟨25, true, (386183/1000000)⟩, ⟨127, true, (4507/25000)⟩, ⟨256, true, (17301/100000)⟩, ⟨237, true, (112813/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨57, true, (123567/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨56, true, (120173/1000000)⟩, ⟨468, false, (566989/1000000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 19, 20, 26, 27, 29, 30, 34, 38, 39, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 67, 68, 69, 70, 71, 72, 74, 75, 79, 80, 82, 84, 87, 88, 91, 92, 95, 96, 98] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [33, 52, 58, 64, 12, 17, 46], ⟨367, true, (28643/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [34, 53, 59, 65, 20, 54, 39], ⟨567, true, (99559/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [33, 2, 23, 64, 12, 51, 45], ⟨468, true, (7027/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [34, 3, 24, 65, 62, 21], ⟨568, true, (169239/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [33, 48, 23, 64, 24, 53, 22], ⟨378, true, (47101/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [33, 2, 61, 66, 16, 64], ⟨56, true, (30987/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [34, 3, 62, 67, 37, 57, 24], ⟨356, false, (79083/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,8, false⟩, [35, 4, 63, 68, 34, 50], ⟨568, false, (1297/2000)⟩⟩]
def state5 : List Endpoint := [⟨568, false, (1297/2000)⟩, ⟨356, false, (79083/125000)⟩, ⟨56, true, (30987/250000)⟩, ⟨378, true, (47101/500000)⟩, ⟨568, true, (169239/500000)⟩, ⟨468, true, (7027/31250)⟩, ⟨567, true, (99559/1000000)⟩, ⟨367, true, (28643/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [35, 4, 64, 2, 74, 16, 63], ⟨236, true, (114837/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [36, 45, 18, 28, 75, 17, 64], ⟨237, true, (20821/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [36, 57, 63, 0, 24, 73], ⟨57, true, (133411/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,1, true⟩, [37, 58, 64, 1, 76, 24, 18], ⟨17, true, (285259/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,6, true⟩, [36, 50, 58, 59, 3, 28, 64], ⟨267, true, (51903/500000)⟩⟩, ⟨.polynomial 35, [20, 36], ⟨156, true, (229677/1000000)⟩⟩, ⟨.polynomial 36, [71, 12], ⟨35, true, (699409/1000000)⟩⟩, ⟨.polynomial 37, [72, 13], ⟨58, true, (699409/1000000)⟩⟩]
def state6 : List Endpoint := [⟨58, true, (699409/1000000)⟩, ⟨35, true, (699409/1000000)⟩, ⟨156, true, (229677/1000000)⟩, ⟨267, true, (51903/500000)⟩, ⟨17, true, (285259/1000000)⟩, ⟨57, true, (133411/1000000)⟩, ⟨237, true, (20821/125000)⟩, ⟨236, true, (114837/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 38, [80, 77, 18], ⟨24, true, (349371/1000000)⟩⟩, ⟨.polynomial 39, [81, 11, 33], ⟨25, true, (194979/500000)⟩⟩, ⟨.polynomial 40, [82, 75, 5], ⟨27, true, (144903/500000)⟩⟩, ⟨.polynomial 41, [81, 80, 20], ⟨34, true, (6432/15625)⟩⟩, ⟨.polynomial 42, [82, 77, 19], ⟨37, true, (65843/200000)⟩⟩, ⟨.polynomial 43, [81, 10, 65], ⟨45, true, (319411/1000000)⟩⟩, ⟨.polynomial 44, [82, 10, 64], ⟨14, true, (471259/1000000)⟩⟩, ⟨.polynomial 1, [84, 79, 20], ⟨48, true, (25679/62500)⟩⟩]
def state7 : List Endpoint := [⟨48, true, (25679/62500)⟩, ⟨14, true, (471259/1000000)⟩, ⟨45, true, (319411/1000000)⟩, ⟨37, true, (65843/200000)⟩, ⟨34, true, (6432/15625)⟩, ⟨27, true, (144903/500000)⟩, ⟨25, true, (194979/500000)⟩, ⟨24, true, (349371/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 45, [14, 77, 71], ⟨235, true, (44071/125000)⟩⟩, ⟨.polynomial 46, [69, 65, 23], ⟨456, true, (285559/1000000)⟩⟩, ⟨.polynomial 47, [91, 87, 90, 3, 61], ⟨16, true, (101121/1000000)⟩⟩, ⟨.polynomial 4, [5, 83, 88, 11, 55], ⟨56, true, (15729/125000)⟩⟩, ⟨.polynomial 48, [94, 76, 41, 3, 59], ⟨123, true, (35529/200000)⟩⟩, ⟨.polynomial 8, [95, 47, 14, 84, 55], ⟨38, true, (98451/1000000)⟩⟩, ⟨.polynomial 9, [12, 77, 15, 83, 56], ⟨57, true, (26909/200000)⟩⟩, ⟨.polynomial 49, [79, 29, 78, 17, 24], ⟨157, true, (2011/20000)⟩⟩]
def state8 : List Endpoint := [⟨157, true, (2011/20000)⟩, ⟨57, true, (26909/200000)⟩, ⟨38, true, (98451/1000000)⟩, ⟨123, true, (35529/200000)⟩, ⟨56, true, (15729/125000)⟩, ⟨16, true, (101121/1000000)⟩, ⟨456, true, (285559/1000000)⟩, ⟨235, true, (44071/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 11, [2, 75, 16, 81, 60], ⟨358, true, (49271/500000)⟩⟩, ⟨.polynomial 50, [4, 5, 85, 18, 24, 40, 67], ⟨136, true, (86549/500000)⟩⟩, ⟨.polynomial 51, [5, 18, 79, 16, 89, 41, 65], ⟨128, true, (212733/1000000)⟩⟩, ⟨.polynomial 52, [1, 19, 38, 42, 80, 7, 66], ⟨168, true, (181617/1000000)⟩⟩, ⟨.polynomial 53, [87, 92, 10, 6, 36, 12, 63], ⟨346, true, (118817/500000)⟩⟩, ⟨.polynomial 54, [15, 92, 13, 12, 42, 43, 64], ⟨234, true, (64211/500000)⟩⟩, ⟨.polynomial 15, [100, 53, 95, 9, 17, 90, 71], ⟨367, true, (73723/500000)⟩⟩, ⟨.polynomial 16, [100, 4, 95, 93, 15, 91, 72], ⟨468, true, (112441/500000)⟩⟩]
def state9 : List Endpoint := [⟨468, true, (112441/500000)⟩, ⟨367, true, (73723/500000)⟩, ⟨234, true, (64211/500000)⟩, ⟨346, true, (118817/500000)⟩, ⟨168, true, (181617/1000000)⟩, ⟨128, true, (212733/1000000)⟩, ⟨136, true, (86549/500000)⟩, ⟨358, true, (49271/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨468, true, (112441/500000)⟩, ⟨367, true, (73723/500000)⟩, ⟨234, true, (64211/500000)⟩, ⟨346, true, (118817/500000)⟩, ⟨168, true, (181617/1000000)⟩, ⟨128, true, (212733/1000000)⟩, ⟨358, true, (49271/500000)⟩, ⟨157, true, (2011/20000)⟩, ⟨57, true, (26909/200000)⟩, ⟨38, true, (98451/1000000)⟩, ⟨56, true, (15729/125000)⟩, ⟨16, true, (101121/1000000)⟩, ⟨235, true, (44071/125000)⟩, ⟨14, true, (471259/1000000)⟩, ⟨37, true, (65843/200000)⟩, ⟨34, true, (6432/15625)⟩, ⟨27, true, (144903/500000)⟩, ⟨25, true, (194979/500000)⟩, ⟨24, true, (349371/1000000)⟩, ⟨58, true, (699409/1000000)⟩, ⟨35, true, (699409/1000000)⟩, ⟨156, true, (229677/1000000)⟩, ⟨17, true, (285259/1000000)⟩, ⟨237, true, (20821/125000)⟩, ⟨236, true, (114837/1000000)⟩, ⟨568, false, (1297/2000)⟩, ⟨378, true, (47101/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨78, true, (156653/500000)⟩, ⟨13, true, (329679/1000000)⟩, ⟨127, true, (4507/25000)⟩, ⟨468, false, (566989/1000000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 32, 35, 44, 45, 46, 47, 49, 53, 55, 62, 63, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 100, 101, 102, 104, 105, 106] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 17, [64, 5, 31, 60, 63, 33, 43], ⟨678, true, (151561/1000000)⟩⟩, ⟨.polynomial 55, [16, 61, 59, 69, 14, 25, 41], ⟨246, true, (199809/1000000)⟩⟩, ⟨.polynomial 18, [22, 62, 58, 70, 32, 26, 42], ⟨256, true, (41381/200000)⟩⟩, ⟨.polynomial 56, [57, 71, 25, 27, 17, 63, 43], ⟨267, true, (109129/1000000)⟩⟩, ⟨.polynomial 19, [60, 20, 34, 27, 36, 65, 45], ⟨127, true, (228331/1000000)⟩⟩, ⟨.polynomial 57, [23, 60, 70, 17, 21, 64, 46], ⟨247, true, (23063/200000)⟩⟩, ⟨.polynomial 20, [76, 27, 18, 17, 26, 66, 50], ⟨136, true, (88447/500000)⟩⟩, ⟨.polynomial 58, [77, 53, 19, 38, 24, 33, 48], ⟨278, true, (35561/200000)⟩⟩]
def state10 : List Endpoint := [⟨278, true, (35561/200000)⟩, ⟨136, true, (88447/500000)⟩, ⟨247, true, (23063/200000)⟩, ⟨127, true, (228331/1000000)⟩, ⟨267, true, (109129/1000000)⟩, ⟨256, true, (41381/200000)⟩, ⟨246, true, (199809/1000000)⟩, ⟨678, true, (151561/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 59, [37, 25, 49], ⟨235, false, (735537/1000000)⟩⟩, ⟨.polynomial 60, [38, 78, 49], ⟨123, false, (62999/100000)⟩⟩, ⟨.polynomial 21, [78, 76, 8], ⟨24, true, (385809/1000000)⟩⟩, ⟨.polynomial 22, [79, 21, 8], ⟨25, true, (425737/1000000)⟩⟩, ⟨.polynomial 61, [80, 23, 72], ⟨12, true, (287121/1000000)⟩⟩, ⟨.polynomial 62, [81, 77, 9], ⟨27, true, (295129/1000000)⟩⟩, ⟨.polynomial 23, [81, 80, 17], ⟨34, true, (211817/500000)⟩⟩, ⟨.polynomial 25, [82, 79, 16], ⟨37, true, (166723/500000)⟩⟩]
def state11 : List Endpoint := [⟨37, true, (166723/500000)⟩, ⟨34, true, (211817/500000)⟩, ⟨27, true, (295129/1000000)⟩, ⟨12, true, (287121/1000000)⟩, ⟨25, true, (425737/1000000)⟩, ⟨24, true, (385809/1000000)⟩, ⟨123, false, (62999/100000)⟩, ⟨235, false, (735537/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 26, [81, 24, 69], ⟨45, true, (64109/200000)⟩⟩, ⟨.polynomial 27, [83, 80, 17], ⟨48, true, (205441/500000)⟩⟩, ⟨.polynomial 63, [29, 81, 22], ⟨18, true, (187869/500000)⟩⟩, ⟨.polynomial 28, [83, 82, 18], ⟨78, true, (337561/1000000)⟩⟩, ⟨.polynomial 64, [81, 12, 66], ⟨258, true, (72761/200000)⟩⟩, ⟨.polynomial 65, [11], ⟨234, false, (62999/100000)⟩⟩, ⟨.polynomial 31, [9], ⟨15, true, (287121/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [68, 21, 89, 91, 10, 36], ⟨16, true, (12777/125000)⟩⟩]
def state12 : List Endpoint := [⟨16, true, (12777/125000)⟩, ⟨15, true, (287121/1000000)⟩, ⟨234, false, (62999/100000)⟩, ⟨258, true, (72761/200000)⟩, ⟨78, true, (337561/1000000)⟩, ⟨18, true, (187869/500000)⟩, ⟨48, true, (205441/500000)⟩, ⟨45, true, (64109/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [67, 84, 0, 92, 10, 19], ⟨267, true, (112323/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [68, 85, 1, 93, 10, 27, 83], ⟨346, true, (255283/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [69, 86, 2, 94, 46, 38, 82], ⟨356, true, (44241/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [70, 87, 3, 95, 11, 50, 81], ⟨367, true, (32389/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [71, 88, 4, 96, 36, 89, 35], ⟨567, true, (51767/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [70, 2, 39, 96, 11, 86, 81], ⟨468, true, (5069/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [71, 3, 40, 97, 49, 36], ⟨568, true, (367173/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [70, 84, 39, 96, 40, 88, 37], ⟨378, true, (94481/1000000)⟩⟩]
def state13 : List Endpoint := [⟨378, true, (94481/1000000)⟩, ⟨568, true, (367173/1000000)⟩, ⟨468, true, (5069/20000)⟩, ⟨567, true, (51767/500000)⟩, ⟨367, true, (32389/200000)⟩, ⟨356, true, (44241/100000)⟩, ⟨346, true, (255283/1000000)⟩, ⟨267, true, (112323/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨378, true, (94481/1000000)⟩, ⟨568, true, (367173/1000000)⟩, ⟨468, true, (5069/20000)⟩, ⟨567, true, (51767/500000)⟩, ⟨367, true, (32389/200000)⟩, ⟨356, true, (44241/100000)⟩, ⟨346, true, (255283/1000000)⟩, ⟨267, true, (112323/1000000)⟩, ⟨15, true, (287121/1000000)⟩, ⟨234, false, (62999/100000)⟩, ⟨258, true, (72761/200000)⟩, ⟨78, true, (337561/1000000)⟩, ⟨18, true, (187869/500000)⟩, ⟨45, true, (64109/200000)⟩, ⟨12, true, (287121/1000000)⟩, ⟨25, true, (425737/1000000)⟩, ⟨24, true, (385809/1000000)⟩, ⟨235, false, (735537/1000000)⟩, ⟨136, true, (88447/500000)⟩, ⟨247, true, (23063/200000)⟩, ⟨127, true, (228331/1000000)⟩, ⟨256, true, (41381/200000)⟩, ⟨168, true, (181617/1000000)⟩, ⟨358, true, (49271/500000)⟩, ⟨57, true, (26909/200000)⟩, ⟨38, true, (98451/1000000)⟩, ⟨235, true, (44071/125000)⟩, ⟨14, true, (471259/1000000)⟩, ⟨58, true, (699409/1000000)⟩, ⟨35, true, (699409/1000000)⟩, ⟨568, false, (1297/2000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨468, false, (566989/1000000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 19, 20, 21, 23, 25, 26, 27, 29, 36, 38, 40, 41, 44, 45, 51, 52, 57, 59, 60, 61, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [38, 2, 61, 64, 13, 28], ⟨56, true, (31493/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [39, 3, 62, 65, 28, 13], ⟨16, true, (10461/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [40, 4, 63, 66, 42, 59, 25], ⟨356, false, (316281/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [40, 4, 64, 2, 70, 29, 63], ⟨236, true, (120541/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [41, 48, 15, 28, 71, 30, 64], ⟨237, true, (96483/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [22, 58, 64, 0, 20, 34], ⟨57, true, (142261/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [42, 57, 65, 25, 20, 33, 14], ⟨17, true, (311939/1000000)⟩⟩, ⟨.polynomial 35, [15, 42], ⟨156, true, (118181/500000)⟩⟩]
def state14 : List Endpoint := [⟨156, true, (118181/500000)⟩, ⟨17, true, (311939/1000000)⟩, ⟨57, true, (142261/1000000)⟩, ⟨237, true, (96483/500000)⟩, ⟨236, true, (120541/1000000)⟩, ⟨356, false, (316281/500000)⟩, ⟨16, true, (10461/100000)⟩, ⟨56, true, (31493/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 36, [70, 11], ⟨35, true, (87923/125000)⟩⟩, ⟨.polynomial 37, [71, 12], ⟨58, true, (87923/125000)⟩⟩, ⟨.polynomial 39, [76, 9, 31], ⟨25, true, (425877/1000000)⟩⟩, ⟨.polynomial 40, [77, 73, 18], ⟨27, true, (298323/1000000)⟩⟩, ⟨.polynomial 41, [77, 76, 18], ⟨34, true, (441283/1000000)⟩⟩, ⟨.polynomial 66, [78, 11, 31], ⟨13, true, (46813/125000)⟩⟩, ⟨.polynomial 42, [79, 76, 18], ⟨37, true, (69589/200000)⟩⟩, ⟨.polynomial 43, [78, 9, 66], ⟨45, true, (328261/1000000)⟩⟩]
def state15 : List Endpoint := [⟨45, true, (328261/1000000)⟩, ⟨37, true, (69589/200000)⟩, ⟨13, true, (46813/125000)⟩, ⟨34, true, (441283/1000000)⟩, ⟨27, true, (298323/1000000)⟩, ⟨25, true, (425877/1000000)⟩, ⟨58, true, (87923/125000)⟩, ⟨35, true, (87923/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 44, [79, 9, 65], ⟨14, true, (497939/1000000)⟩⟩, ⟨.polynomial 1, [81, 78, 19], ⟨48, true, (8789/20000)⟩⟩, ⟨.polynomial 67, [16, 79, 40], ⟨18, true, (379227/1000000)⟩⟩, ⟨.polynomial 45, [14, 78, 72], ⟨235, true, (189483/500000)⟩⟩, ⟨.polynomial 46, [71, 67, 23], ⟨456, true, (144767/500000)⟩⟩, ⟨.polynomial 68, [88, 11, 10, 46, 61], ⟨28, true, (30617/250000)⟩⟩, ⟨.polynomial 4, [6, 83, 86, 12, 60], ⟨56, true, (15927/125000)⟩⟩, ⟨.polynomial 69, [6, 84, 87, 4, 61], ⟨16, true, (6771/62500)⟩⟩]
def state16 : List Endpoint := [⟨16, true, (6771/62500)⟩, ⟨56, true, (15927/125000)⟩, ⟨28, true, (30617/250000)⟩, ⟨456, true, (144767/500000)⟩, ⟨235, true, (189483/500000)⟩, ⟨18, true, (379227/1000000)⟩, ⟨48, true, (8789/20000)⟩, ⟨14, true, (497939/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 48, [91, 78, 10, 4, 64], ⟨123, true, (41391/200000)⟩⟩, ⟨.polynomial 8, [92, 48, 16, 85, 42], ⟨38, true, (50697/500000)⟩⟩, ⟨.polynomial 70, [1, 81, 86, 82, 35], ⟨138, true, (23301/250000)⟩⟩, ⟨.polynomial 9, [16, 80, 18, 86, 44], ⟨57, true, (142781/1000000)⟩⟩, ⟨.polynomial 49, [82, 31, 81, 20, 25], ⟨157, true, (13027/125000)⟩⟩, ⟨.polynomial 11, [3, 79, 19, 84, 67], ⟨358, true, (24849/250000)⟩⟩, ⟨.polynomial 51, [5, 20, 3, 19, 90, 38, 70], ⟨128, true, (30229/125000)⟩⟩, ⟨.polynomial 53, [88, 92, 10, 5, 36, 13, 68], ⟨346, true, (26841/100000)⟩⟩]
def state17 : List Endpoint := [⟨346, true, (26841/100000)⟩, ⟨128, true, (30229/125000)⟩, ⟨358, true, (24849/250000)⟩, ⟨157, true, (13027/125000)⟩, ⟨57, true, (142781/1000000)⟩, ⟨138, true, (23301/250000)⟩, ⟨38, true, (50697/500000)⟩, ⟨123, true, (41391/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 54, [16, 92, 14, 12, 64, 65, 69], ⟨234, true, (30819/200000)⟩⟩, ⟨.polynomial 15, [98, 53, 95, 8, 18, 91, 75], ⟨367, true, (33613/200000)⟩⟩, ⟨.polynomial 17, [96, 3, 45, 92, 95, 54, 76], ⟨678, true, (4333/25000)⟩⟩, ⟨.polynomial 55, [22, 93, 91, 101, 18, 31, 74], ⟨246, true, (212931/1000000)⟩⟩, ⟨.polynomial 18, [27, 94, 90, 102, 44, 32, 75], ⟨256, true, (1321/6250)⟩⟩, ⟨.polynomial 56, [89, 103, 30, 33, 22, 95, 76], ⟨267, true, (59553/500000)⟩⟩, ⟨.polynomial 19, [92, 26, 46, 33, 24, 97, 78], ⟨127, true, (123701/500000)⟩⟩, ⟨.polynomial 57, [55, 92, 102, 19, 27, 96, 79], ⟨247, true, (61591/500000)⟩⟩]
def state18 : List Endpoint := [⟨247, true, (61591/500000)⟩, ⟨127, true, (123701/500000)⟩, ⟨267, true, (59553/500000)⟩, ⟨256, true, (1321/6250)⟩, ⟨246, true, (212931/1000000)⟩, ⟨678, true, (4333/25000)⟩, ⟨367, true, (33613/200000)⟩, ⟨234, true, (30819/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨247, true, (61591/500000)⟩, ⟨127, true, (123701/500000)⟩, ⟨267, true, (59553/500000)⟩, ⟨256, true, (1321/6250)⟩, ⟨246, true, (212931/1000000)⟩, ⟨678, true, (4333/25000)⟩, ⟨367, true, (33613/200000)⟩, ⟨234, true, (30819/200000)⟩, ⟨346, true, (26841/100000)⟩, ⟨358, true, (24849/250000)⟩, ⟨157, true, (13027/125000)⟩, ⟨57, true, (142781/1000000)⟩, ⟨38, true, (50697/500000)⟩, ⟨16, true, (6771/62500)⟩, ⟨56, true, (15927/125000)⟩, ⟨28, true, (30617/250000)⟩, ⟨235, true, (189483/500000)⟩, ⟨48, true, (8789/20000)⟩, ⟨14, true, (497939/1000000)⟩, ⟨25, true, (425877/1000000)⟩, ⟨58, true, (87923/125000)⟩, ⟨35, true, (87923/125000)⟩, ⟨156, true, (118181/500000)⟩, ⟨237, true, (96483/500000)⟩, ⟨378, true, (94481/1000000)⟩, ⟨258, true, (72761/200000)⟩, ⟨78, true, (337561/1000000)⟩, ⟨568, false, (1297/2000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨468, false, (566989/1000000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 16, 17, 18, 20, 22, 23, 29, 30, 31, 32, 35, 40, 50, 51, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 20, [64, 22, 16, 13, 21, 55, 40], ⟨136, true, (93081/500000)⟩⟩, ⟨.polynomial 71, [26, 14, 21, 56, 16, 23, 41], ⟨168, true, (48469/250000)⟩⟩, ⟨.polynomial 58, [66, 43, 18, 28, 21, 26, 39], ⟨278, true, (50431/250000)⟩⟩, ⟨.polynomial 59, [33, 22, 40], ⟨235, false, (349809/500000)⟩⟩, ⟨.polynomial 21, [67, 65, 8], ⟨24, true, (398931/1000000)⟩⟩, ⟨.polynomial 22, [68, 19, 8], ⟨25, true, (13493/31250)⟩⟩, ⟨.polynomial 61, [69, 19, 61], ⟨12, true, (4599/15625)⟩⟩, ⟨.polynomial 62, [70, 66, 9], ⟨27, true, (152553/500000)⟩⟩]
def state19 : List Endpoint := [⟨27, true, (152553/500000)⟩, ⟨12, true, (4599/15625)⟩, ⟨25, true, (13493/31250)⟩, ⟨24, true, (398931/1000000)⟩, ⟨235, false, (349809/500000)⟩, ⟨278, true, (50431/250000)⟩, ⟨168, true, (48469/250000)⟩, ⟨136, true, (93081/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 23, [70, 69, 16], ⟨34, true, (45441/100000)⟩⟩, ⟨.polynomial 25, [71, 68, 15], ⟨37, true, (70813/200000)⟩⟩, ⟨.polynomial 26, [70, 21, 58], ⟨45, true, (328781/1000000)⟩⟩, ⟨.polynomial 72, [28, 45, 40], ⟨45, false, (137209/200000)⟩⟩, ⟨.polynomial 63, [25, 70, 10], ⟨18, true, (98803/250000)⟩⟩, ⟨.polynomial 28, [72, 71, 18], ⟨78, true, (8983/25000)⟩⟩, ⟨.polynomial 64, [70, 11, 55], ⟨258, true, (96931/250000)⟩⟩, ⟨.polynomial 31, [8], ⟨15, true, (4599/15625)⟩⟩]
def state20 : List Endpoint := [⟨15, true, (4599/15625)⟩, ⟨258, true, (96931/250000)⟩, ⟨78, true, (8983/25000)⟩, ⟨18, true, (98803/250000)⟩, ⟨45, false, (137209/200000)⟩, ⟨45, true, (328781/1000000)⟩, ⟨37, true, (70813/200000)⟩, ⟨34, true, (45441/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [55, 71, 29, 79, 7, 23, 69], ⟨346, true, (138271/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [56, 72, 30, 80, 38, 33, 68], ⟨356, true, (114583/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [57, 73, 31, 81, 8, 41, 67], ⟨367, true, (174007/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [58, 74, 32, 82, 30, 75, 29], ⟨567, true, (13261/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [57, 2, 34, 82, 37, 72, 67], ⟨468, true, (274163/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [58, 3, 35, 83, 41, 30], ⟨568, true, (382259/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [10, 70, 33, 82, 34, 74, 31], ⟨378, true, (23751/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [58, 2, 81, 84, 12, 43], ⟨56, true, (3187/25000)⟩⟩]
def state21 : List Endpoint := [⟨56, true, (3187/25000)⟩, ⟨378, true, (23751/250000)⟩, ⟨568, true, (382259/1000000)⟩, ⟨468, true, (274163/1000000)⟩, ⟨567, true, (13261/125000)⟩, ⟨367, true, (174007/1000000)⟩, ⟨356, true, (114583/250000)⟩, ⟨346, true, (138271/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [59, 3, 82, 85, 42, 11], ⟨16, true, (110311/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [60, 4, 83, 86, 62, 79, 34], ⟨356, false, (79057/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [60, 4, 84, 2, 90, 42, 83], ⟨236, true, (61671/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [61, 68, 13, 38, 91, 43, 84], ⟨237, true, (26279/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [24, 78, 84, 0, 22, 49], ⟨57, true, (9431/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [25, 79, 85, 1, 44, 41, 63], ⟨78, false, (38357/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [63, 78, 86, 30, 23, 48, 14], ⟨17, true, (160889/500000)⟩⟩, ⟨.polynomial 35, [15, 63], ⟨156, true, (121151/500000)⟩⟩]
def state22 : List Endpoint := [⟨156, true, (121151/500000)⟩, ⟨17, true, (160889/500000)⟩, ⟨78, false, (38357/62500)⟩, ⟨57, true, (9431/62500)⟩, ⟨237, true, (26279/125000)⟩, ⟨236, true, (61671/500000)⟩, ⟨356, false, (79057/125000)⟩, ⟨16, true, (110311/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨156, true, (121151/500000)⟩, ⟨17, true, (160889/500000)⟩, ⟨78, false, (38357/62500)⟩, ⟨57, true, (9431/62500)⟩, ⟨237, true, (26279/125000)⟩, ⟨236, true, (61671/500000)⟩, ⟨356, false, (79057/125000)⟩, ⟨16, true, (110311/1000000)⟩, ⟨56, true, (3187/25000)⟩, ⟨378, true, (23751/250000)⟩, ⟨468, true, (274163/1000000)⟩, ⟨567, true, (13261/125000)⟩, ⟨367, true, (174007/1000000)⟩, ⟨356, true, (114583/250000)⟩, ⟨346, true, (138271/500000)⟩, ⟨15, true, (4599/15625)⟩, ⟨258, true, (96931/250000)⟩, ⟨78, true, (8983/25000)⟩, ⟨27, true, (152553/500000)⟩, ⟨24, true, (398931/1000000)⟩, ⟨235, false, (349809/500000)⟩, ⟨168, true, (48469/250000)⟩, ⟨136, true, (93081/500000)⟩, ⟨127, true, (123701/500000)⟩, ⟨256, true, (1321/6250)⟩, ⟨358, true, (24849/250000)⟩, ⟨38, true, (50697/500000)⟩, ⟨568, false, (1297/2000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨468, false, (566989/1000000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 24, 27, 28, 30, 31, 33, 35, 41, 44, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 36, [59, 11], ⟨35, true, (352969/500000)⟩⟩, ⟨.polynomial 37, [60, 12], ⟨58, true, (352969/500000)⟩⟩, ⟨.polynomial 39, [65, 10, 26], ⟨25, true, (2699/6250)⟩⟩, ⟨.polynomial 0, [66, 10, 58], ⟨12, true, (296311/1000000)⟩⟩, ⟨.polynomial 41, [66, 65, 18], ⟨34, true, (231271/500000)⟩⟩, ⟨.polynomial 66, [67, 12, 27], ⟨13, true, (389473/1000000)⟩⟩, ⟨.polynomial 42, [68, 65, 18], ⟨37, true, (360007/1000000)⟩⟩, ⟨.polynomial 43, [67, 10, 55], ⟨45, true, (5264/15625)⟩⟩]
def state23 : List Endpoint := [⟨45, true, (5264/15625)⟩, ⟨37, true, (360007/1000000)⟩, ⟨13, true, (389473/1000000)⟩, ⟨34, true, (231271/500000)⟩, ⟨12, true, (296311/1000000)⟩, ⟨25, true, (2699/6250)⟩, ⟨58, true, (352969/500000)⟩, ⟨35, true, (352969/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 44, [68, 9, 54], ⟨14, true, (253889/500000)⟩⟩, ⟨.polynomial 1, [70, 67, 19], ⟨48, true, (460163/1000000)⟩⟩, ⟨.polynomial 67, [17, 68, 31], ⟨18, true, (397187/1000000)⟩⟩, ⟨.polynomial 45, [15, 67, 61], ⟨235, true, (49529/125000)⟩⟩, ⟨.polynomial 46, [60, 56, 23], ⟨456, true, (36511/125000)⟩⟩, ⟨.polynomial 68, [77, 11, 10, 39, 50], ⟨28, true, (124859/1000000)⟩⟩, ⟨.polynomial 69, [5, 72, 75, 3, 49], ⟨16, true, (11177/100000)⟩⟩, ⟨.polynomial 73, [18, 73, 13, 74, 17], ⟨56, true, (129841/1000000)⟩⟩]
def state24 : List Endpoint := [⟨56, true, (129841/1000000)⟩, ⟨16, true, (11177/100000)⟩, ⟨28, true, (124859/1000000)⟩, ⟨456, true, (36511/125000)⟩, ⟨235, true, (49529/125000)⟩, ⟨18, true, (397187/1000000)⟩, ⟨48, true, (460163/1000000)⟩, ⟨14, true, (253889/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 48, [80, 67, 10, 4, 53], ⟨123, true, (221099/1000000)⟩⟩, ⟨.polynomial 8, [81, 42, 16, 74, 37], ⟨38, true, (26763/250000)⟩⟩, ⟨.polynomial 74, [12, 70, 0, 71, 56], ⟨138, true, (48643/500000)⟩⟩, ⟨.polynomial 9, [16, 69, 18, 75, 39], ⟨57, true, (37811/250000)⟩⟩, ⟨.polynomial 49, [71, 31, 70, 20, 26], ⟨157, true, (106821/1000000)⟩⟩, ⟨.polynomial 11, [3, 68, 19, 73, 56], ⟨358, true, (10041/100000)⟩⟩, ⟨.polynomial 51, [5, 20, 3, 19, 79, 37, 59], ⟨128, true, (257237/1000000)⟩⟩, ⟨.polynomial 53, [77, 81, 10, 5, 36, 13, 57], ⟨346, true, (57881/200000)⟩⟩]
def state25 : List Endpoint := [⟨346, true, (57881/200000)⟩, ⟨128, true, (257237/1000000)⟩, ⟨358, true, (10041/100000)⟩, ⟨157, true, (106821/1000000)⟩, ⟨57, true, (37811/250000)⟩, ⟨138, true, (48643/500000)⟩, ⟨38, true, (26763/250000)⟩, ⟨123, true, (221099/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 54, [16, 81, 14, 12, 53, 54, 58], ⟨234, true, (21629/125000)⟩⟩, ⟨.polynomial 15, [87, 48, 84, 8, 18, 80, 64], ⟨367, true, (8889/50000)⟩⟩, ⟨.polynomial 17, [85, 3, 43, 81, 84, 49, 65], ⟨678, true, (185387/1000000)⟩⟩, ⟨.polynomial 55, [22, 82, 80, 90, 18, 32, 63], ⟨246, true, (109939/500000)⟩⟩, ⟨.polynomial 18, [27, 83, 79, 91, 43, 33, 64], ⟨256, true, (107143/500000)⟩⟩, ⟨.polynomial 56, [78, 92, 30, 34, 22, 84, 65], ⟨267, true, (123969/1000000)⟩⟩, ⟨.polynomial 19, [81, 48, 45, 34, 24, 86, 67], ⟨127, true, (129831/500000)⟩⟩, ⟨.polynomial 57, [50, 81, 91, 19, 49, 85, 68], ⟨247, true, (63681/500000)⟩⟩]
def state26 : List Endpoint := [⟨247, true, (63681/500000)⟩, ⟨127, true, (129831/500000)⟩, ⟨267, true, (123969/1000000)⟩, ⟨256, true, (107143/500000)⟩, ⟨246, true, (109939/500000)⟩, ⟨678, true, (185387/1000000)⟩, ⟨367, true, (8889/50000)⟩, ⟨234, true, (21629/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 75, [28, 10, 21, 20, 18, 83, 69], ⟨128, true, (136979/500000)⟩⟩, ⟨.polynomial 20, [97, 33, 21, 18, 32, 88, 73], ⟨136, true, (19199/100000)⟩⟩, ⟨.polynomial 71, [50, 19, 32, 89, 20, 34, 74], ⟨168, true, (201799/1000000)⟩⟩, ⟨.polynomial 58, [99, 76, 23, 52, 32, 44, 72], ⟨278, true, (219111/1000000)⟩⟩, ⟨.polynomial 59, [66, 33, 73], ⟨235, false, (138731/200000)⟩⟩, ⟨.polynomial 21, [100, 98, 9], ⟨24, true, (202939/500000)⟩⟩, ⟨.polynomial 22, [101, 22, 9], ⟨25, true, (437127/1000000)⟩⟩, ⟨.polynomial 61, [102, 24, 94], ⟨12, true, (29777/100000)⟩⟩]
def state27 : List Endpoint := [⟨12, true, (29777/100000)⟩, ⟨25, true, (437127/1000000)⟩, ⟨24, true, (202939/500000)⟩, ⟨235, false, (138731/200000)⟩, ⟨278, true, (219111/1000000)⟩, ⟨168, true, (201799/1000000)⟩, ⟨136, true, (19199/100000)⟩, ⟨128, true, (136979/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨12, true, (29777/100000)⟩, ⟨25, true, (437127/1000000)⟩, ⟨24, true, (202939/500000)⟩, ⟨235, false, (138731/200000)⟩, ⟨278, true, (219111/1000000)⟩, ⟨168, true, (201799/1000000)⟩, ⟨136, true, (19199/100000)⟩, ⟨128, true, (136979/500000)⟩, ⟨247, true, (63681/500000)⟩, ⟨127, true, (129831/500000)⟩, ⟨267, true, (123969/1000000)⟩, ⟨256, true, (107143/500000)⟩, ⟨678, true, (185387/1000000)⟩, ⟨367, true, (8889/50000)⟩, ⟨234, true, (21629/125000)⟩, ⟨346, true, (57881/200000)⟩, ⟨358, true, (10041/100000)⟩, ⟨157, true, (106821/1000000)⟩, ⟨57, true, (37811/250000)⟩, ⟨38, true, (26763/250000)⟩, ⟨56, true, (129841/1000000)⟩, ⟨16, true, (11177/100000)⟩, ⟨28, true, (124859/1000000)⟩, ⟨235, true, (49529/125000)⟩, ⟨48, true, (460163/1000000)⟩, ⟨14, true, (253889/500000)⟩, ⟨58, true, (352969/500000)⟩, ⟨35, true, (352969/500000)⟩, ⟨78, false, (38357/62500)⟩, ⟨237, true, (26279/125000)⟩, ⟨568, false, (1297/2000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨468, false, (566989/1000000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 22, 24, 25, 26, 28, 30, 31, 38, 39, 42, 44, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 62, [65, 61, 10], ⟨27, true, (309969/1000000)⟩⟩, ⟨.polynomial 23, [65, 64, 16], ⟨34, true, (95081/200000)⟩⟩, ⟨.polynomial 25, [66, 63, 15], ⟨37, true, (18189/50000)⟩⟩, ⟨.polynomial 72, [27, 40, 35], ⟨45, false, (166333/250000)⟩⟩, ⟨.polynomial 63, [25, 64, 9], ⟨18, true, (406569/1000000)⟩⟩, ⟨.polynomial 28, [66, 65, 17], ⟨78, true, (371387/1000000)⟩⟩, ⟨.polynomial 64, [64, 10, 49], ⟨258, true, (405111/1000000)⟩⟩, ⟨.polynomial 31, [7], ⟨15, true, (29777/100000)⟩⟩]
def state28 : List Endpoint := [⟨15, true, (29777/100000)⟩, ⟨258, true, (405111/1000000)⟩, ⟨78, true, (371387/1000000)⟩, ⟨18, true, (406569/1000000)⟩, ⟨45, false, (166333/250000)⟩, ⟨37, true, (18189/50000)⟩, ⟨34, true, (95081/200000)⟩, ⟨27, true, (309969/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [49, 65, 29, 73, 6, 22, 63], ⟨346, true, (291857/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [50, 66, 30, 74, 36, 32, 62], ⟨356, true, (7324/15625)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [51, 67, 31, 75, 7, 39, 61], ⟨367, true, (22667/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [52, 68, 32, 76, 29, 69, 28], ⟨567, true, (108463/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [52, 2, 32, 76, 36, 66, 61], ⟨468, true, (289353/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [53, 3, 33, 77, 39, 29], ⟨568, true, (392399/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [10, 64, 32, 76, 33, 68, 30], ⟨378, true, (95999/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [53, 2, 75, 78, 40, 10], ⟨16, true, (112929/1000000)⟩⟩]
def state29 : List Endpoint := [⟨16, true, (112929/1000000)⟩, ⟨378, true, (95999/1000000)⟩, ⟨568, true, (392399/1000000)⟩, ⟨468, true, (289353/1000000)⟩, ⟨567, true, (108463/1000000)⟩, ⟨367, true, (22667/125000)⟩, ⟨356, true, (7324/15625)⟩, ⟨346, true, (291857/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [54, 3, 76, 79, 56, 72, 32], ⟨356, false, (632331/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [54, 3, 77, 37, 83, 40, 76], ⟨236, true, (62587/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [55, 61, 12, 36, 84, 41, 77], ⟨237, true, (44297/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [47, 31, 79, 80, 37, 45], ⟨56, true, (64947/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [23, 72, 78, 1, 21, 47], ⟨57, true, (153253/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [24, 73, 79, 2, 43, 40, 58], ⟨78, false, (305187/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [58, 72, 80, 30, 22, 47, 14], ⟨17, true, (13043/40000)⟩⟩, ⟨.polynomial 35, [15, 58], ⟨156, true, (245129/1000000)⟩⟩]
def state30 : List Endpoint := [⟨156, true, (245129/1000000)⟩, ⟨17, true, (13043/40000)⟩, ⟨78, false, (305187/500000)⟩, ⟨57, true, (153253/1000000)⟩, ⟨56, true, (64947/500000)⟩, ⟨237, true, (44297/200000)⟩, ⟨236, true, (62587/500000)⟩, ⟨356, false, (632331/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 36, [85, 12], ⟨35, true, (708313/1000000)⟩⟩, ⟨.polynomial 37, [86, 13], ⟨58, true, (708313/1000000)⟩⟩, ⟨.polynomial 39, [91, 6, 37], ⟨25, true, (21859/50000)⟩⟩, ⟨.polynomial 0, [92, 11, 84], ⟨12, true, (298929/1000000)⟩⟩, ⟨.polynomial 41, [92, 91, 19], ⟨34, true, (477857/1000000)⟩⟩, ⟨.polynomial 66, [93, 13, 35], ⟨13, true, (397919/1000000)⟩⟩, ⟨.polynomial 42, [94, 91, 19], ⟨37, true, (45917/125000)⟩⟩, ⟨.polynomial 44, [93, 8, 79], ⟨14, true, (20483/40000)⟩⟩]
def state31 : List Endpoint := [⟨14, true, (20483/40000)⟩, ⟨37, true, (45917/125000)⟩, ⟨13, true, (397919/1000000)⟩, ⟨34, true, (477857/1000000)⟩, ⟨12, true, (298929/1000000)⟩, ⟨25, true, (21859/50000)⟩, ⟨58, true, (708313/1000000)⟩, ⟨35, true, (708313/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 1, [95, 92, 19], ⟨48, true, (475353/1000000)⟩⟩, ⟨.polynomial 67, [17, 93, 38], ⟨18, true, (25483/62500)⟩⟩, ⟨.polynomial 45, [15, 92, 86], ⟨235, true, (81497/200000)⟩⟩, ⟨.polynomial 46, [85, 81, 23], ⟨456, true, (294463/1000000)⟩⟩, ⟨.polynomial 68, [102, 10, 9, 55, 76], ⟨28, true, (2571/20000)⟩⟩, ⟨.polynomial 69, [5, 97, 100, 3, 75], ⟨16, true, (56801/500000)⟩⟩, ⟨.polynomial 73, [17, 98, 12, 99, 16], ⟨56, true, (131273/1000000)⟩⟩, ⟨.polynomial 48, [105, 92, 9, 4, 79], ⟨123, true, (115013/500000)⟩⟩]
def state32 : List Endpoint := [⟨123, true, (115013/500000)⟩, ⟨56, true, (131273/1000000)⟩, ⟨16, true, (56801/500000)⟩, ⟨28, true, (2571/20000)⟩, ⟨456, true, (294463/1000000)⟩, ⟨235, true, (81497/200000)⟩, ⟨18, true, (25483/62500)⟩, ⟨48, true, (475353/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨123, true, (115013/500000)⟩, ⟨56, true, (131273/1000000)⟩, ⟨16, true, (56801/500000)⟩, ⟨28, true, (2571/20000)⟩, ⟨456, true, (294463/1000000)⟩, ⟨235, true, (81497/200000)⟩, ⟨18, true, (25483/62500)⟩, ⟨48, true, (475353/1000000)⟩, ⟨14, true, (20483/40000)⟩, ⟨37, true, (45917/125000)⟩, ⟨13, true, (397919/1000000)⟩, ⟨34, true, (477857/1000000)⟩, ⟨12, true, (298929/1000000)⟩, ⟨25, true, (21859/50000)⟩, ⟨58, true, (708313/1000000)⟩, ⟨35, true, (708313/1000000)⟩, ⟨156, true, (245129/1000000)⟩, ⟨17, true, (13043/40000)⟩, ⟨78, false, (305187/500000)⟩, ⟨237, true, (44297/200000)⟩, ⟨236, true, (62587/500000)⟩, ⟨356, false, (632331/1000000)⟩, ⟨378, true, (95999/1000000)⟩, ⟨567, true, (108463/1000000)⟩, ⟨356, true, (7324/15625)⟩, ⟨15, true, (29777/100000)⟩, ⟨258, true, (405111/1000000)⟩, ⟨78, true, (371387/1000000)⟩, ⟨27, true, (309969/1000000)⟩, ⟨24, true, (202939/500000)⟩, ⟨235, false, (138731/200000)⟩, ⟨128, true, (136979/500000)⟩, ⟨127, true, (129831/500000)⟩, ⟨358, true, (10041/100000)⟩, ⟨568, false, (1297/2000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨468, false, (566989/1000000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 25, 28, 30, 32, 33, 34, 39, 42, 43, 47, 49, 56, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 8, [70, 33, 15, 63, 30], ⟨38, true, (108427/1000000)⟩⟩, ⟨.polynomial 9, [14, 57, 16, 63, 31], ⟨57, true, (153579/1000000)⟩⟩, ⟨.polynomial 49, [59, 25, 58, 18, 23], ⟨157, true, (27213/250000)⟩⟩, ⟨.polynomial 11, [2, 56, 17, 61, 45], ⟨358, true, (100873/1000000)⟩⟩, ⟨.polynomial 53, [64, 68, 8, 3, 28, 11, 45], ⟨346, true, (151871/500000)⟩⟩, ⟨.polynomial 15, [73, 37, 70, 5, 14, 66, 50], ⟨367, true, (183899/1000000)⟩⟩, ⟨.polynomial 17, [71, 37, 33, 67, 70, 38, 51], ⟨678, true, (38839/200000)⟩⟩, ⟨.polynomial 55, [18, 68, 66, 76, 15, 27, 50], ⟨246, true, (224261/1000000)⟩⟩]
def state33 : List Endpoint := [⟨246, true, (224261/1000000)⟩, ⟨678, true, (38839/200000)⟩, ⟨367, true, (183899/1000000)⟩, ⟨346, true, (151871/500000)⟩, ⟨358, true, (100873/1000000)⟩, ⟨157, true, (27213/250000)⟩, ⟨57, true, (153579/1000000)⟩, ⟨38, true, (108427/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 18, [23, 69, 65, 77, 33, 28, 51], ⟨256, true, (216089/1000000)⟩⟩, ⟨.polynomial 56, [64, 78, 26, 29, 18, 70, 52], ⟨267, true, (12671/100000)⟩⟩, ⟨.polynomial 19, [67, 38, 35, 29, 20, 72, 54], ⟨127, true, (267559/1000000)⟩⟩, ⟨.polynomial 57, [40, 67, 77, 16, 39, 71, 55], ⟨247, true, (64989/500000)⟩⟩, ⟨.polynomial 75, [24, 8, 18, 17, 15, 69, 56], ⟨128, true, (286203/1000000)⟩⟩, ⟨.polynomial 20, [83, 29, 18, 15, 28, 74, 59], ⟨136, true, (39119/200000)⟩⟩, ⟨.polynomial 71, [40, 16, 28, 75, 17, 30, 60], ⟨168, true, (103917/500000)⟩⟩, ⟨.polynomial 58, [85, 62, 20, 42, 28, 37, 59], ⟨278, true, (230409/1000000)⟩⟩]
def state34 : List Endpoint := [⟨278, true, (230409/1000000)⟩, ⟨168, true, (103917/500000)⟩, ⟨136, true, (39119/200000)⟩, ⟨128, true, (286203/1000000)⟩, ⟨247, true, (64989/500000)⟩, ⟨127, true, (267559/1000000)⟩, ⟨267, true, (12671/100000)⟩, ⟨256, true, (216089/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 59, [53, 29, 60], ⟨235, false, (137663/200000)⟩⟩, ⟨.polynomial 21, [86, 84, 9], ⟨24, true, (410261/1000000)⟩⟩, ⟨.polynomial 22, [87, 19, 9], ⟨25, true, (220181/500000)⟩⟩, ⟨.polynomial 61, [88, 21, 80], ⟨12, true, (149801/500000)⟩⟩, ⟨.polynomial 62, [89, 85, 10], ⟨27, true, (31271/100000)⟩⟩, ⟨.polynomial 23, [89, 88, 16], ⟨34, true, (244871/500000)⟩⟩, ⟨.polynomial 25, [90, 87, 16], ⟨37, true, (369899/1000000)⟩⟩, ⟨.polynomial 72, [30, 64, 59], ⟨45, false, (325071/500000)⟩⟩]
def state35 : List Endpoint := [⟨45, false, (325071/500000)⟩, ⟨37, true, (369899/1000000)⟩, ⟨34, true, (244871/500000)⟩, ⟨27, true, (31271/100000)⟩, ⟨12, true, (149801/500000)⟩, ⟨25, true, (220181/500000)⟩, ⟨24, true, (410261/1000000)⟩, ⟨235, false, (137663/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 63, [26, 88, 9], ⟨18, true, (103609/250000)⟩⟩, ⟨.polynomial 28, [90, 89, 18], ⟨78, true, (76039/200000)⟩⟩, ⟨.polynomial 64, [88, 10, 73], ⟨258, true, (416409/1000000)⟩⟩, ⟨.polynomial 31, [7], ⟨15, true, (149801/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [73, 89, 30, 97, 43, 33, 85], ⟨356, true, (475669/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [74, 90, 31, 98, 6, 48, 84], ⟨367, true, (93047/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [75, 91, 32, 99, 28, 92, 27], ⟨567, true, (547/5000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [75, 2, 32, 99, 38, 89, 84], ⟨468, true, (300501/1000000)⟩⟩]
def state36 : List Endpoint := [⟨468, true, (300501/1000000)⟩, ⟨567, true, (547/5000)⟩, ⟨367, true, (93047/500000)⟩, ⟨356, true, (475669/1000000)⟩, ⟨15, true, (149801/500000)⟩, ⟨258, true, (416409/1000000)⟩, ⟨78, true, (76039/200000)⟩, ⟨18, true, (103609/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨468, true, (300501/1000000)⟩, ⟨567, true, (547/5000)⟩, ⟨367, true, (93047/500000)⟩, ⟨356, true, (475669/1000000)⟩, ⟨15, true, (149801/500000)⟩, ⟨258, true, (416409/1000000)⟩, ⟨78, true, (76039/200000)⟩, ⟨18, true, (103609/250000)⟩, ⟨45, false, (325071/500000)⟩, ⟨34, true, (244871/500000)⟩, ⟨27, true, (31271/100000)⟩, ⟨12, true, (149801/500000)⟩, ⟨25, true, (220181/500000)⟩, ⟨24, true, (410261/1000000)⟩, ⟨235, false, (137663/200000)⟩, ⟨168, true, (103917/500000)⟩, ⟨136, true, (39119/200000)⟩, ⟨128, true, (286203/1000000)⟩, ⟨247, true, (64989/500000)⟩, ⟨127, true, (267559/1000000)⟩, ⟨256, true, (216089/1000000)⟩, ⟨678, true, (38839/200000)⟩, ⟨358, true, (100873/1000000)⟩, ⟨57, true, (153579/1000000)⟩, ⟨38, true, (108427/1000000)⟩, ⟨56, true, (131273/1000000)⟩, ⟨28, true, (2571/20000)⟩, ⟨235, true, (81497/200000)⟩, ⟨14, true, (20483/40000)⟩, ⟨58, true, (708313/1000000)⟩, ⟨35, true, (708313/1000000)⟩, ⟨78, false, (305187/500000)⟩, ⟨568, false, (1297/2000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨468, false, (566989/1000000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 25, 28, 30, 31, 33, 35, 37, 40, 46, 47, 50, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [42, 3, 25, 66, 29, 22], ⟨568, true, (79901/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [9, 53, 24, 65, 25, 57, 23], ⟨378, true, (24083/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [42, 2, 64, 67, 30, 9], ⟨16, true, (114431/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [43, 3, 65, 68, 45, 61, 25], ⟨356, false, (316137/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [43, 3, 66, 29, 72, 31, 65], ⟨236, true, (3949/31250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [44, 50, 11, 28, 73, 32, 66], ⟨237, true, (229413/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [37, 27, 68, 69, 29, 35], ⟨56, true, (65661/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [21, 61, 67, 1, 19, 37], ⟨57, true, (97/625)⟩⟩]
def state37 : List Endpoint := [⟨57, true, (97/625)⟩, ⟨56, true, (65661/500000)⟩, ⟨237, true, (229413/1000000)⟩, ⟨236, true, (3949/31250)⟩, ⟨356, false, (316137/500000)⟩, ⟨16, true, (114431/1000000)⟩, ⟨378, true, (24083/250000)⟩, ⟨568, true, (79901/200000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [22, 62, 68, 2, 34, 32, 47], ⟨78, false, (4861/8000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [47, 61, 69, 27, 20, 37, 13], ⟨17, true, (328239/1000000)⟩⟩, ⟨.polynomial 35, [14, 47], ⟨156, true, (246637/1000000)⟩⟩, ⟨.polynomial 36, [74, 12], ⟨35, true, (2837/4000)⟩⟩, ⟨.polynomial 37, [75, 13], ⟨58, true, (2837/4000)⟩⟩, ⟨.polynomial 39, [80, 6, 33], ⟨25, true, (440411/1000000)⟩⟩, ⟨.polynomial 0, [81, 11, 73], ⟨12, true, (300431/1000000)⟩⟩, ⟨.polynomial 66, [81, 12, 31], ⟨13, true, (201513/500000)⟩⟩]
def state38 : List Endpoint := [⟨13, true, (201513/500000)⟩, ⟨12, true, (300431/1000000)⟩, ⟨25, true, (440411/1000000)⟩, ⟨58, true, (2837/4000)⟩, ⟨35, true, (2837/4000)⟩, ⟨156, true, (246637/1000000)⟩, ⟨17, true, (328239/1000000)⟩, ⟨78, false, (4861/8000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 42, [82, 79, 18], ⟨37, true, (186047/500000)⟩⟩, ⟨.polynomial 44, [81, 7, 67], ⟨14, true, (514239/1000000)⟩⟩, ⟨.polynomial 1, [83, 80, 18], ⟨48, true, (486501/1000000)⟩⟩, ⟨.polynomial 67, [16, 81, 34], ⟨18, true, (83053/200000)⟩⟩, ⟨.polynomial 45, [14, 80, 74], ⟨235, true, (415413/1000000)⟩⟩, ⟨.polynomial 46, [73, 69, 22], ⟨456, true, (1477/5000)⟩⟩, ⟨.polynomial 68, [90, 9, 8, 46, 64], ⟨28, true, (25947/200000)⟩⟩, ⟨.polynomial 69, [5, 85, 88, 3, 63], ⟨16, true, (114801/1000000)⟩⟩]
def state39 : List Endpoint := [⟨16, true, (114801/1000000)⟩, ⟨28, true, (25947/200000)⟩, ⟨456, true, (1477/5000)⟩, ⟨235, true, (415413/1000000)⟩, ⟨18, true, (83053/200000)⟩, ⟨48, true, (486501/1000000)⟩, ⟨14, true, (514239/1000000)⟩, ⟨37, true, (186047/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 73, [16, 86, 11, 87, 15], ⟨56, true, (33077/250000)⟩⟩, ⟨.polynomial 48, [93, 80, 9, 4, 67], ⟨123, true, (118023/500000)⟩⟩, ⟨.polynomial 8, [94, 48, 14, 87, 40], ⟨38, true, (109457/1000000)⟩⟩, ⟨.polynomial 9, [13, 81, 15, 87, 41], ⟨57, true, (155333/1000000)⟩⟩, ⟨.polynomial 76, [0, 50, 15, 82, 70], ⟨578, true, (93131/1000000)⟩⟩, ⟨.polynomial 49, [84, 30, 83, 18, 25], ⟨157, true, (6857/62500)⟩⟩, ⟨.polynomial 11, [3, 81, 17, 86, 70], ⟨358, true, (25279/250000)⟩⟩, ⟨.polynomial 53, [89, 93, 9, 4, 34, 12, 70], ⟨346, true, (62803/200000)⟩⟩]
def state40 : List Endpoint := [⟨346, true, (62803/200000)⟩, ⟨358, true, (25279/250000)⟩, ⟨157, true, (6857/62500)⟩, ⟨578, true, (93131/1000000)⟩, ⟨57, true, (155333/1000000)⟩, ⟨38, true, (109457/1000000)⟩, ⟨123, true, (118023/500000)⟩, ⟨56, true, (33077/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 15, [98, 51, 95, 6, 15, 91, 75], ⟨367, true, (93953/500000)⟩⟩, ⟨.polynomial 17, [96, 50, 39, 92, 95, 52, 76], ⟨678, true, (200407/1000000)⟩⟩, ⟨.polynomial 55, [43, 93, 91, 101, 16, 29, 75], ⟨246, true, (56819/250000)⟩⟩, ⟨.polynomial 18, [23, 94, 90, 102, 39, 30, 76], ⟨256, true, (217111/1000000)⟩⟩, ⟨.polynomial 56, [89, 103, 26, 31, 19, 95, 77], ⟨267, true, (2006/15625)⟩⟩, ⟨.polynomial 19, [92, 47, 41, 31, 21, 97, 79], ⟨127, true, (272601/1000000)⟩⟩, ⟨.polynomial 57, [51, 92, 102, 17, 48, 96, 80], ⟨247, true, (131671/1000000)⟩⟩, ⟨.polynomial 75, [24, 8, 19, 18, 16, 94, 81], ⟨128, true, (294293/1000000)⟩⟩]
def state41 : List Endpoint := [⟨128, true, (294293/1000000)⟩, ⟨247, true, (131671/1000000)⟩, ⟨127, true, (272601/1000000)⟩, ⟨267, true, (2006/15625)⟩, ⟨256, true, (217111/1000000)⟩, ⟨246, true, (56819/250000)⟩, ⟨678, true, (200407/1000000)⟩, ⟨367, true, (93953/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨128, true, (294293/1000000)⟩, ⟨247, true, (131671/1000000)⟩, ⟨127, true, (272601/1000000)⟩, ⟨267, true, (2006/15625)⟩, ⟨256, true, (217111/1000000)⟩, ⟨246, true, (56819/250000)⟩, ⟨678, true, (200407/1000000)⟩, ⟨367, true, (93953/500000)⟩, ⟨346, true, (62803/200000)⟩, ⟨358, true, (25279/250000)⟩, ⟨157, true, (6857/62500)⟩, ⟨578, true, (93131/1000000)⟩, ⟨57, true, (155333/1000000)⟩, ⟨38, true, (109457/1000000)⟩, ⟨56, true, (33077/250000)⟩, ⟨16, true, (114801/1000000)⟩, ⟨28, true, (25947/200000)⟩, ⟨235, true, (415413/1000000)⟩, ⟨48, true, (486501/1000000)⟩, ⟨14, true, (514239/1000000)⟩, ⟨25, true, (440411/1000000)⟩, ⟨58, true, (2837/4000)⟩, ⟨35, true, (2837/4000)⟩, ⟨156, true, (246637/1000000)⟩, ⟨78, false, (4861/8000)⟩, ⟨237, true, (229413/1000000)⟩, ⟨378, true, (24083/250000)⟩, ⟨258, true, (416409/1000000)⟩, ⟨78, true, (76039/200000)⟩, ⟨568, false, (1297/2000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨468, false, (566989/1000000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 21, 22, 26, 27, 28, 29, 31, 34, 38, 45, 46, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 20, [64, 23, 17, 15, 22, 55, 41], ⟨136, true, (3093/15625)⟩⟩, ⟨.polynomial 71, [28, 16, 22, 56, 17, 24, 42], ⟨168, true, (211249/1000000)⟩⟩, ⟨.polynomial 58, [66, 13, 19, 30, 22, 28, 41], ⟨278, true, (119239/500000)⟩⟩, ⟨.polynomial 59, [35, 23, 42], ⟨235, false, (171271/250000)⟩⟩, ⟨.polynomial 21, [67, 65, 9], ⟨24, true, (103319/250000)⟩⟩, ⟨.polynomial 22, [68, 19, 9], ⟨25, true, (442419/1000000)⟩⟩, ⟨.polynomial 61, [69, 21, 61], ⟨12, true, (300801/1000000)⟩⟩, ⟨.polynomial 62, [70, 66, 10], ⟨27, true, (19649/62500)⟩⟩]
def state42 : List Endpoint := [⟨27, true, (19649/62500)⟩, ⟨12, true, (300801/1000000)⟩, ⟨25, true, (442419/1000000)⟩, ⟨24, true, (103319/250000)⟩, ⟨235, false, (171271/250000)⟩, ⟨278, true, (119239/500000)⟩, ⟨168, true, (211249/1000000)⟩, ⟨136, true, (3093/15625)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 23, [70, 69, 16], ⟨34, true, (100003/200000)⟩⟩, ⟨.polynomial 25, [71, 68, 16], ⟨37, true, (186953/500000)⟩⟩, ⟨.polynomial 63, [25, 68, 8], ⟨18, true, (8381/20000)⟩⟩, ⟨.polynomial 28, [70, 69, 17], ⟨78, true, (386407/1000000)⟩⟩, ⟨.polynomial 31, [5], ⟨15, true, (300801/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [53, 68, 28, 76, 35, 30, 64], ⟨356, true, (120099/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [54, 69, 29, 77, 4, 39, 63], ⟨367, true, (189409/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [55, 70, 30, 78, 27, 71, 25], ⟨567, true, (109961/1000000)⟩⟩]
def state43 : List Endpoint := [⟨567, true, (109961/1000000)⟩, ⟨367, true, (189409/1000000)⟩, ⟨356, true, (120099/250000)⟩, ⟨15, true, (300801/1000000)⟩, ⟨78, true, (386407/1000000)⟩, ⟨18, true, (8381/20000)⟩, ⟨37, true, (186953/500000)⟩, ⟨34, true, (100003/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [55, 2, 30, 78, 34, 68, 63], ⟨468, true, (308673/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [56, 3, 31, 79, 38, 26], ⟨568, true, (80799/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [57, 68, 30, 8, 39, 27], ⟨578, true, (46587/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [56, 2, 77, 80, 38, 8], ⟨16, true, (28817/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [57, 3, 78, 81, 59, 74, 29], ⟨356, false, (158061/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [57, 3, 79, 35, 85, 38, 78], ⟨236, true, (127209/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [58, 3, 10, 34, 86, 39, 79], ⟨237, true, (235137/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [47, 29, 81, 82, 35, 44], ⟨56, true, (16541/125000)⟩⟩]
def state44 : List Endpoint := [⟨56, true, (16541/125000)⟩, ⟨237, true, (235137/1000000)⟩, ⟨236, true, (127209/1000000)⟩, ⟨356, false, (158061/250000)⟩, ⟨16, true, (28817/250000)⟩, ⟨578, true, (46587/500000)⟩, ⟨568, true, (80799/200000)⟩, ⟨468, true, (308673/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [20, 74, 80, 1, 18, 46], ⟨57, true, (78169/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [21, 75, 81, 2, 41, 38, 61], ⟨78, false, (606057/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [61, 74, 82, 27, 19, 45, 13], ⟨17, true, (10299/31250)⟩⟩, ⟨.polynomial 35, [14, 61], ⟨156, true, (30953/125000)⟩⟩, ⟨.polynomial 36, [87, 12], ⟨35, true, (709811/1000000)⟩⟩, ⟨.polynomial 37, [88, 13], ⟨58, true, (709811/1000000)⟩⟩, ⟨.polynomial 39, [93, 6, 34], ⟨25, true, (442439/1000000)⟩⟩, ⟨.polynomial 0, [94, 11, 86], ⟨12, true, (75317/250000)⟩⟩]
def state45 : List Endpoint := [⟨12, true, (75317/250000)⟩, ⟨25, true, (442439/1000000)⟩, ⟨58, true, (709811/1000000)⟩, ⟨35, true, (709811/1000000)⟩, ⟨156, true, (30953/125000)⟩, ⟨17, true, (10299/31250)⟩, ⟨78, false, (606057/1000000)⟩, ⟨57, true, (78169/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 66, [94, 12, 31], ⟨13, true, (20311/50000)⟩⟩, ⟨.polynomial 42, [95, 92, 18], ⟨37, true, (375409/1000000)⟩⟩, ⟨.polynomial 44, [94, 7, 80], ⟨14, true, (32223/62500)⟩⟩, ⟨.polynomial 1, [96, 93, 18], ⟨48, true, (494673/1000000)⟩⟩, ⟨.polynomial 67, [16, 94, 34], ⟨18, true, (419517/1000000)⟩⟩, ⟨.polynomial 45, [14, 93, 87], ⟨235, true, (421137/1000000)⟩⟩, ⟨.polynomial 77, [94, 35, 19], ⟨258, true, (106163/250000)⟩⟩, ⟨.polynomial 46, [87, 83, 23], ⟨456, true, (295961/1000000)⟩⟩]
def state46 : List Endpoint := [⟨456, true, (295961/1000000)⟩, ⟨258, true, (106163/250000)⟩, ⟨235, true, (421137/1000000)⟩, ⟨18, true, (419517/1000000)⟩, ⟨48, true, (494673/1000000)⟩, ⟨14, true, (32223/62500)⟩, ⟨37, true, (375409/1000000)⟩, ⟨13, true, (20311/50000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨456, true, (295961/1000000)⟩, ⟨258, true, (106163/250000)⟩, ⟨235, true, (421137/1000000)⟩, ⟨18, true, (419517/1000000)⟩, ⟨48, true, (494673/1000000)⟩, ⟨14, true, (32223/62500)⟩, ⟨37, true, (375409/1000000)⟩, ⟨13, true, (20311/50000)⟩, ⟨12, true, (75317/250000)⟩, ⟨25, true, (442439/1000000)⟩, ⟨58, true, (709811/1000000)⟩, ⟨35, true, (709811/1000000)⟩, ⟨156, true, (30953/125000)⟩, ⟨17, true, (10299/31250)⟩, ⟨78, false, (606057/1000000)⟩, ⟨57, true, (78169/500000)⟩, ⟨237, true, (235137/1000000)⟩, ⟨236, true, (127209/1000000)⟩, ⟨356, false, (158061/250000)⟩, ⟨567, true, (109961/1000000)⟩, ⟨356, true, (120099/250000)⟩, ⟨15, true, (300801/1000000)⟩, ⟨78, true, (386407/1000000)⟩, ⟨34, true, (100003/200000)⟩, ⟨27, true, (19649/62500)⟩, ⟨24, true, (103319/250000)⟩, ⟨235, false, (171271/250000)⟩, ⟨128, true, (294293/1000000)⟩, ⟨127, true, (272601/1000000)⟩, ⟨358, true, (25279/250000)⟩, ⟨38, true, (109457/1000000)⟩, ⟨568, false, (1297/2000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨468, false, (566989/1000000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 24, 26, 27, 28, 31, 32, 35, 36, 40, 42, 49, 53, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 68, [66, 10, 9, 30, 41], ⟨28, true, (65283/500000)⟩⟩, ⟨.polynomial 69, [6, 61, 64, 4, 40], ⟨16, true, (11549/100000)⟩⟩, ⟨.polynomial 73, [17, 62, 12, 63, 16], ⟨56, true, (132911/1000000)⟩⟩, ⟨.polynomial 48, [69, 56, 10, 5, 44], ⟨123, true, (60053/250000)⟩⟩, ⟨.polynomial 8, [70, 33, 15, 63, 30], ⟨38, true, (110083/1000000)⟩⟩, ⟨.polynomial 9, [14, 57, 16, 63, 31], ⟨57, true, (156417/1000000)⟩⟩, ⟨.polynomial 76, [0, 35, 16, 58, 47], ⟨578, true, (93359/1000000)⟩⟩, ⟨.polynomial 49, [60, 26, 59, 19, 25], ⟨157, true, (110239/1000000)⟩⟩]
def state47 : List Endpoint := [⟨157, true, (110239/1000000)⟩, ⟨578, true, (93359/1000000)⟩, ⟨57, true, (156417/1000000)⟩, ⟨38, true, (110083/1000000)⟩, ⟨123, true, (60053/250000)⟩, ⟨56, true, (132911/1000000)⟩, ⟨16, true, (11549/100000)⟩, ⟨28, true, (65283/500000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 11, [3, 57, 18, 62, 47], ⟨358, true, (101263/1000000)⟩⟩, ⟨.polynomial 53, [65, 69, 9, 4, 29, 13, 47], ⟨346, true, (1607/5000)⟩⟩, ⟨.polynomial 15, [74, 38, 71, 6, 16, 67, 52], ⟨367, true, (95297/500000)⟩⟩, ⟨.polynomial 17, [72, 38, 33, 68, 71, 39, 53], ⟨678, true, (102279/500000)⟩⟩, ⟨.polynomial 55, [35, 69, 67, 77, 17, 29, 52], ⟨246, true, (45927/200000)⟩⟩, ⟨.polynomial 18, [24, 70, 66, 78, 34, 30, 53], ⟨256, true, (217803/1000000)⟩⟩, ⟨.polynomial 78, [5, 79, 24, 31, 9, 0, 55], ⟨268, true, (141117/1000000)⟩⟩, ⟨.polynomial 56, [66, 80, 28, 32, 21, 72, 55], ⟨267, true, (64763/500000)⟩⟩]
def state48 : List Endpoint := [⟨267, true, (64763/500000)⟩, ⟨268, true, (141117/1000000)⟩, ⟨256, true, (217803/1000000)⟩, ⟨246, true, (45927/200000)⟩, ⟨678, true, (102279/500000)⟩, ⟨367, true, (95297/500000)⟩, ⟨346, true, (1607/5000)⟩, ⟨358, true, (101263/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 19, [69, 40, 37, 32, 23, 74, 57], ⟨127, true, (276029/1000000)⟩⟩, ⟨.polynomial 57, [42, 69, 79, 19, 41, 73, 58], ⟨247, true, (66417/500000)⟩⟩, ⟨.polynomial 75, [26, 9, 21, 20, 17, 71, 59], ⟨128, true, (149799/500000)⟩⟩, ⟨.polynomial 20, [85, 31, 21, 17, 30, 76, 62], ⟨136, true, (99767/500000)⟩⟩, ⟨.polynomial 71, [21, 18, 30, 77, 19, 32, 63], ⟨168, true, (213603/1000000)⟩⟩, ⟨.polynomial 59, [55, 30, 62], ⟨235, false, (42691/62500)⟩⟩, ⟨.polynomial 21, [87, 85, 9], ⟨24, true, (83127/200000)⟩⟩, ⟨.polynomial 22, [88, 20, 9], ⟨25, true, (221857/500000)⟩⟩]
def state49 : List Endpoint := [⟨25, true, (221857/500000)⟩, ⟨24, true, (83127/200000)⟩, ⟨235, false, (42691/62500)⟩, ⟨168, true, (213603/1000000)⟩, ⟨136, true, (99767/500000)⟩, ⟨128, true, (149799/500000)⟩, ⟨247, true, (66417/500000)⟩, ⟨127, true, (276029/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 61, [89, 22, 81], ⟨12, true, (30149/100000)⟩⟩, ⟨.polynomial 62, [90, 86, 9], ⟨27, true, (157763/500000)⟩⟩, ⟨.polynomial 23, [90, 89, 16], ⟨34, true, (2537/5000)⟩⟩, ⟨.polynomial 25, [91, 88, 16], ⟨37, true, (188297/500000)⟩⟩, ⟨.polynomial 63, [26, 88, 7], ⟨18, true, (422093/1000000)⟩⟩, ⟨.polynomial 28, [90, 89, 17], ⟨78, true, (195279/500000)⟩⟩, ⟨.polynomial 79, [49, 23, 18], ⟨568, true, (203939/500000)⟩⟩, ⟨.polynomial 31, [6], ⟨15, true, (30149/100000)⟩⟩]
def state50 : List Endpoint := [⟨15, true, (30149/100000)⟩, ⟨568, true, (203939/500000)⟩, ⟨78, true, (195279/500000)⟩, ⟨18, true, (422093/1000000)⟩, ⟨37, true, (188297/500000)⟩, ⟨34, true, (2537/5000)⟩, ⟨27, true, (157763/500000)⟩, ⟨12, true, (30149/100000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [74, 89, 30, 97, 43, 34, 85], ⟨356, true, (60473/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [75, 90, 31, 98, 5, 49, 84], ⟨367, true, (11983/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [76, 91, 32, 99, 28, 92, 26], ⟨567, true, (110307/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [76, 2, 32, 99, 39, 89, 84], ⟨468, true, (19669/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [77, 88, 30, 8, 46, 27], ⟨578, true, (18677/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [76, 1, 97, 100, 42, 8], ⟨16, true, (3619/31250)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [77, 2, 98, 101, 79, 94, 29], ⟨356, false, (316113/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [77, 8, 99, 36, 105, 41, 98], ⟨236, true, (15977/125000)⟩⟩]
def state51 : List Endpoint := [⟨236, true, (15977/125000)⟩, ⟨356, false, (316113/500000)⟩, ⟨16, true, (3619/31250)⟩, ⟨578, true, (18677/200000)⟩, ⟨468, true, (19669/62500)⟩, ⟨567, true, (110307/1000000)⟩, ⟨367, true, (11983/62500)⟩, ⟨356, true, (60473/125000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨236, true, (15977/125000)⟩, ⟨356, false, (316113/500000)⟩, ⟨16, true, (3619/31250)⟩, ⟨578, true, (18677/200000)⟩, ⟨468, true, (19669/62500)⟩, ⟨567, true, (110307/1000000)⟩, ⟨367, true, (11983/62500)⟩, ⟨356, true, (60473/125000)⟩, ⟨15, true, (30149/100000)⟩, ⟨78, true, (195279/500000)⟩, ⟨34, true, (2537/5000)⟩, ⟨27, true, (157763/500000)⟩, ⟨12, true, (30149/100000)⟩, ⟨25, true, (221857/500000)⟩, ⟨24, true, (83127/200000)⟩, ⟨235, false, (42691/62500)⟩, ⟨168, true, (213603/1000000)⟩, ⟨136, true, (99767/500000)⟩, ⟨128, true, (149799/500000)⟩, ⟨247, true, (66417/500000)⟩, ⟨127, true, (276029/1000000)⟩, ⟨268, true, (141117/1000000)⟩, ⟨256, true, (217803/1000000)⟩, ⟨678, true, (102279/500000)⟩, ⟨358, true, (101263/1000000)⟩, ⟨57, true, (156417/1000000)⟩, ⟨38, true, (110083/1000000)⟩, ⟨28, true, (65283/500000)⟩, ⟨235, true, (421137/1000000)⟩, ⟨14, true, (32223/62500)⟩, ⟨58, true, (709811/1000000)⟩, ⟨35, true, (709811/1000000)⟩, ⟨78, false, (606057/1000000)⟩, ⟨568, false, (1297/2000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨468, false, (566989/1000000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 31, 34, 35, 39, 42, 45, 50, 51, 54, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [40, 3, 9, 25, 68, 28, 61], ⟨237, true, (119607/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [33, 24, 63, 64, 26, 31], ⟨56, true, (132923/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [17, 56, 62, 1, 15, 33], ⟨57, true, (31411/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [18, 57, 63, 2, 30, 29, 43], ⟨78, false, (121011/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [43, 56, 64, 23, 16, 33, 12], ⟨17, true, (330343/1000000)⟩⟩, ⟨.polynomial 35, [13, 43], ⟨156, true, (248191/1000000)⟩⟩, ⟨.polynomial 36, [69, 11], ⟨35, true, (710157/1000000)⟩⟩, ⟨.polynomial 37, [70, 12], ⟨58, true, (710157/1000000)⟩⟩]
def state52 : List Endpoint := [⟨58, true, (710157/1000000)⟩, ⟨35, true, (710157/1000000)⟩, ⟨156, true, (248191/1000000)⟩, ⟨17, true, (330343/1000000)⟩, ⟨78, false, (121011/200000)⟩, ⟨57, true, (31411/200000)⟩, ⟨56, true, (132923/1000000)⟩, ⟨237, true, (119607/500000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 39, [75, 6, 30], ⟨25, true, (221863/500000)⟩⟩, ⟨.polynomial 0, [76, 11, 68], ⟨12, true, (18863/62500)⟩⟩, ⟨.polynomial 66, [76, 12, 27], ⟨13, true, (204171/500000)⟩⟩, ⟨.polynomial 42, [77, 74, 17], ⟨37, true, (5902/15625)⟩⟩, ⟨.polynomial 44, [76, 7, 62], ⟨14, true, (516343/1000000)⟩⟩, ⟨.polynomial 1, [78, 75, 17], ⟨48, true, (15647/31250)⟩⟩, ⟨.polynomial 67, [16, 76, 30], ⟨18, true, (422411/1000000)⟩⟩, ⟨.polynomial 45, [14, 75, 69], ⟨235, true, (212607/500000)⟩⟩]
def state53 : List Endpoint := [⟨235, true, (212607/500000)⟩, ⟨18, true, (422411/1000000)⟩, ⟨48, true, (15647/31250)⟩, ⟨14, true, (516343/1000000)⟩, ⟨37, true, (5902/15625)⟩, ⟨13, true, (204171/500000)⟩, ⟨12, true, (18863/62500)⟩, ⟨25, true, (221863/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 46, [68, 64, 21], ⟨456, true, (296307/1000000)⟩⟩, ⟨.polynomial 68, [85, 9, 8, 43, 60], ⟨28, true, (3277/25000)⟩⟩, ⟨.polynomial 69, [5, 80, 83, 3, 59], ⟨16, true, (115943/1000000)⟩⟩, ⟨.polynomial 73, [16, 81, 11, 82, 15], ⟨56, true, (66647/500000)⟩⟩, ⟨.polynomial 48, [88, 75, 9, 4, 63], ⟨123, true, (243131/1000000)⟩⟩, ⟨.polynomial 8, [89, 45, 14, 82, 36], ⟨38, true, (110477/1000000)⟩⟩, ⟨.polynomial 9, [13, 76, 15, 82, 37], ⟨57, true, (9819/62500)⟩⟩, ⟨.polynomial 76, [0, 47, 15, 77, 66], ⟨578, true, (93501/1000000)⟩⟩]
def state54 : List Endpoint := [⟨578, true, (93501/1000000)⟩, ⟨57, true, (9819/62500)⟩, ⟨38, true, (110477/1000000)⟩, ⟨123, true, (243131/1000000)⟩, ⟨56, true, (66647/500000)⟩, ⟨16, true, (115943/1000000)⟩, ⟨28, true, (3277/25000)⟩, ⟨456, true, (296307/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 49, [79, 29, 78, 18, 25], ⟨157, true, (55279/500000)⟩⟩, ⟨.polynomial 11, [3, 76, 17, 81, 66], ⟨358, true, (50677/500000)⟩⟩, ⟨.polynomial 80, [85, 18, 47, 34, 44, 6, 71], ⟨168, true, (215253/1000000)⟩⟩, ⟨.polynomial 53, [85, 89, 10, 5, 34, 13, 67], ⟨346, true, (326817/1000000)⟩⟩, ⟨.polynomial 15, [94, 48, 91, 7, 16, 87, 72], ⟨367, true, (192453/1000000)⟩⟩, ⟨.polynomial 17, [92, 47, 38, 88, 91, 49, 73], ⟨678, true, (207323/1000000)⟩⟩, ⟨.polynomial 55, [40, 89, 87, 97, 17, 30, 72], ⟨246, true, (2313/10000)⟩⟩, ⟨.polynomial 18, [24, 90, 86, 98, 39, 31, 73], ⟨256, true, (109131/500000)⟩⟩]
def state55 : List Endpoint := [⟨256, true, (109131/500000)⟩, ⟨246, true, (2313/10000)⟩, ⟨678, true, (207323/1000000)⟩, ⟨367, true, (192453/1000000)⟩, ⟨346, true, (326817/1000000)⟩, ⟨168, true, (215253/1000000)⟩, ⟨358, true, (50677/500000)⟩, ⟨157, true, (55279/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨256, true, (109131/500000)⟩, ⟨246, true, (2313/10000)⟩, ⟨678, true, (207323/1000000)⟩, ⟨367, true, (192453/1000000)⟩, ⟨346, true, (326817/1000000)⟩, ⟨168, true, (215253/1000000)⟩, ⟨358, true, (50677/500000)⟩, ⟨157, true, (55279/500000)⟩, ⟨578, true, (93501/1000000)⟩, ⟨57, true, (9819/62500)⟩, ⟨38, true, (110477/1000000)⟩, ⟨56, true, (66647/500000)⟩, ⟨16, true, (115943/1000000)⟩, ⟨28, true, (3277/25000)⟩, ⟨235, true, (212607/500000)⟩, ⟨18, true, (422411/1000000)⟩, ⟨48, true, (15647/31250)⟩, ⟨14, true, (516343/1000000)⟩, ⟨37, true, (5902/15625)⟩, ⟨13, true, (204171/500000)⟩, ⟨12, true, (18863/62500)⟩, ⟨25, true, (221863/500000)⟩, ⟨58, true, (710157/1000000)⟩, ⟨35, true, (710157/1000000)⟩, ⟨156, true, (248191/1000000)⟩, ⟨17, true, (330343/1000000)⟩, ⟨78, false, (121011/200000)⟩, ⟨237, true, (119607/500000)⟩, ⟨236, true, (15977/125000)⟩, ⟨567, true, (110307/1000000)⟩, ⟨15, true, (30149/100000)⟩, ⟨27, true, (157763/500000)⟩, ⟨24, true, (83127/200000)⟩, ⟨568, false, (1297/2000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨468, false, (566989/1000000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 37, 40, 43, 46, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 78, [6, 67, 22, 28, 10, 0, 43], ⟨268, true, (2216/15625)⟩⟩, ⟨.polynomial 56, [54, 68, 26, 29, 19, 60, 43], ⟨267, true, (65153/500000)⟩⟩, ⟨.polynomial 19, [57, 33, 32, 29, 21, 62, 45], ⟨127, true, (139197/500000)⟩⟩, ⟨.polynomial 57, [35, 57, 67, 17, 34, 61, 46], ⟨247, true, (66839/500000)⟩⟩, ⟨.polynomial 75, [24, 10, 19, 18, 17, 59, 47], ⟨128, true, (4739/15625)⟩⟩, ⟨.polynomial 20, [73, 29, 19, 17, 28, 64, 50], ⟨136, true, (100309/500000)⟩⟩, ⟨.polynomial 59, [42, 27, 49], ⟨235, false, (681769/1000000)⟩⟩, ⟨.polynomial 21, [74, 72, 8], ⟨24, true, (4173/10000)⟩⟩]
def state56 : List Endpoint := [⟨24, true, (4173/10000)⟩, ⟨235, false, (681769/1000000)⟩, ⟨136, true, (100309/500000)⟩, ⟨128, true, (4739/15625)⟩, ⟨247, true, (66839/500000)⟩, ⟨127, true, (139197/500000)⟩, ⟨267, true, (65153/500000)⟩, ⟨268, true, (2216/15625)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 22, [75, 19, 8], ⟨25, true, (111139/250000)⟩⟩, ⟨.polynomial 61, [76, 21, 68], ⟨12, true, (301943/1000000)⟩⟩, ⟨.polynomial 62, [77, 73, 8], ⟨27, true, (158153/500000)⟩⟩, ⟨.polynomial 23, [77, 76, 15], ⟨34, true, (512817/1000000)⟩⟩, ⟨.polynomial 25, [78, 75, 15], ⟨37, true, (378453/1000000)⟩⟩, ⟨.polynomial 63, [25, 75, 18], ⟨18, true, (106049/250000)⟩⟩, ⟨.polynomial 28, [77, 76, 16], ⟨78, true, (393323/1000000)⟩⟩, ⟨.polynomial 79, [44, 23, 17], ⟨568, true, (411131/1000000)⟩⟩]
def state57 : List Endpoint := [⟨568, true, (411131/1000000)⟩, ⟨78, true, (393323/1000000)⟩, ⟨18, true, (106049/250000)⟩, ⟨37, true, (378453/1000000)⟩, ⟨34, true, (512817/1000000)⟩, ⟨27, true, (158153/500000)⟩, ⟨12, true, (301943/1000000)⟩, ⟨25, true, (111139/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 31, [6], ⟨15, true, (301943/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [61, 76, 29, 84, 40, 31, 72], ⟨356, true, (60743/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [62, 77, 30, 85, 5, 45, 71], ⟨367, true, (96683/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [63, 78, 31, 86, 28, 79, 26], ⟨567, true, (55261/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [63, 2, 31, 86, 36, 76, 71], ⟨468, true, (159519/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [64, 75, 30, 8, 43, 27], ⟨578, true, (93517/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [63, 1, 84, 87, 39, 8], ⟨16, true, (29041/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [64, 2, 85, 88, 66, 81, 29], ⟨356, false, (126443/200000)⟩⟩]
def state58 : List Endpoint := [⟨356, false, (126443/200000)⟩, ⟨16, true, (29041/250000)⟩, ⟨578, true, (93517/1000000)⟩, ⟨468, true, (159519/500000)⟩, ⟨567, true, (55261/500000)⟩, ⟨367, true, (96683/500000)⟩, ⟨356, true, (60743/125000)⟩, ⟨15, true, (301943/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [64, 8, 86, 35, 92, 38, 85], ⟨236, true, (128249/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [65, 3, 10, 34, 93, 39, 86], ⟨237, true, (242079/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [52, 28, 88, 89, 35, 48], ⟨56, true, (66651/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [20, 81, 87, 1, 18, 50], ⟨57, true, (78757/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [21, 82, 88, 2, 41, 38, 68], ⟨78, false, (604419/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [68, 81, 89, 25, 19, 46, 12], ⟨17, true, (8271/25000)⟩⟩, ⟨.polynomial 35, [13, 68], ⟨156, true, (62141/250000)⟩⟩, ⟨.polynomial 37, [94, 11], ⟨58, true, (177593/250000)⟩⟩]
def state59 : List Endpoint := [⟨58, true, (177593/250000)⟩, ⟨156, true, (62141/250000)⟩, ⟨17, true, (8271/25000)⟩, ⟨78, false, (604419/1000000)⟩, ⟨57, true, (78757/500000)⟩, ⟨56, true, (66651/500000)⟩, ⟨237, true, (242079/1000000)⟩, ⟨236, true, (128249/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨58, true, (177593/250000)⟩, ⟨156, true, (62141/250000)⟩, ⟨17, true, (8271/25000)⟩, ⟨78, false, (604419/1000000)⟩, ⟨57, true, (78757/500000)⟩, ⟨56, true, (66651/500000)⟩, ⟨237, true, (242079/1000000)⟩, ⟨236, true, (128249/1000000)⟩, ⟨356, false, (126443/200000)⟩, ⟨16, true, (29041/250000)⟩, ⟨468, true, (159519/500000)⟩, ⟨567, true, (55261/500000)⟩, ⟨367, true, (96683/500000)⟩, ⟨356, true, (60743/125000)⟩, ⟨15, true, (301943/1000000)⟩, ⟨78, true, (393323/1000000)⟩, ⟨34, true, (512817/1000000)⟩, ⟨27, true, (158153/500000)⟩, ⟨24, true, (4173/10000)⟩, ⟨235, false, (681769/1000000)⟩, ⟨136, true, (100309/500000)⟩, ⟨128, true, (4739/15625)⟩, ⟨127, true, (139197/500000)⟩, ⟨268, true, (2216/15625)⟩, ⟨256, true, (109131/500000)⟩, ⟨168, true, (215253/1000000)⟩, ⟨358, true, (50677/500000)⟩, ⟨38, true, (110477/1000000)⟩, ⟨568, false, (1297/2000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨468, false, (566989/1000000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 20, 21, 24, 25, 26, 27, 29, 31, 32, 37, 38, 42, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 39, [62, 5, 24], ⟨25, true, (111141/250000)⟩⟩, ⟨.polynomial 0, [63, 10, 55], ⟨12, true, (75541/250000)⟩⟩, ⟨.polynomial 81, [63, 7, 15], ⟨35, true, (356123/500000)⟩⟩, ⟨.polynomial 66, [64, 12, 23], ⟨13, true, (204891/500000)⟩⟩, ⟨.polynomial 42, [65, 62, 16], ⟨37, true, (189683/500000)⟩⟩, ⟨.polynomial 44, [64, 7, 50], ⟨14, true, (12921/25000)⟩⟩, ⟨.polynomial 1, [66, 63, 16], ⟨48, true, (252519/500000)⟩⟩, ⟨.polynomial 67, [16, 64, 32], ⟨18, true, (424417/1000000)⟩⟩]
def state60 : List Endpoint := [⟨18, true, (424417/1000000)⟩, ⟨48, true, (252519/500000)⟩, ⟨14, true, (12921/25000)⟩, ⟨37, true, (189683/500000)⟩, ⟨13, true, (204891/500000)⟩, ⟨35, true, (356123/500000)⟩, ⟨12, true, (75541/250000)⟩, ⟨25, true, (111141/250000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 45, [14, 63, 57], ⟨235, true, (428079/1000000)⟩⟩, ⟨.polynomial 68, [72, 9, 8, 36, 47], ⟨28, true, (8213/62500)⟩⟩, ⟨.polynomial 69, [4, 67, 70, 2, 46], ⟨16, true, (29063/250000)⟩⟩, ⟨.polynomial 73, [15, 68, 11, 69, 14], ⟨56, true, (66769/500000)⟩⟩, ⟨.polynomial 48, [75, 62, 8, 3, 50], ⟨123, true, (245169/1000000)⟩⟩, ⟨.polynomial 8, [76, 39, 10, 69, 32], ⟨38, true, (110983/1000000)⟩⟩, ⟨.polynomial 9, [13, 63, 11, 69, 33], ⟨57, true, (789/5000)⟩⟩, ⟨.polynomial 76, [0, 41, 15, 64, 53], ⟨578, true, (93621/1000000)⟩⟩]
def state61 : List Endpoint := [⟨578, true, (93621/1000000)⟩, ⟨57, true, (789/5000)⟩, ⟨38, true, (110983/1000000)⟩, ⟨123, true, (245169/1000000)⟩, ⟨56, true, (66769/500000)⟩, ⟨16, true, (29063/250000)⟩, ⟨28, true, (8213/62500)⟩, ⟨235, true, (428079/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 49, [66, 27, 65, 17, 24], ⟨157, true, (110759/1000000)⟩⟩, ⟨.polynomial 11, [3, 63, 17, 68, 53], ⟨358, true, (101443/1000000)⟩⟩, ⟨.polynomial 80, [72, 18, 41, 32, 39, 6, 58], ⟨168, true, (43301/200000)⟩⟩, ⟨.polynomial 15, [80, 41, 77, 6, 14, 73, 58], ⟨367, true, (193749/1000000)⟩⟩, ⟨.polynomial 17, [78, 41, 35, 74, 77, 42, 59], ⟨678, true, (209217/1000000)⟩⟩, ⟨.polynomial 55, [37, 75, 73, 83, 15, 28, 58], ⟨246, true, (232499/1000000)⟩⟩, ⟨.polynomial 18, [19, 76, 72, 84, 36, 29, 59], ⟨256, true, (109421/500000)⟩⟩, ⟨.polynomial 78, [5, 85, 23, 30, 9, 0, 61], ⟨268, true, (28483/200000)⟩⟩]
def state62 : List Endpoint := [⟨268, true, (28483/200000)⟩, ⟨256, true, (109421/500000)⟩, ⟨246, true, (232499/1000000)⟩, ⟨678, true, (209217/1000000)⟩, ⟨367, true, (193749/1000000)⟩, ⟨168, true, (43301/200000)⟩, ⟨358, true, (101443/1000000)⟩, ⟨157, true, (110759/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 56, [72, 86, 26, 31, 19, 78, 61], ⟨267, true, (2617/20000)⟩⟩, ⟨.polynomial 19, [75, 42, 39, 31, 21, 80, 63], ⟨127, true, (56007/200000)⟩⟩, ⟨.polynomial 57, [44, 75, 85, 17, 43, 79, 64], ⟨247, true, (33567/250000)⟩⟩, ⟨.polynomial 75, [25, 9, 19, 18, 17, 77, 65], ⟨128, true, (305887/1000000)⟩⟩, ⟨.polynomial 20, [91, 29, 19, 17, 25, 82, 68], ⟨136, true, (201623/1000000)⟩⟩, ⟨.polynomial 59, [60, 28, 67], ⟨235, false, (680931/1000000)⟩⟩, ⟨.polynomial 21, [92, 90, 8], ⟨24, true, (418499/1000000)⟩⟩, ⟨.polynomial 22, [93, 19, 8], ⟨25, true, (22269/50000)⟩⟩]
def state63 : List Endpoint := [⟨25, true, (22269/50000)⟩, ⟨24, true, (418499/1000000)⟩, ⟨235, false, (680931/1000000)⟩, ⟨136, true, (201623/1000000)⟩, ⟨128, true, (305887/1000000)⟩, ⟨247, true, (33567/250000)⟩, ⟨127, true, (56007/200000)⟩, ⟨267, true, (2617/20000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 61, [94, 21, 86], ⟨12, true, (75563/250000)⟩⟩, ⟨.polynomial 62, [95, 91, 8], ⟨27, true, (6337/20000)⟩⟩, ⟨.polynomial 82, [95, 22, 47], ⟨35, true, (356241/500000)⟩⟩, ⟨.polynomial 25, [96, 93, 15], ⟨37, true, (379749/1000000)⟩⟩, ⟨.polynomial 72, [29, 71, 66], ⟨45, false, (620457/1000000)⟩⟩, ⟨.polynomial 63, [26, 94, 18], ⟨18, true, (425757/1000000)⟩⟩, ⟨.polynomial 28, [96, 95, 17], ⟨78, true, (395217/1000000)⟩⟩, ⟨.polynomial 79, [50, 23, 18], ⟨568, true, (5167/12500)⟩⟩]
def state64 : List Endpoint := [⟨568, true, (5167/12500)⟩, ⟨78, true, (395217/1000000)⟩, ⟨18, true, (425757/1000000)⟩, ⟨45, false, (620457/1000000)⟩, ⟨37, true, (379749/1000000)⟩, ⟨35, true, (356241/500000)⟩, ⟨27, true, (6337/20000)⟩, ⟨12, true, (75563/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨568, true, (5167/12500)⟩, ⟨78, true, (395217/1000000)⟩, ⟨18, true, (425757/1000000)⟩, ⟨45, false, (620457/1000000)⟩, ⟨37, true, (379749/1000000)⟩, ⟨35, true, (356241/500000)⟩, ⟨27, true, (6337/20000)⟩, ⟨12, true, (75563/250000)⟩, ⟨25, true, (22269/50000)⟩, ⟨24, true, (418499/1000000)⟩, ⟨235, false, (680931/1000000)⟩, ⟨136, true, (201623/1000000)⟩, ⟨128, true, (305887/1000000)⟩, ⟨247, true, (33567/250000)⟩, ⟨127, true, (56007/200000)⟩, ⟨268, true, (28483/200000)⟩, ⟨256, true, (109421/500000)⟩, ⟨678, true, (209217/1000000)⟩, ⟨168, true, (43301/200000)⟩, ⟨358, true, (101443/1000000)⟩, ⟨157, true, (110759/1000000)⟩, ⟨57, true, (789/5000)⟩, ⟨38, true, (110983/1000000)⟩, ⟨56, true, (66769/500000)⟩, ⟨16, true, (29063/250000)⟩, ⟨28, true, (8213/62500)⟩, ⟨235, true, (428079/1000000)⟩, ⟨48, true, (252519/500000)⟩, ⟨14, true, (12921/25000)⟩, ⟨58, true, (177593/250000)⟩, ⟨17, true, (8271/25000)⟩, ⟨78, false, (604419/1000000)⟩, ⟨237, true, (242079/1000000)⟩, ⟨568, false, (1297/2000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨468, false, (566989/1000000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 21, 22, 23, 25, 26, 28, 29, 30, 31, 33, 34, 40, 42, 43, 46, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 83, [30, 34], ⟨79, true, (31289/125000)⟩⟩, ⟨.polynomial 31, [8], ⟨15, true, (75563/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [46, 60, 26, 68, 7, 28, 57], ⟨356, true, (121803/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [47, 61, 27, 69, 7, 35, 56], ⟨367, true, (194517/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [48, 62, 28, 70, 25, 63, 24], ⟨567, true, (22143/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [48, 2, 28, 70, 32, 61, 56], ⟨468, true, (322037/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [49, 60, 27, 10, 35, 25], ⟨578, true, (93637/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [10, 59, 28, 70, 29, 63, 26], ⟨378, true, (303/3125)⟩⟩]
def state65 : List Endpoint := [⟨378, true, (303/3125)⟩, ⟨578, true, (93637/1000000)⟩, ⟨468, true, (322037/1000000)⟩, ⟨567, true, (22143/200000)⟩, ⟨367, true, (194517/1000000)⟩, ⟨356, true, (121803/250000)⟩, ⟨15, true, (75563/250000)⟩, ⟨79, true, (31289/125000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [49, 2, 69, 72, 36, 10], ⟨16, true, (58209/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [50, 3, 70, 73, 52, 66, 28], ⟨356, false, (158051/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [50, 10, 71, 33, 77, 36, 70], ⟨236, true, (128553/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [51, 4, 12, 32, 78, 37, 71], ⟨237, true, (244089/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [43, 29, 73, 74, 33, 41], ⟨56, true, (66791/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [23, 67, 72, 1, 21, 18], ⟨57, true, (79069/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [24, 68, 73, 2, 39, 36, 54], ⟨78, false, (60397/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [54, 67, 74, 28, 22, 43, 13], ⟨17, true, (165587/500000)⟩⟩]
def state66 : List Endpoint := [⟨17, true, (165587/500000)⟩, ⟨78, false, (60397/100000)⟩, ⟨57, true, (79069/500000)⟩, ⟨56, true, (66791/500000)⟩, ⟨237, true, (244089/1000000)⟩, ⟨236, true, (128553/1000000)⟩, ⟨356, false, (158051/250000)⟩, ⟨16, true, (58209/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 35, [14, 54], ⟨156, true, (124409/500000)⟩⟩, ⟨.polynomial 37, [79, 12], ⟨58, true, (142113/200000)⟩⟩, ⟨.polynomial 39, [84, 5, 34], ⟨25, true, (27839/62500)⟩⟩, ⟨.polynomial 81, [84, 6, 16], ⟨35, true, (356897/500000)⟩⟩, ⟨.polynomial 66, [85, 11, 31], ⟨13, true, (411041/1000000)⟩⟩, ⟨.polynomial 42, [86, 83, 17], ⟨37, true, (380517/1000000)⟩⟩, ⟨.polynomial 44, [85, 6, 72], ⟨14, true, (258587/500000)⟩⟩, ⟨.polynomial 1, [87, 84, 17], ⟨48, true, (508037/1000000)⟩⟩]
def state67 : List Endpoint := [⟨48, true, (508037/1000000)⟩, ⟨14, true, (258587/500000)⟩, ⟨37, true, (380517/1000000)⟩, ⟨13, true, (411041/1000000)⟩, ⟨35, true, (356897/500000)⟩, ⟨25, true, (27839/62500)⟩, ⟨58, true, (142113/200000)⟩, ⟨156, true, (124409/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 84, [87, 23, 71], ⟨49, true, (54539/125000)⟩⟩, ⟨.polynomial 67, [16, 86, 43], ⟨18, true, (425923/1000000)⟩⟩, ⟨.polynomial 45, [14, 85, 80], ⟨235, true, (430089/1000000)⟩⟩, ⟨.polynomial 46, [79, 75, 22], ⟨456, true, (59343/200000)⟩⟩, ⟨.polynomial 73, [14, 89, 10, 90, 13], ⟨56, true, (133763/1000000)⟩⟩, ⟨.polynomial 85, [13, 90, 3, 91, 14], ⟨16, true, (58289/500000)⟩⟩, ⟨.polynomial 48, [97, 85, 9, 3, 73], ⟨123, true, (246727/1000000)⟩⟩, ⟨.polynomial 8, [98, 50, 11, 91, 41], ⟨38, true, (111343/1000000)⟩⟩]
def state68 : List Endpoint := [⟨38, true, (111343/1000000)⟩, ⟨123, true, (246727/1000000)⟩, ⟨16, true, (58289/500000)⟩, ⟨56, true, (133763/1000000)⟩, ⟨456, true, (59343/200000)⟩, ⟨235, true, (430089/1000000)⟩, ⟨18, true, (425923/1000000)⟩, ⟨49, true, (54539/125000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨38, true, (111343/1000000)⟩, ⟨123, true, (246727/1000000)⟩, ⟨16, true, (58289/500000)⟩, ⟨56, true, (133763/1000000)⟩, ⟨456, true, (59343/200000)⟩, ⟨235, true, (430089/1000000)⟩, ⟨49, true, (54539/125000)⟩, ⟨48, true, (508037/1000000)⟩, ⟨14, true, (258587/500000)⟩, ⟨37, true, (380517/1000000)⟩, ⟨35, true, (356897/500000)⟩, ⟨25, true, (27839/62500)⟩, ⟨58, true, (142113/200000)⟩, ⟨156, true, (124409/500000)⟩, ⟨17, true, (165587/500000)⟩, ⟨78, false, (60397/100000)⟩, ⟨236, true, (128553/1000000)⟩, ⟨356, false, (158051/250000)⟩, ⟨378, true, (303/3125)⟩, ⟨567, true, (22143/200000)⟩, ⟨356, true, (121803/250000)⟩, ⟨15, true, (75563/250000)⟩, ⟨78, true, (395217/1000000)⟩, ⟨27, true, (6337/20000)⟩, ⟨24, true, (418499/1000000)⟩, ⟨235, false, (680931/1000000)⟩, ⟨128, true, (305887/1000000)⟩, ⟨127, true, (56007/200000)⟩, ⟨268, true, (28483/200000)⟩, ⟨358, true, (101443/1000000)⟩, ⟨568, false, (1297/2000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨468, false, (566989/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 21, 22, 24, 27, 29, 30, 33, 38, 41, 42, 44, 46, 47, 51, 65, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 9, [11, 47, 10, 52, 25], ⟨57, true, (158323/1000000)⟩⟩, ⟨.polynomial 76, [0, 30, 13, 48, 39], ⟨578, true, (46859/500000)⟩⟩, ⟨.polynomial 49, [50, 21, 49, 15, 19], ⟨157, true, (6933/62500)⟩⟩, ⟨.polynomial 11, [3, 47, 15, 52, 39], ⟨358, true, (12689/125000)⟩⟩, ⟨.polynomial 80, [55, 16, 32, 25, 30, 7, 44], ⟨168, true, (43491/200000)⟩⟩, ⟨.polynomial 53, [55, 59, 9, 5, 25, 12, 40], ⟨346, true, (83299/250000)⟩⟩, ⟨.polynomial 15, [64, 33, 61, 7, 15, 57, 45], ⟨367, true, (194683/1000000)⟩⟩, ⟨.polynomial 17, [62, 33, 29, 58, 61, 34, 46], ⟨678, true, (52633/250000)⟩⟩]
def state69 : List Endpoint := [⟨678, true, (52633/250000)⟩, ⟨367, true, (194683/1000000)⟩, ⟨346, true, (83299/250000)⟩, ⟨168, true, (43491/200000)⟩, ⟨358, true, (12689/125000)⟩, ⟨157, true, (6933/62500)⟩, ⟨578, true, (46859/500000)⟩, ⟨57, true, (158323/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 56, [54, 67, 22, 24, 17, 59, 45], ⟨267, true, (13123/100000)⟩⟩, ⟨.polynomial 57, [33, 56, 65, 14, 32, 59, 47], ⟨247, true, (67343/500000)⟩⟩, ⟨.polynomial 86, [15, 17, 21, 59, 42, 41, 48], ⟨248, true, (225813/1000000)⟩⟩, ⟨.polynomial 20, [71, 24, 16, 13, 21, 62, 51], ⟨136, true, (25301/125000)⟩⟩, ⟨.polynomial 58, [72, 10, 17, 34, 23, 30, 50], ⟨278, true, (253147/1000000)⟩⟩, ⟨.polynomial 61, [72, 15, 64], ⟨12, true, (151289/500000)⟩⟩, ⟨.polynomial 61, [53, 16, 65], ⟨26, false, (223829/1000000)⟩⟩, ⟨.polynomial 62, [74, 70, 6], ⟨27, true, (31723/100000)⟩⟩]
def state70 : List Endpoint := [⟨27, true, (31723/100000)⟩, ⟨26, false, (223829/1000000)⟩, ⟨12, true, (151289/500000)⟩, ⟨278, true, (253147/1000000)⟩, ⟨136, true, (25301/125000)⟩, ⟨248, true, (225813/1000000)⟩, ⟨247, true, (67343/500000)⟩, ⟨267, true, (13123/100000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 23, [74, 73, 10], ⟨34, true, (129799/250000)⟩⟩, ⟨.polynomial 82, [75, 20, 37], ⟨35, true, (28559/40000)⟩⟩, ⟨.polynomial 25, [76, 73, 11], ⟨37, true, (380683/1000000)⟩⟩, ⟨.polynomial 63, [21, 73, 14], ⟨18, true, (427033/1000000)⟩⟩, ⟨.polynomial 28, [75, 74, 12], ⟨78, true, (99133/250000)⟩⟩, ⟨.polynomial 87, [11, 73, 66], ⟨245, true, (160343/500000)⟩⟩, ⟨.polynomial 64, [74, 9, 20], ⟨258, true, (87973/200000)⟩⟩, ⟨.polynomial 79, [42, 21, 15], ⟨568, true, (82993/200000)⟩⟩]
def state71 : List Endpoint := [⟨568, true, (82993/200000)⟩, ⟨258, true, (87973/200000)⟩, ⟨245, true, (160343/500000)⟩, ⟨78, true, (99133/250000)⟩, ⟨18, true, (427033/1000000)⟩, ⟨37, true, (380683/1000000)⟩, ⟨35, true, (28559/40000)⟩, ⟨34, true, (129799/250000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 31, [10], ⟨15, true, (151289/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [64, 76, 27, 84, 7, 30, 73], ⟨356, true, (122019/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [65, 77, 28, 85, 25, 78, 23], ⟨567, true, (110863/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [65, 1, 30, 85, 34, 76, 71], ⟨468, true, (324113/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [66, 75, 27, 9, 35, 77, 72], ⟨478, true, (137037/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [67, 76, 28, 10, 41, 25], ⟨578, true, (9373/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [66, 2, 84, 87, 68, 80, 26], ⟨356, false, (126439/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [66, 7, 85, 34, 91, 36, 84], ⟨236, true, (64383/500000)⟩⟩]
def state72 : List Endpoint := [⟨236, true, (64383/500000)⟩, ⟨356, false, (126439/200000)⟩, ⟨578, true, (9373/100000)⟩, ⟨478, true, (137037/1000000)⟩, ⟨468, true, (324113/1000000)⟩, ⟨567, true, (110863/1000000)⟩, ⟨356, true, (122019/250000)⟩, ⟨15, true, (151289/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨236, true, (64383/500000)⟩, ⟨356, false, (126439/200000)⟩, ⟨578, true, (9373/100000)⟩, ⟨478, true, (137037/1000000)⟩, ⟨468, true, (324113/1000000)⟩, ⟨567, true, (110863/1000000)⟩, ⟨15, true, (151289/500000)⟩, ⟨258, true, (87973/200000)⟩, ⟨245, true, (160343/500000)⟩, ⟨78, true, (99133/250000)⟩, ⟨18, true, (427033/1000000)⟩, ⟨35, true, (28559/40000)⟩, ⟨34, true, (129799/250000)⟩, ⟨27, true, (31723/100000)⟩, ⟨26, false, (223829/1000000)⟩, ⟨12, true, (151289/500000)⟩, ⟨136, true, (25301/125000)⟩, ⟨248, true, (225813/1000000)⟩, ⟨247, true, (67343/500000)⟩, ⟨678, true, (52633/250000)⟩, ⟨57, true, (158323/1000000)⟩, ⟨456, true, (59343/200000)⟩, ⟨235, true, (430089/1000000)⟩, ⟨49, true, (54539/125000)⟩, ⟨48, true, (508037/1000000)⟩, ⟨14, true, (258587/500000)⟩, ⟨58, true, (142113/200000)⟩, ⟨17, true, (165587/500000)⟩, ⟨78, false, (60397/100000)⟩, ⟨568, false, (1297/2000)⟩, ⟨458, false, (249/1000)⟩, ⟨468, false, (566989/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 24, 31, 36, 37, 38, 39, 40, 44, 46, 47, 62, 63, 65, 66, 67, 73, 74, 75, 77, 79, 81, 83, 84, 85, 86, 87, 89, 92] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [33, 2, 9, 20, 46, 22, 42], ⟨237, true, (245501/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,1, true⟩, [29, 20, 44, 45, 28, 11], ⟨16, true, (116749/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [34, 39, 43, 20, 17, 27, 8], ⟨17, true, (331501/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 4,8, false⟩, [32, 22, 5, 8, 33, 34], ⟨478, false, (91707/250000)⟩⟩]
def state73 : List Endpoint := [⟨478, false, (91707/250000)⟩, ⟨17, true, (331501/1000000)⟩, ⟨16, true, (116749/1000000)⟩, ⟨237, true, (245501/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-151289/500000),[])]
def factor1 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-129799/250000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-28559/40000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-508037/1000000),[])]
def factor4 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-142113/200000),[])]
def factor5 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-54539/125000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2]), (-1,[1]), ((-430089/1000000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-225813/1000000),[])]
def factor9 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-87973/200000),[])]
def factor10 : Polynomial := [((339657/500000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor11 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6]), ((223829/1000000),[])]
def factor15 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-64383/500000),[])]
def factor16 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-324113/1000000),[])]
def factor17 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((140657/200000),[]), (1,[3, 6])]
def factor18 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-116749/1000000),[])]
def factor19 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-25301/125000),[])]
def factor20 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-31723/100000),[])]
def factor21 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-245501/1000000),[])]
def factor22 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-137037/1000000),[])]
def factor23 : Polynomial := [(-1,[8, 11]), (1,[3, 8]), (1,[11]), (1,[9, 10]), (-1,[9]), (-1,[3, 10]), ((91707/250000),[])]
def factor24 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-331501/1000000),[])]
def factor25 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((126439/200000),[])]
def factor29 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-99133/250000),[])]
def factor32 : Polynomial := [(1,[5]),(-1,[3])]
def factor33 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), ((-93/250),[])]
def factor34 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[6]), (-1,[1])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state73, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨12, true, (151289/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((151289/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨34, true, (129799/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((129799/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (28559/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((28559/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (508037/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((508037/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (142113/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((142113/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (54539/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((54539/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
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
  · have he := hb (⟨235, true, (430089/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((430089/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (225813/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((225813/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨258, true, (87973/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((87973/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, true, (160343/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((160343/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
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
  · have he := hb (⟨26, false, (223829/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,6)) ≤ (((223829/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (64383/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((64383/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (324113/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((324113/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨456, true, (59343/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((59343/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (116749/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((116749/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (25301/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((25301/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨27, true, (31723/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((31723/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (245501/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((245501/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (137037/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((137037/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, false, (91707/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,7,8)) ≤ (((91707/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (331501/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((331501/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, false, (126439/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((126439/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (99133/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((99133/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.depth_factors.2
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 3).2.2.2) (p.square 3).1
    change 0 ≤ (1-(X 3).2)*(X 3).1 at hExtra
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]
  · have he := p.projected_budgets.2.t3
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order.1
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((124329/500000),(87701/250000)), ((100459/250000),(223203/500000)), ((33277/40000),(107621/125000)), ((150967/200000),(13547/15625)), ((251421/500000),(205699/250000)), ((749921/1000000),(13547/15625)), ((39077/250000),(49117/250000)), ((8719/31250),(178657/500000)), ((15839/31250),(94501/125000)), ((605327/1000000),(782271/1000000)), ((2439/2500),1), ((201511/1000000),(63419/200000)), ((94/625),(22173/50000)), ((811257/1000000),1)]

def box0 : Box := [((31/251),(87701/250000)), ((100459/250000),(31657/55000)), ((125231/200000),(220/251)), ((315771/500000),(220/251)), ((23343/55000),(220/251)), ((162299/250000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((534039/1000000),1), ((31/251),(184229/500000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(87701/250000)⟩, ⟨0,1,true,(100459/250000)⟩, ⟨0,5,true,(162299/250000)⟩, ⟨1,3,true,(542923/1000000)⟩, ⟨2,2,true,(125231/200000)⟩, ⟨3,3,true,(315771/500000)⟩, ⟨3,10,true,(534039/1000000)⟩, ⟨3,11,false,(184229/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(87701/250000)), ((100459/250000),(223203/500000)), ((33277/40000),(220/251)), ((315771/500000),(220/251)), ((23343/55000),(220/251)), ((162299/250000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((6769/8000),1), ((19593/100000),(184229/500000)), ((31/251),(31657/55000)), ((622563/1000000),1)]
def cutGroup1 : List Cut := [⟨4,10,true,(15753/20000)⟩, ⟨5,13,true,(622563/1000000)⟩, ⟨6,2,true,(654239/1000000)⟩, ⟨6,11,true,(19593/100000)⟩, ⟨7,1,false,(223203/500000)⟩, ⟨7,2,true,(33277/40000)⟩, ⟨8,10,true,(39659/50000)⟩, ⟨9,10,true,(6769/8000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(87701/250000)), ((100459/250000),(223203/500000)), ((33277/40000),(863349/1000000)), ((374627/500000),(220/251)), ((23343/55000),(420601/500000)), ((162299/250000),(870419/1000000)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((2439/2500),1), ((19593/100000),(32317/100000)), ((31/251),(31657/55000)), ((811257/1000000),1)]
def cutGroup2 : List Cut := [⟨10,4,false,(420601/500000)⟩, ⟨11,2,false,(863349/1000000)⟩, ⟨11,3,true,(374627/500000)⟩, ⟨11,10,true,(2439/2500)⟩, ⟨11,11,false,(32317/100000)⟩, ⟨12,13,true,(754553/1000000)⟩, ⟨13,5,false,(870419/1000000)⟩, ⟨13,13,true,(811257/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(87701/250000)), ((100459/250000),(223203/500000)), ((33277/40000),(863349/1000000)), ((374627/500000),(220/251)), ((23343/55000),(836389/1000000)), ((162299/250000),(870419/1000000)), ((39077/250000),(354067/1000000)), ((8719/31250),(239193/500000)), ((31/251),(220/251)), ((31/251),(220/251)), ((2439/2500),1), ((19593/100000),(32317/100000)), ((31/251),(31657/55000)), ((811257/1000000),1)]
def cutGroup3 : List Cut := [⟨14,7,false,(799999/1000000)⟩, ⟨15,7,true,(8719/31250)⟩, ⟨16,6,false,(523759/1000000)⟩, ⟨17,4,false,(836389/1000000)⟩, ⟨17,7,false,(123117/200000)⟩, ⟨18,6,true,(39077/250000)⟩, ⟨19,6,false,(354067/1000000)⟩, ⟨19,7,false,(239193/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(87701/250000)), ((100459/250000),(223203/500000)), ((33277/40000),(863349/1000000)), ((374627/500000),(220/251)), ((23343/55000),(836389/1000000)), ((749921/1000000),(870419/1000000)), ((39077/250000),(49117/250000)), ((8719/31250),(239193/500000)), ((110957/250000),(798643/1000000)), ((132987/250000),(782271/1000000)), ((2439/2500),1), ((19593/100000),(32317/100000)), ((31/251),(31657/55000)), ((811257/1000000),1)]
def cutGroup4 : List Cut := [⟨20,9,true,(7453/20000)⟩, ⟨21,9,true,(132987/250000)⟩, ⟨22,8,false,(798643/1000000)⟩, ⟨23,8,true,(63313/500000)⟩, ⟨24,8,true,(110957/250000)⟩, ⟨25,9,false,(782271/1000000)⟩, ⟨26,5,true,(749921/1000000)⟩, ⟨26,6,false,(49117/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((124329/500000),(87701/250000)), ((100459/250000),(223203/500000)), ((33277/40000),(863349/1000000)), ((374627/500000),(870419/1000000)), ((247557/500000),(205699/250000)), ((749921/1000000),(870419/1000000)), ((39077/250000),(49117/250000)), ((8719/31250),(178657/500000)), ((15839/31250),(94501/125000)), ((605327/1000000),(782271/1000000)), ((2439/2500),1), ((19593/100000),(32317/100000)), ((31/251),(31657/55000)), ((811257/1000000),1)]
def cutGroup5 : List Cut := [⟨26,7,false,(178657/500000)⟩, ⟨27,8,false,(94501/125000)⟩, ⟨28,4,false,(205699/250000)⟩, ⟨29,0,true,(124329/500000)⟩, ⟨30,8,true,(15839/31250)⟩, ⟨31,9,true,(605327/1000000)⟩, ⟨32,3,false,(870419/1000000)⟩, ⟨33,4,true,(247557/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((124329/500000),(87701/250000)), ((100459/250000),(223203/500000)), ((33277/40000),(107621/125000)), ((150967/200000),(13547/15625)), ((251421/500000),(205699/250000)), ((749921/1000000),(13547/15625)), ((39077/250000),(49117/250000)), ((8719/31250),(178657/500000)), ((15839/31250),(94501/125000)), ((605327/1000000),(782271/1000000)), ((2439/2500),1), ((201511/1000000),(63419/200000)), ((31/251),(22173/50000)), ((811257/1000000),1)]
def cutGroup6 : List Cut := [⟨34,11,true,(201511/1000000)⟩, ⟨35,2,false,(107621/125000)⟩, ⟨35,3,true,(150967/200000)⟩, ⟨35,11,false,(63419/200000)⟩, ⟨36,3,false,(13547/15625)⟩, ⟨36,4,true,(251421/500000)⟩, ⟨36,12,false,(22173/50000)⟩, ⟨37,5,false,(13547/15625)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨38,12,true,(94/625)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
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
  exact hbox

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state73, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor39.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor39 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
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
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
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
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  exact coordinate_false p hs hstate73

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rppmpp
