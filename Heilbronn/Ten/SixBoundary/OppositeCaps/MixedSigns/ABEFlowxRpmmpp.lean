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

/-! The scalar contradiction of the AB/EF route rpmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rpmmpp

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

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (0,8,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,8,2) false, Bracket.fact (6,8,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (6,8,0) true, Bracket.fact (4,6,1) false, Bracket.fact (4,6,9) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,1) false, Bracket.fact (6,9,3) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,3) true, Bracket.fact (5,6,3) true, Bracket.fact (6,0,9) false, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (4,6,9) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (5,6,3) true) :: (Bracket.fact (6,0,9) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨2, .central false, .hull 3, .hull 6, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨2, .central false, .hull 4, .hull 6, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨0, .hull 4, .central false, .hull 2, false, false⟩, ⟨6, .hull 6, .central false, .hull 4, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,8,2) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (6,8,0) true) :: (Bracket.fact (4,6,1) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨0, .hull 3, .central false, .hull 2, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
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
  have hf19 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,5,6) true
    change 0 < sarea (W 2) (W 5) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (2,5,6) true) :: tb19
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

def seeds : List Endpoint := [⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨139, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (279/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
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
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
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
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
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
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,2,3) 6
def clause : Clause := [[(1,[23]), (-1,[26]), (-1,[236]), (-1,[36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,4,1⟩
def clause : Clause := [[(-1,[23, 14]), (1,[24, 13]), (-1,[12, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(-1,[245, 269]), (1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 3 2 4 1 9
def clause : Clause := [[(1,[124, 39]), (-1,[149, 23]), (-1,[129, 34]), (-1,[249, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 3 2 5 1 6
def clause : Clause := [[(-1,[125, 36]), (1,[156, 23]), (-1,[126, 35]), (-1,[256, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(-1,[256, 39]), (1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 1 6 7
def clause : Clause := [[(-1,[126, 37]), (1,[167, 23]), (-1,[267, 13]), (-1,[127, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 3 2 6 7 9
def clause : Clause := [[(-1,[267, 39]), (1,[679, 23]), (-1,[279, 36]), (-1,[269, 37])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 1 2 4 7 9
def clause : Clause := [[(-1,[247, 19]), (-1,[479, 12]), (-1,[279, 14]), (1,[249, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (-1,[124, 36]), (1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 7 2 3 4 1
def clause : Clause := [[(-1,[234, 17]), (-1,[134, 27]), (1,[124, 37]), (-1,[123, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 6 0 2 4 1
def clause : Clause := [[(1,[24, 136]), (-1,[124, 36]), (-1,[14, 236]), (-1,[12, 346])]]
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
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[(2,3,4)]),(-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [((249/1000),[]), (-1,[(2,3,8)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := earSupportTerms (3,4,5,6,2) true (1399489/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨2,0,3,5,6⟩
def clause : Clause := [[(-1,[23, 256]), (1,[25, 236]), (-1,[26, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨4,0,2,3,1⟩
def clause : Clause := [[(-1,[24, 134]), (1,[34, 124]), (-1,[14, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨4,3,1,6,7⟩
def clause : Clause := [[(-1,[134, 467]), (-1,[346, 147]), (1,[347, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 0 1 2 4 5 9
def clause : Clause := [[(-1,[245, 19]), (1,[459, 12]), (-1,[259, 14]), (1,[249, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 0 6 2 3 5 1
def clause : Clause := [[(-1,[235, 16]), (-1,[135, 26]), (-1,[125, 36]), (1,[123, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 0 6 2 3 1 7
def clause : Clause := [[(1,[123, 67]), (-1,[137, 26]), (-1,[127, 36]), (-1,[237, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 2 4 0 3 1 9
def clause : Clause := [[(-1,[13, 249]), (-1,[139, 24]), (-1,[19, 234]), (1,[39, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(-1,[36, 249]), (1,[369, 24]), (-1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 2 9 4 5 1 6
def clause : Clause := [[(-1,[145, 269]), (1,[156, 249]), (-1,[146, 259]), (-1,[456, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,2,3,6)
def clause : Clause := [[(1,[23]), (-1,[36]), (-1,[26]), (-1,[236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,2,4,1)
def clause : Clause := [[(-1,[24]), (-1,[14]), (1,[12]), (1,[124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [[(-1,[26]), (-1,[67]), (1,[27]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨2,3,5,6,9⟩
def clause : Clause := [[(-1,[235, 269]), (1,[236, 259]), (-1,[239, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 0 9 2 3 4 1
def clause : Clause := [[(-1,[234, 19]), (-1,[134, 29]), (1,[124, 39]), (-1,[123, 49])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 4 1 0 2 3 9
def clause : Clause := [[(-1,[23, 149]), (-1,[239, 14]), (1,[39, 124]), (-1,[29, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (2,4,5,9)
def clause : Clause := [[(-1,[245]), (-1,[259]), (1,[249]), (1,[459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 3 6 0 2 4 9
def clause : Clause := [[(1,[24, 369]), (-1,[249, 36]), (-1,[49, 236]), (-1,[29, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(1,[246, 167]), (-1,[126, 467]), (-1,[267, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 2 5 0 3 6 9
def clause : Clause := [[(-1,[36, 259]), (1,[369, 25]), (-1,[69, 235]), (-1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.supportPent (2,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 5 9 0 2 4 1
def clause : Clause := [[(-1,[24, 159]), (1,[124, 59]), (-1,[14, 259]), (1,[12, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (2,3,4,8)
def clause : Clause := [[(-1,[234]), (1,[248]), (1,[238]), (-1,[348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C31.terms (by simpa [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.1) (by decide +kernel),
    signed_clause hs C32.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 1) (by decide) hO
      change sarea (W 2) (W 3) (W 8) < 249/1000 at hcap
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C33.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C34.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 3 4 5 6 2 true (351/1000) (66/125) (38/125) (1399489/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (3,4,5) true (351/1000) (31/251) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,5,6) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,6,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,6,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [12, 55, 51], ⟨236, false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [59, 51, 57, 54, 12], ⟨13, true, (9167/62500)⟩⟩, ⟨.polynomial 2, [60, 51, 56, 55, 13], ⟨37, true, (8699/62500)⟩⟩, ⟨.polynomial 3, [60, 54, 58, 55, 15], ⟨56, true, (75469/500000)⟩⟩, ⟨.polynomial 4, [62, 46, 60, 50, 10], ⟨24, true, (153241/500000)⟩⟩, ⟨.polynomial 4, [63, 47, 61, 51, 16], ⟨123, true, (9161/31250)⟩⟩, ⟨.polynomial 5, [0, 47, 50, 48, 7], ⟨234, true, (109379/1000000)⟩⟩, ⟨.polynomial 6, [50, 39, 47, 45, 9], ⟨246, true, (120173/1000000)⟩⟩]
def state0 : List Endpoint := [⟨246, true, (120173/1000000)⟩, ⟨234, true, (109379/1000000)⟩, ⟨123, true, (9161/31250)⟩, ⟨24, true, (153241/500000)⟩, ⟨56, true, (75469/500000)⟩, ⟨37, true, (8699/62500)⟩, ⟨13, true, (9167/62500)⟩, ⟨236, false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [3, 26, 57, 50, 16], ⟨247, true, (123567/1000000)⟩⟩, ⟨.polynomial 8, [2, 28, 1, 39, 13], ⟨346, true, (93007/1000000)⟩⟩, ⟨.polynomial 9, [66, 27, 57, 52, 18], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 10, [51, 26, 0, 31, 13], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 11, [0, 70, 1, 65, 52, 10, 16], ⟨39, true, (87549/500000)⟩⟩, ⟨.polynomial 12, [52, 64, 48, 65, 51, 11, 25], ⟨156, true, (182411/1000000)⟩⟩, ⟨.polynomial 13, [52, 1, 46, 66, 50, 65, 26], ⟨569, true, (188511/1000000)⟩⟩, ⟨.polynomial 14, [50, 12, 48, 13, 49, 66, 27], ⟨167, true, (60603/500000)⟩⟩]
def state1 : List Endpoint := [⟨167, true, (60603/500000)⟩, ⟨569, true, (188511/1000000)⟩, ⟨156, true, (182411/1000000)⟩, ⟨39, true, (87549/500000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨346, true, (93007/1000000)⟩, ⟨247, true, (123567/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [49, 3, 47, 67, 48, 13, 28], ⟨679, true, (63653/500000)⟩⟩, ⟨.polynomial 16, [8, 64, 33, 73, 48, 67, 20], ⟨17, true, (27947/250000)⟩⟩, ⟨.polynomial 17, [11, 66, 48, 73, 60, 69, 24], ⟨46, true, (17301/100000)⟩⟩, ⟨.polynomial 18, [12, 1, 49, 73, 13, 68, 23], ⟨37, true, (180153/1000000)⟩⟩, ⟨.polynomial 19, [70, 57, 38, 77, 69, 59, 25], ⟨17, true, (112813/1000000)⟩⟩, ⟨.polynomial 20, [63, 72, 71, 66, 77, 11, 32], ⟨136, true, (143679/1000000)⟩⟩, ⟨.polynomial 21, [77, 3, 14], ⟨24, true, (386183/1000000)⟩⟩, ⟨.polynomial 22, [78, 19, 61], ⟨25, true, (168469/500000)⟩⟩]
def state2 : List Endpoint := [⟨25, true, (168469/500000)⟩, ⟨24, true, (386183/1000000)⟩, ⟨136, true, (143679/1000000)⟩, ⟨17, true, (112813/1000000)⟩, ⟨37, true, (180153/1000000)⟩, ⟨46, true, (17301/100000)⟩, ⟨17, true, (27947/250000)⟩, ⟨679, true, (63653/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [73, 3, 42], ⟨14, true, (298813/1000000)⟩⟩, ⟨.polynomial 24, [70, 60, 3], ⟨123, true, (329679/1000000)⟩⟩, ⟨.polynomial 25, [17, 63, 48], ⟨245, true, (309567/1000000)⟩⟩, ⟨.polynomial 26, [65, 62, 13], ⟨125, true, (368411/1000000)⟩⟩, ⟨.polynomial 27, [66, 60, 13], ⟨259, true, (374511/1000000)⟩⟩, ⟨.polynomial 28, [64, 62, 13], ⟨127, true, (153603/500000)⟩⟩, ⟨.polynomial 29, [63, 62, 13], ⟨279, true, (156653/500000)⟩⟩, ⟨.polynomial 30, [6, 40], ⟨15, true, (97267/1000000)⟩⟩]
def state3 : List Endpoint := [⟨15, true, (97267/1000000)⟩, ⟨279, true, (156653/500000)⟩, ⟨127, true, (153603/500000)⟩, ⟨259, true, (374511/1000000)⟩, ⟨125, true, (368411/1000000)⟩, ⟨245, true, (309567/1000000)⟩, ⟨123, true, (329679/1000000)⟩, ⟨14, true, (298813/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [90], ⟨234, true, (279/1000)⟩⟩, ⟨.polynomial 32, [], ⟨238, false, (249/1000)⟩⟩, ⟨.polynomial 33, [], ⟨459, false, (249/1000)⟩⟩, ⟨.polynomial 34, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [48, 81, 87, 91, 12, 88], ⟨56, true, (163371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [49, 82, 88, 92, 12, 79, 67], ⟨146, true, (102641/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [50, 83, 89, 93, 87, 29, 67], ⟨467, true, (99559/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [51, 84, 90, 94, 7, 11, 66], ⟨156, true, (14103/62500)⟩⟩]
def state4 : List Endpoint := [⟨156, true, (14103/62500)⟩, ⟨467, true, (99559/1000000)⟩, ⟨146, true, (102641/250000)⟩, ⟨56, true, (163371/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨156, true, (14103/62500)⟩, ⟨467, true, (99559/1000000)⟩, ⟨146, true, (102641/250000)⟩, ⟨56, true, (163371/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨279, true, (156653/500000)⟩, ⟨127, true, (153603/500000)⟩, ⟨259, true, (374511/1000000)⟩, ⟨245, true, (309567/1000000)⟩, ⟨123, true, (329679/1000000)⟩, ⟨14, true, (298813/1000000)⟩, ⟨24, true, (386183/1000000)⟩, ⟨17, true, (112813/1000000)⟩, ⟨37, true, (180153/1000000)⟩, ⟨46, true, (17301/100000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨246, true, (120173/1000000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨139, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 17, 19, 20, 21, 28, 29, 32, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 72, 73, 75, 77, 78, 80, 82, 84, 85, 87, 89, 91, 95, 96, 98] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [33, 57, 60, 61, 15, 9, 44], ⟨167, true, (28643/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [30, 39, 16, 60, 64, 8, 13], ⟨237, true, (285259/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [31, 40, 17, 61, 16, 57], ⟨247, true, (133411/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [29, 44, 55, 0, 22, 21, 39], ⟨179, true, (47101/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [29, 6, 55, 24, 58, 22], ⟨469, true, (169239/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [30, 7, 56, 25, 15, 44, 41], ⟨569, true, (7027/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [31, 44, 15, 3, 13, 54], ⟨347, true, (94203/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [31, 2, 56, 27, 69, 20, 65], ⟨16, true, (114837/1000000)⟩⟩]
def state5 : List Endpoint := [⟨16, true, (114837/1000000)⟩, ⟨347, true, (94203/1000000)⟩, ⟨569, true, (7027/31250)⟩, ⟨469, true, (169239/500000)⟩, ⟨179, true, (47101/500000)⟩, ⟨247, true, (133411/1000000)⟩, ⟨237, true, (285259/1000000)⟩, ⟨167, true, (28643/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [32, 45, 16, 5, 70, 21, 66], ⟨17, true, (20821/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [32, 3, 58, 62, 20, 63], ⟨246, true, (30987/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [33, 4, 59, 63, 35, 52, 28], ⟨146, false, (79083/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,6, false⟩, [33, 49, 55, 4, 71, 28, 3], ⟨67, true, (25959/250000)⟩⟩, ⟨.polynomial 35, [19, 33], ⟨346, true, (229677/1000000)⟩⟩, ⟨.polynomial 36, [74, 30, 3], ⟨24, true, (194979/500000)⟩⟩, ⟨.polynomial 37, [75, 17, 67], ⟨25, true, (349371/1000000)⟩⟩, ⟨.polynomial 38, [76, 3, 65], ⟨27, true, (72459/250000)⟩⟩]
def state6 : List Endpoint := [⟨27, true, (72459/250000)⟩, ⟨25, true, (349371/1000000)⟩, ⟨24, true, (194979/500000)⟩, ⟨346, true, (229677/1000000)⟩, ⟨67, true, (25959/250000)⟩, ⟨146, false, (79083/125000)⟩, ⟨246, true, (30987/250000)⟩, ⟨17, true, (20821/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 39, [75, 7, 54], ⟨14, true, (44071/125000)⟩⟩, ⟨.polynomial 40, [15, 69, 62], ⟨235, true, (471259/1000000)⟩⟩, ⟨.polynomial 41, [15, 70, 59], ⟨245, true, (319411/1000000)⟩⟩, ⟨.polynomial 42, [72, 70, 19], ⟨125, true, (6432/15625)⟩⟩, ⟨.polynomial 43, [73, 69, 14], ⟨259, true, (25679/62500)⟩⟩, ⟨.polynomial 44, [72, 71, 20], ⟨127, true, (65843/200000)⟩⟩, ⟨.polynomial 45, [63, 23, 57], ⟨456, true, (285559/1000000)⟩⟩, ⟨.polynomial 46, [86, 76, 84, 5, 54], ⟨236, true, (101121/1000000)⟩⟩]
def state7 : List Endpoint := [⟨236, true, (101121/1000000)⟩, ⟨456, true, (285559/1000000)⟩, ⟨127, true, (65843/200000)⟩, ⟨259, true, (25679/62500)⟩, ⟨125, true, (6432/15625)⟩, ⟨245, true, (319411/1000000)⟩, ⟨235, true, (471259/1000000)⟩, ⟨14, true, (44071/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 6, [5, 73, 78, 77, 47], ⟨246, true, (31291/250000)⟩⟩, ⟨.polynomial 47, [11, 73, 8, 32, 50], ⟨34, true, (301053/1000000)⟩⟩, ⟨.polynomial 7, [12, 64, 85, 81, 55], ⟨247, true, (133877/1000000)⟩⟩, ⟨.polynomial 48, [75, 28, 14, 65, 16], ⟨347, true, (2011/20000)⟩⟩, ⟨.polynomial 49, [90, 76, 11, 40, 53], ⟨13, true, (35529/200000)⟩⟩, ⟨.polynomial 9, [91, 47, 87, 84, 58], ⟨129, true, (97783/1000000)⟩⟩, ⟨.polynomial 10, [84, 66, 0, 69, 53], ⟨149, true, (97791/1000000)⟩⟩, ⟨.polynomial 11, [0, 94, 1, 5, 85, 2, 56], ⟨39, true, (205371/1000000)⟩⟩]
def state8 : List Endpoint := [⟨39, true, (205371/1000000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨129, true, (97783/1000000)⟩, ⟨13, true, (35529/200000)⟩, ⟨347, true, (2011/20000)⟩, ⟨247, true, (133877/1000000)⟩, ⟨34, true, (301053/1000000)⟩, ⟨246, true, (31291/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 14, [83, 48, 82, 3, 10, 92, 65], ⟨167, true, (73709/500000)⟩⟩, ⟨.polynomial 15, [83, 1, 41, 93, 82, 49, 66], ⟨679, true, (74977/500000)⟩⟩, ⟨.polynomial 50, [15, 92, 13, 17, 39, 38, 58], ⟨15, true, (64211/500000)⟩⟩, ⟨.polynomial 17, [42, 27, 83, 96, 90, 95, 62], ⟨46, true, (206143/1000000)⟩⟩, ⟨.polynomial 51, [18, 28, 82, 97, 16, 96, 63], ⟨56, true, (199809/1000000)⟩⟩, ⟨.polynomial 52, [81, 98, 15, 97, 35, 29, 64], ⟨67, true, (109129/1000000)⟩⟩, ⟨.polynomial 53, [7, 99, 8, 2, 92, 30, 63], ⟨69, true, (1243/10000)⟩⟩, ⟨.polynomial 18, [46, 30, 87, 23, 51, 98, 64], ⟨37, true, (114173/500000)⟩⟩]
def state9 : List Endpoint := [⟨37, true, (114173/500000)⟩, ⟨69, true, (1243/10000)⟩, ⟨67, true, (109129/1000000)⟩, ⟨56, true, (199809/1000000)⟩, ⟨46, true, (206143/1000000)⟩, ⟨15, true, (64211/500000)⟩, ⟨679, true, (74977/500000)⟩, ⟨167, true, (73709/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨37, true, (114173/500000)⟩, ⟨69, true, (1243/10000)⟩, ⟨67, true, (109129/1000000)⟩, ⟨56, true, (199809/1000000)⟩, ⟨46, true, (206143/1000000)⟩, ⟨15, true, (64211/500000)⟩, ⟨679, true, (74977/500000)⟩, ⟨167, true, (73709/500000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨129, true, (97783/1000000)⟩, ⟨13, true, (35529/200000)⟩, ⟨347, true, (2011/20000)⟩, ⟨247, true, (133877/1000000)⟩, ⟨246, true, (31291/250000)⟩, ⟨236, true, (101121/1000000)⟩, ⟨456, true, (285559/1000000)⟩, ⟨259, true, (25679/62500)⟩, ⟨235, true, (471259/1000000)⟩, ⟨14, true, (44071/125000)⟩, ⟨27, true, (72459/250000)⟩, ⟨25, true, (349371/1000000)⟩, ⟨24, true, (194979/500000)⟩, ⟨346, true, (229677/1000000)⟩, ⟨17, true, (20821/125000)⟩, ⟨179, true, (47101/500000)⟩, ⟨146, true, (102641/250000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨279, true, (156653/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨139, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 19, 22, 23, 24, 25, 26, 27, 31, 36, 42, 44, 45, 46, 47, 48, 61, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [10, 62, 51, 21, 65, 29, 34], ⟨39, true, (211637/1000000)⟩⟩, ⟨.polynomial 55, [68, 63, 2, 30, 0, 14, 41], ⟨369, true, (182189/1000000)⟩⟩, ⟨.polynomial 56, [52, 59, 27, 18, 17, 11, 35], ⟨156, true, (237417/1000000)⟩⟩, ⟨.polynomial 20, [66, 70, 21, 17, 72, 25, 43], ⟨136, true, (35233/200000)⟩⟩, ⟨.polynomial 57, [24, 50, 64, 22, 23, 54, 38], ⟨57, true, (115319/1000000)⟩⟩, ⟨.polynomial 58, [26, 29, 23, 35, 74, 50, 39], ⟨79, true, (35561/200000)⟩⟩, ⟨.polynomial 59, [74, 73, 20], ⟨23, true, (287121/1000000)⟩⟩, ⟨.polynomial 60, [28, 33, 41], ⟨14, false, (735537/1000000)⟩⟩]
def state10 : List Endpoint := [⟨14, false, (735537/1000000)⟩, ⟨23, true, (287121/1000000)⟩, ⟨79, true, (35561/200000)⟩, ⟨57, true, (115319/1000000)⟩, ⟨136, true, (35233/200000)⟩, ⟨156, true, (237417/1000000)⟩, ⟨369, true, (182189/1000000)⟩, ⟨39, true, (211637/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 21, [76, 12, 21], ⟨24, true, (424307/1000000)⟩⟩, ⟨.polynomial 22, [77, 12, 70], ⟨25, true, (385809/1000000)⟩⟩, ⟨.polynomial 61, [78, 12, 68], ⟨27, true, (295129/1000000)⟩⟩, ⟨.polynomial 62, [77, 5, 56], ⟨49, true, (72761/200000)⟩⟩, ⟨.polynomial 63, [26, 69, 10], ⟨239, true, (37631/100000)⟩⟩, ⟨.polynomial 25, [25, 73, 62], ⟨245, true, (319877/1000000)⟩⟩, ⟨.polynomial 26, [75, 73, 11], ⟨125, true, (423417/1000000)⟩⟩, ⟨.polynomial 28, [74, 73, 22], ⟨127, true, (166709/500000)⟩⟩]
def state11 : List Endpoint := [⟨127, true, (166709/500000)⟩, ⟨125, true, (423417/1000000)⟩, ⟨245, true, (319877/1000000)⟩, ⟨239, true, (37631/100000)⟩, ⟨49, true, (72761/200000)⟩, ⟨27, true, (295129/1000000)⟩, ⟨25, true, (385809/1000000)⟩, ⟨24, true, (424307/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 29, [74, 73, 22], ⟨279, true, (167977/500000)⟩⟩, ⟨.polynomial 31, [10], ⟨234, true, (287121/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [59, 32, 85, 86, 7, 18], ⟨67, true, (56163/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [60, 33, 86, 87, 37, 82, 75], ⟨146, true, (441249/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [61, 34, 87, 88, 86, 32, 31], ⟨467, true, (103391/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [62, 35, 88, 89, 26, 6, 75], ⟨156, true, (63809/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [63, 36, 89, 90, 45, 6, 74], ⟨167, true, (161753/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [61, 72, 18, 89, 16, 5, 40], ⟨237, true, (311939/1000000)⟩⟩]
def state12 : List Endpoint := [⟨237, true, (311939/1000000)⟩, ⟨167, true, (161753/1000000)⟩, ⟨156, true, (63809/250000)⟩, ⟨467, true, (103391/1000000)⟩, ⟨146, true, (441249/1000000)⟩, ⟨67, true, (56163/500000)⟩, ⟨234, true, (287121/1000000)⟩, ⟨279, true, (167977/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [16, 70, 47, 90, 15, 87], ⟨247, true, (35349/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [60, 74, 85, 0, 34, 33, 69], ⟨179, true, (9429/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [60, 6, 85, 39, 88, 34], ⟨469, true, (363341/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [61, 7, 86, 40, 43, 74, 71], ⟨569, true, (12651/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [61, 1, 85, 41, 97, 46, 93], ⟨16, true, (120541/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [62, 74, 12, 4, 98, 47, 94], ⟨17, true, (19249/100000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [62, 2, 87, 91, 47, 17], ⟨236, true, (104681/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [63, 3, 88, 92, 17, 93], ⟨246, true, (125221/1000000)⟩⟩]
def state13 : List Endpoint := [⟨246, true, (125221/1000000)⟩, ⟨236, true, (104681/1000000)⟩, ⟨17, true, (19249/100000)⟩, ⟨16, true, (120541/1000000)⟩, ⟨569, true, (12651/50000)⟩, ⟨469, true, (363341/1000000)⟩, ⟨179, true, (9429/100000)⟩, ⟨247, true, (35349/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨246, true, (125221/1000000)⟩, ⟨236, true, (104681/1000000)⟩, ⟨17, true, (19249/100000)⟩, ⟨16, true, (120541/1000000)⟩, ⟨569, true, (12651/50000)⟩, ⟨179, true, (9429/100000)⟩, ⟨247, true, (35349/250000)⟩, ⟨237, true, (311939/1000000)⟩, ⟨167, true, (161753/1000000)⟩, ⟨156, true, (63809/250000)⟩, ⟨467, true, (103391/1000000)⟩, ⟨146, true, (441249/1000000)⟩, ⟨67, true, (56163/500000)⟩, ⟨234, true, (287121/1000000)⟩, ⟨279, true, (167977/500000)⟩, ⟨49, true, (72761/200000)⟩, ⟨25, true, (385809/1000000)⟩, ⟨14, false, (735537/1000000)⟩, ⟨136, true, (35233/200000)⟩, ⟨369, true, (182189/1000000)⟩, ⟨37, true, (114173/500000)⟩, ⟨46, true, (206143/1000000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨129, true, (97783/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 22, 24, 28, 30, 32, 36, 40, 41, 58, 59, 60, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [28, 4, 51, 55, 30, 45, 22], ⟨146, false, (126531/200000)⟩⟩, ⟨.polynomial 35, [14, 28], ⟨346, true, (118181/500000)⟩⟩, ⟨.polynomial 0, [64, 63, 3], ⟨23, true, (290681/1000000)⟩⟩, ⟨.polynomial 36, [65, 24, 3], ⟨24, true, (106091/250000)⟩⟩, ⟨.polynomial 38, [66, 16, 56], ⟨27, true, (149163/500000)⟩⟩, ⟨.polynomial 39, [65, 7, 46], ⟨14, true, (37849/100000)⟩⟩, ⟨.polynomial 40, [13, 60, 53], ⟨235, true, (497939/1000000)⟩⟩, ⟨.polynomial 64, [8, 60, 25], ⟨123, true, (186923/500000)⟩⟩]
def state14 : List Endpoint := [⟨123, true, (186923/500000)⟩, ⟨235, true, (497939/1000000)⟩, ⟨14, true, (37849/100000)⟩, ⟨27, true, (149163/500000)⟩, ⟨24, true, (106091/250000)⟩, ⟨23, true, (290681/1000000)⟩, ⟨346, true, (118181/500000)⟩, ⟨146, false, (126531/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 65, [9, 59, 27], ⟨239, true, (37987/100000)⟩⟩, ⟨.polynomial 41, [15, 63, 53], ⟨245, true, (81849/250000)⟩⟩, ⟨.polynomial 42, [65, 63, 19], ⟨125, true, (110309/250000)⟩⟩, ⟨.polynomial 43, [66, 62, 15], ⟨259, true, (21951/50000)⟩⟩, ⟨.polynomial 44, [65, 64, 20], ⟨127, true, (347753/1000000)⟩⟩, ⟨.polynomial 45, [57, 23, 51], ⟨456, true, (289391/1000000)⟩⟩, ⟨.polynomial 66, [10, 37, 77, 70, 44], ⟨29, true, (120979/1000000)⟩⟩, ⟨.polynomial 67, [8, 66, 6, 70, 43], ⟨236, true, (1694/15625)⟩⟩]
def state15 : List Endpoint := [⟨236, true, (1694/15625)⟩, ⟨29, true, (120979/1000000)⟩, ⟨456, true, (289391/1000000)⟩, ⟨127, true, (347753/1000000)⟩, ⟨259, true, (21951/50000)⟩, ⟨125, true, (110309/250000)⟩, ⟨245, true, (81849/250000)⟩, ⟨239, true, (37987/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 6, [6, 67, 72, 71, 44], ⟨246, true, (2523/20000)⟩⟩, ⟨.polynomial 47, [13, 67, 11, 30, 47], ⟨34, true, (329471/1000000)⟩⟩, ⟨.polynomial 7, [14, 59, 78, 75, 35], ⟨247, true, (141403/1000000)⟩⟩, ⟨.polynomial 48, [69, 29, 17, 60, 18], ⟨347, true, (20821/200000)⟩⟩, ⟨.polynomial 49, [83, 70, 14, 12, 50], ⟨13, true, (206467/1000000)⟩⟩, ⟨.polynomial 9, [84, 43, 80, 78, 38], ⟨129, true, (6257/62500)⟩⟩, ⟨.polynomial 10, [78, 61, 0, 64, 50], ⟨149, true, (98079/1000000)⟩⟩, ⟨.polynomial 11, [0, 20, 1, 5, 79, 2, 53], ⟨39, true, (233637/1000000)⟩⟩]
def state16 : List Endpoint := [⟨39, true, (233637/1000000)⟩, ⟨149, true, (98079/1000000)⟩, ⟨129, true, (6257/62500)⟩, ⟨13, true, (206467/1000000)⟩, ⟨347, true, (20821/200000)⟩, ⟨247, true, (141403/1000000)⟩, ⟨34, true, (329471/1000000)⟩, ⟨246, true, (2523/20000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 14, [77, 44, 76, 3, 11, 85, 60], ⟨167, true, (83961/500000)⟩⟩, ⟨.polynomial 15, [77, 1, 39, 86, 76, 45, 61], ⟨679, true, (8561/50000)⟩⟩, ⟨.polynomial 50, [16, 85, 14, 20, 51, 50, 55], ⟨15, true, (153579/1000000)⟩⟩, ⟨.polynomial 17, [40, 30, 77, 89, 84, 88, 58], ⟨46, true, (210037/1000000)⟩⟩, ⟨.polynomial 51, [21, 31, 76, 90, 17, 89, 59], ⟨56, true, (53231/250000)⟩⟩, ⟨.polynomial 52, [75, 91, 16, 90, 36, 32, 60], ⟨67, true, (119079/1000000)⟩⟩, ⟨.polynomial 53, [7, 92, 8, 2, 86, 33, 60], ⟨69, true, (1623/12500)⟩⟩, ⟨.polynomial 18, [44, 33, 81, 26, 23, 91, 61], ⟨37, true, (123589/500000)⟩⟩]
def state17 : List Endpoint := [⟨37, true, (123589/500000)⟩, ⟨69, true, (1623/12500)⟩, ⟨67, true, (119079/1000000)⟩, ⟨56, true, (53231/250000)⟩, ⟨46, true, (210037/1000000)⟩, ⟨15, true, (153579/1000000)⟩, ⟨679, true, (8561/50000)⟩, ⟨167, true, (83961/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 68, [45, 91, 82, 17, 24, 47, 62], ⟨39, true, (244217/1000000)⟩⟩, ⟨.polynomial 55, [94, 89, 2, 46, 0, 16, 68], ⟨369, true, (192217/1000000)⟩⟩, ⟨.polynomial 56, [79, 85, 45, 22, 20, 12, 63], ⟨156, true, (66793/250000)⟩⟩, ⟨.polynomial 20, [92, 96, 29, 19, 98, 33, 70], ⟨136, true, (92433/500000)⟩⟩, ⟨.polynomial 69, [33, 13, 27, 30, 21, 86, 66], ⟨39, true, (31893/125000)⟩⟩, ⟨.polynomial 57, [53, 78, 91, 31, 32, 82, 67], ⟨57, true, (30783/250000)⟩⟩, ⟨.polynomial 58, [34, 43, 32, 52, 101, 78, 68], ⟨79, true, (200591/1000000)⟩⟩, ⟨.polynomial 59, [101, 100, 23], ⟨23, true, (18401/62500)⟩⟩]
def state18 : List Endpoint := [⟨23, true, (18401/62500)⟩, ⟨79, true, (200591/1000000)⟩, ⟨57, true, (30783/250000)⟩, ⟨39, true, (31893/125000)⟩, ⟨136, true, (92433/500000)⟩, ⟨156, true, (66793/250000)⟩, ⟨369, true, (192217/1000000)⟩, ⟨39, true, (244217/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨23, true, (18401/62500)⟩, ⟨79, true, (200591/1000000)⟩, ⟨57, true, (30783/250000)⟩, ⟨39, true, (31893/125000)⟩, ⟨136, true, (92433/500000)⟩, ⟨156, true, (66793/250000)⟩, ⟨369, true, (192217/1000000)⟩, ⟨37, true, (123589/500000)⟩, ⟨67, true, (119079/1000000)⟩, ⟨56, true, (53231/250000)⟩, ⟨46, true, (210037/1000000)⟩, ⟨15, true, (153579/1000000)⟩, ⟨679, true, (8561/50000)⟩, ⟨167, true, (83961/500000)⟩, ⟨149, true, (98079/1000000)⟩, ⟨129, true, (6257/62500)⟩, ⟨347, true, (20821/200000)⟩, ⟨247, true, (141403/1000000)⟩, ⟨246, true, (2523/20000)⟩, ⟨236, true, (1694/15625)⟩, ⟨29, true, (120979/1000000)⟩, ⟨259, true, (21951/50000)⟩, ⟨235, true, (497939/1000000)⟩, ⟨14, true, (37849/100000)⟩, ⟨24, true, (106091/250000)⟩, ⟨17, true, (19249/100000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 23, 24, 25, 28, 33, 34, 36, 42, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 60, [24, 26, 32], ⟨14, false, (701131/1000000)⟩⟩, ⟨.polynomial 21, [65, 11, 19], ⟨24, true, (429187/1000000)⟩⟩, ⟨.polynomial 22, [66, 11, 59], ⟨25, true, (99731/250000)⟩⟩, ⟨.polynomial 61, [67, 11, 57], ⟨27, true, (305079/1000000)⟩⟩, ⟨.polynomial 62, [66, 5, 46], ⟨49, true, (386591/1000000)⟩⟩, ⟨.polynomial 63, [24, 58, 11], ⟨239, true, (393633/1000000)⟩⟩, ⟨.polynomial 70, [37, 27, 33], ⟨245, false, (27459/40000)⟩⟩, ⟨.polynomial 26, [64, 62, 12], ⟨125, true, (113293/250000)⟩⟩]
def state19 : List Endpoint := [⟨125, true, (113293/250000)⟩, ⟨245, false, (27459/40000)⟩, ⟨239, true, (393633/1000000)⟩, ⟨49, true, (386591/1000000)⟩, ⟨27, true, (305079/1000000)⟩, ⟨25, true, (99731/250000)⟩, ⟨24, true, (429187/1000000)⟩, ⟨14, false, (701131/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 28, [63, 62, 21], ⟨127, true, (176961/500000)⟩⟩, ⟨.polynomial 29, [63, 62, 21], ⟨279, true, (17861/50000)⟩⟩, ⟨.polynomial 31, [10], ⟨234, true, (18401/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [49, 30, 74, 75, 34, 70, 63], ⟨146, true, (456047/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [50, 31, 75, 76, 74, 29, 28], ⟨467, true, (105769/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [51, 32, 76, 77, 24, 5, 63], ⟨156, true, (275981/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [52, 33, 77, 78, 39, 5, 62], ⟨167, true, (1391/8000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [50, 61, 17, 77, 15, 4, 37], ⟨237, true, (321847/1000000)⟩⟩]
def state20 : List Endpoint := [⟨237, true, (321847/1000000)⟩, ⟨167, true, (1391/8000)⟩, ⟨156, true, (275981/1000000)⟩, ⟨467, true, (105769/1000000)⟩, ⟨146, true, (456047/1000000)⟩, ⟨234, true, (18401/62500)⟩, ⟨279, true, (17861/50000)⟩, ⟨127, true, (176961/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [15, 59, 41, 78, 14, 75], ⟨247, true, (74491/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [16, 60, 42, 79, 37, 48, 32], ⟨279, false, (614647/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [11, 64, 74, 1, 33, 32, 59], ⟨179, true, (94651/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [51, 7, 74, 37, 77, 33], ⟨469, true, (375209/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [52, 8, 75, 38, 41, 64, 61], ⟨569, true, (273037/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [52, 1, 74, 39, 86, 44, 82], ⟨16, true, (123291/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [53, 64, 12, 5, 87, 45, 83], ⟨17, true, (209353/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [53, 2, 76, 80, 45, 17], ⟨236, true, (27529/250000)⟩⟩]
def state21 : List Endpoint := [⟨236, true, (27529/250000)⟩, ⟨17, true, (209353/1000000)⟩, ⟨16, true, (123291/1000000)⟩, ⟨569, true, (273037/1000000)⟩, ⟨469, true, (375209/1000000)⟩, ⟨179, true, (94651/1000000)⟩, ⟨279, false, (614647/1000000)⟩, ⟨247, true, (74491/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [54, 3, 77, 81, 56, 71, 38], ⟨146, false, (632619/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [7, 37, 78, 79, 8, 83], ⟨246, true, (31887/250000)⟩⟩, ⟨.polynomial 35, [15, 55], ⟨346, true, (3787/15625)⟩⟩, ⟨.polynomial 0, [91, 90, 3], ⟨23, true, (74029/250000)⟩⟩, ⟨.polynomial 36, [92, 38, 2], ⟨24, true, (86117/200000)⟩⟩, ⟨.polynomial 39, [91, 6, 72], ⟨14, true, (395353/1000000)⟩⟩, ⟨.polynomial 40, [14, 86, 79], ⟨235, true, (507847/1000000)⟩⟩, ⟨.polynomial 64, [7, 86, 35], ⟨123, true, (193991/500000)⟩⟩]
def state22 : List Endpoint := [⟨123, true, (193991/500000)⟩, ⟨235, true, (507847/1000000)⟩, ⟨14, true, (395353/1000000)⟩, ⟨24, true, (86117/200000)⟩, ⟨23, true, (74029/250000)⟩, ⟨346, true, (3787/15625)⟩, ⟨246, true, (31887/250000)⟩, ⟨146, false, (632619/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 65, [8, 85, 38], ⟨239, true, (395333/1000000)⟩⟩, ⟨.polynomial 41, [16, 89, 79], ⟨245, true, (167491/500000)⟩⟩, ⟨.polynomial 42, [91, 89, 20], ⟨125, true, (461981/1000000)⟩⟩, ⟨.polynomial 43, [92, 88, 14], ⟨259, true, (459037/1000000)⟩⟩, ⟨.polynomial 44, [91, 90, 21], ⟨127, true, (2879/8000)⟩⟩, ⟨.polynomial 45, [83, 24, 77], ⟨456, true, (291769/1000000)⟩⟩, ⟨.polynomial 66, [9, 53, 103, 96, 70], ⟨29, true, (122817/1000000)⟩⟩, ⟨.polynomial 67, [8, 92, 6, 96, 69], ⟨236, true, (111549/1000000)⟩⟩]
def state23 : List Endpoint := [⟨236, true, (111549/1000000)⟩, ⟨29, true, (122817/1000000)⟩, ⟨456, true, (291769/1000000)⟩, ⟨127, true, (2879/8000)⟩, ⟨259, true, (459037/1000000)⟩, ⟨125, true, (461981/1000000)⟩, ⟨245, true, (167491/500000)⟩, ⟨239, true, (395333/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨236, true, (111549/1000000)⟩, ⟨29, true, (122817/1000000)⟩, ⟨456, true, (291769/1000000)⟩, ⟨127, true, (2879/8000)⟩, ⟨259, true, (459037/1000000)⟩, ⟨125, true, (461981/1000000)⟩, ⟨245, true, (167491/500000)⟩, ⟨239, true, (395333/1000000)⟩, ⟨123, true, (193991/500000)⟩, ⟨235, true, (507847/1000000)⟩, ⟨14, true, (395353/1000000)⟩, ⟨24, true, (86117/200000)⟩, ⟨23, true, (74029/250000)⟩, ⟨346, true, (3787/15625)⟩, ⟨246, true, (31887/250000)⟩, ⟨146, false, (632619/1000000)⟩, ⟨17, true, (209353/1000000)⟩, ⟨16, true, (123291/1000000)⟩, ⟨179, true, (94651/1000000)⟩, ⟨279, false, (614647/1000000)⟩, ⟨237, true, (321847/1000000)⟩, ⟨467, true, (105769/1000000)⟩, ⟨146, true, (456047/1000000)⟩, ⟨234, true, (18401/62500)⟩, ⟨279, true, (17861/50000)⟩, ⟨49, true, (386591/1000000)⟩, ⟨27, true, (305079/1000000)⟩, ⟨25, true, (99731/250000)⟩, ⟨14, false, (701131/1000000)⟩, ⟨39, true, (31893/125000)⟩, ⟨37, true, (123589/500000)⟩, ⟨149, true, (98079/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 21, 22, 24, 27, 28, 29, 30, 35, 36, 37, 39, 43, 47, 54, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 7, [11, 49, 68, 65, 28], ⟨247, true, (9323/62500)⟩⟩, ⟨.polynomial 48, [59, 22, 14, 50, 16], ⟨347, true, (106589/1000000)⟩⟩, ⟨.polynomial 49, [73, 60, 12, 10, 40], ⟨13, true, (55009/250000)⟩⟩, ⟨.polynomial 9, [74, 34, 70, 68, 31], ⟨129, true, (105063/1000000)⟩⟩, ⟨.polynomial 10, [68, 51, 0, 54, 40], ⟨149, true, (9869/100000)⟩⟩, ⟨.polynomial 14, [66, 35, 65, 2, 8, 74, 49], ⟨167, true, (44369/250000)⟩⟩, ⟨.polynomial 15, [66, 35, 30, 75, 65, 36, 50], ⟨679, true, (184439/1000000)⟩⟩, ⟨.polynomial 50, [13, 74, 11, 17, 40, 39, 44], ⟨15, true, (171859/1000000)⟩⟩]
def state24 : List Endpoint := [⟨15, true, (171859/1000000)⟩, ⟨679, true, (184439/1000000)⟩, ⟨167, true, (44369/250000)⟩, ⟨149, true, (9869/100000)⟩, ⟨129, true, (105063/1000000)⟩, ⟨13, true, (55009/250000)⟩, ⟨347, true, (106589/1000000)⟩, ⟨247, true, (9323/62500)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 17, [31, 25, 66, 78, 73, 77, 47], ⟨46, true, (53149/250000)⟩⟩, ⟨.polynomial 51, [18, 26, 65, 79, 14, 78, 48], ⟨56, true, (219773/1000000)⟩⟩, ⟨.polynomial 52, [64, 80, 13, 79, 30, 27, 49], ⟨67, true, (61969/500000)⟩⟩, ⟨.polynomial 18, [34, 27, 69, 37, 19, 79, 49], ⟨37, true, (129607/500000)⟩⟩, ⟨.polynomial 56, [65, 71, 34, 16, 14, 8, 49], ⟨156, true, (143459/500000)⟩⟩, ⟨.polynomial 20, [78, 82, 23, 13, 84, 26, 56], ⟨136, true, (4753/25000)⟩⟩, ⟨.polynomial 71, [78, 83, 39, 14, 15, 27, 57], ⟨369, true, (199177/1000000)⟩⟩, ⟨.polynomial 69, [27, 10, 22, 25, 16, 73, 53], ⟨39, true, (271131/1000000)⟩⟩]
def state25 : List Endpoint := [⟨39, true, (271131/1000000)⟩, ⟨369, true, (199177/1000000)⟩, ⟨136, true, (4753/25000)⟩, ⟨156, true, (143459/500000)⟩, ⟨37, true, (129607/500000)⟩, ⟨67, true, (61969/500000)⟩, ⟨56, true, (219773/1000000)⟩, ⟨46, true, (53149/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 57, [43, 65, 78, 26, 42, 69, 54], ⟨57, true, (3977/31250)⟩⟩, ⟨.polynomial 58, [28, 35, 27, 41, 88, 65, 55], ⟨79, true, (108747/500000)⟩⟩, ⟨.polynomial 59, [88, 87, 18], ⟨23, true, (297549/1000000)⟩⟩, ⟨.polynomial 60, [30, 51, 57], ⟨14, false, (69491/100000)⟩⟩, ⟨.polynomial 21, [90, 11, 34], ⟨24, true, (54143/125000)⟩⟩, ⟨.polynomial 22, [91, 11, 84], ⟨25, true, (405773/1000000)⟩⟩, ⟨.polynomial 61, [92, 11, 82], ⟨27, true, (154969/500000)⟩⟩, ⟨.polynomial 62, [91, 5, 71], ⟨49, true, (201747/500000)⟩⟩]
def state26 : List Endpoint := [⟨49, true, (201747/500000)⟩, ⟨27, true, (154969/500000)⟩, ⟨25, true, (405773/1000000)⟩, ⟨24, true, (54143/125000)⟩, ⟨14, false, (69491/100000)⟩, ⟨23, true, (297549/1000000)⟩, ⟨79, true, (108747/500000)⟩, ⟨57, true, (3977/31250)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 63, [24, 83, 9], ⟨239, true, (201863/500000)⟩⟩, ⟨.polynomial 70, [62, 29, 58], ⟨245, false, (333229/500000)⟩⟩, ⟨.polynomial 26, [89, 87, 13], ⟨125, true, (236459/500000)⟩⟩, ⟨.polynomial 28, [88, 87, 21], ⟨127, true, (90869/250000)⟩⟩, ⟨.polynomial 29, [88, 87, 21], ⟨279, true, (370439/1000000)⟩⟩, ⟨.polynomial 72, [50, 77, 22], ⟨469, true, (47901/125000)⟩⟩, ⟨.polynomial 73, [7, 49], ⟨29, true, (61859/500000)⟩⟩, ⟨.polynomial 31, [12], ⟨234, true, (297549/1000000)⟩⟩]
def state27 : List Endpoint := [⟨234, true, (297549/1000000)⟩, ⟨29, true, (61859/500000)⟩, ⟨469, true, (47901/125000)⟩, ⟨279, true, (370439/1000000)⟩, ⟨127, true, (90869/250000)⟩, ⟨125, true, (236459/500000)⟩, ⟨245, false, (333229/500000)⟩, ⟨239, true, (201863/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨234, true, (297549/1000000)⟩, ⟨29, true, (61859/500000)⟩, ⟨469, true, (47901/125000)⟩, ⟨279, true, (370439/1000000)⟩, ⟨127, true, (90869/250000)⟩, ⟨125, true, (236459/500000)⟩, ⟨245, false, (333229/500000)⟩, ⟨239, true, (201863/500000)⟩, ⟨49, true, (201747/500000)⟩, ⟨27, true, (154969/500000)⟩, ⟨25, true, (405773/1000000)⟩, ⟨24, true, (54143/125000)⟩, ⟨14, false, (69491/100000)⟩, ⟨23, true, (297549/1000000)⟩, ⟨57, true, (3977/31250)⟩, ⟨39, true, (271131/1000000)⟩, ⟨369, true, (199177/1000000)⟩, ⟨136, true, (4753/25000)⟩, ⟨37, true, (129607/500000)⟩, ⟨46, true, (53149/250000)⟩, ⟨15, true, (171859/1000000)⟩, ⟨679, true, (184439/1000000)⟩, ⟨149, true, (9869/100000)⟩, ⟨129, true, (105063/1000000)⟩, ⟨347, true, (106589/1000000)⟩, ⟨247, true, (9323/62500)⟩, ⟨236, true, (111549/1000000)⟩, ⟨259, true, (459037/1000000)⟩, ⟨235, true, (507847/1000000)⟩, ⟨14, true, (395353/1000000)⟩, ⟨246, true, (31887/250000)⟩, ⟨17, true, (209353/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 23, 24, 25, 27, 28, 30, 31, 32, 36, 41, 42, 46, 48, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [44, 26, 69, 70, 29, 65, 58], ⟨146, true, (465673/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [45, 27, 70, 71, 69, 26, 25], ⟨467, true, (1687/15625)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [46, 28, 71, 72, 22, 7, 58], ⟨156, true, (290653/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [47, 29, 72, 73, 34, 7, 57], ⟨167, true, (36197/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [45, 56, 18, 72, 17, 4, 32], ⟨237, true, (325893/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [17, 54, 36, 73, 16, 70], ⟨247, true, (30169/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [18, 55, 37, 74, 7, 43, 29], ⟨279, false, (305637/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [13, 59, 69, 1, 30, 29, 54], ⟨179, true, (95477/1000000)⟩⟩]
def state28 : List Endpoint := [⟨179, true, (95477/1000000)⟩, ⟨279, false, (305637/500000)⟩, ⟨247, true, (30169/200000)⟩, ⟨237, true, (325893/1000000)⟩, ⟨167, true, (36197/200000)⟩, ⟨156, true, (290653/1000000)⟩, ⟨467, true, (1687/15625)⟩, ⟨146, true, (465673/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [46, 7, 69, 38, 35, 58, 55], ⟨569, true, (17967/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [46, 11, 68, 39, 80, 38, 76], ⟨16, true, (125081/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [47, 58, 13, 4, 81, 39, 77], ⟨17, true, (44157/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [47, 2, 70, 74, 39, 18], ⟨236, true, (56293/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [48, 3, 71, 75, 50, 65, 34], ⟨146, false, (19767/31250)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [6, 34, 72, 73, 7, 77], ⟨246, true, (25707/200000)⟩⟩, ⟨.polynomial 35, [14, 49], ⟨346, true, (244947/1000000)⟩⟩, ⟨.polynomial 0, [85, 84, 3], ⟨23, true, (149293/500000)⟩⟩]
def state29 : List Endpoint := [⟨23, true, (149293/500000)⟩, ⟨346, true, (244947/1000000)⟩, ⟨246, true, (25707/200000)⟩, ⟨146, false, (19767/31250)⟩, ⟨236, true, (56293/500000)⟩, ⟨17, true, (44157/200000)⟩, ⟨16, true, (125081/1000000)⟩, ⟨569, true, (17967/62500)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 36, [86, 35, 2], ⟨24, true, (434131/1000000)⟩⟩, ⟨.polynomial 39, [85, 6, 66], ⟨14, true, (81357/200000)⟩⟩, ⟨.polynomial 40, [13, 80, 73], ⟨235, true, (511893/1000000)⟩⟩, ⟨.polynomial 64, [7, 80, 36], ⟨123, true, (197853/500000)⟩⟩, ⟨.polynomial 65, [8, 79, 36], ⟨239, true, (404763/1000000)⟩⟩, ⟨.polynomial 41, [15, 83, 73], ⟨245, true, (67369/200000)⟩⟩, ⟨.polynomial 42, [85, 83, 19], ⟨125, true, (476653/1000000)⟩⟩, ⟨.polynomial 43, [86, 82, 14], ⟨259, true, (7398/15625)⟩⟩]
def state30 : List Endpoint := [⟨259, true, (7398/15625)⟩, ⟨125, true, (476653/1000000)⟩, ⟨245, true, (67369/200000)⟩, ⟨239, true, (404763/1000000)⟩, ⟨123, true, (197853/500000)⟩, ⟨235, true, (511893/1000000)⟩, ⟨14, true, (81357/200000)⟩, ⟨24, true, (434131/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 44, [85, 84, 20], ⟨127, true, (73397/200000)⟩⟩, ⟨.polynomial 45, [77, 23, 71], ⟨456, true, (18373/62500)⟩⟩, ⟨.polynomial 66, [9, 49, 97, 90, 64], ⟨29, true, (62837/500000)⟩⟩, ⟨.polynomial 67, [8, 86, 6, 90, 63], ⟨236, true, (56607/500000)⟩⟩, ⟨.polynomial 7, [11, 77, 96, 93, 40], ⟨247, true, (75489/500000)⟩⟩, ⟨.polynomial 48, [87, 27, 14, 78, 16], ⟨347, true, (13557/125000)⟩⟩, ⟨.polynomial 49, [101, 88, 12, 10, 68], ⟨13, true, (228681/1000000)⟩⟩, ⟨.polynomial 9, [102, 53, 98, 96, 43], ⟨129, true, (21217/200000)⟩⟩]
def state31 : List Endpoint := [⟨129, true, (21217/200000)⟩, ⟨13, true, (228681/1000000)⟩, ⟨347, true, (13557/125000)⟩, ⟨247, true, (75489/500000)⟩, ⟨236, true, (56607/500000)⟩, ⟨29, true, (62837/500000)⟩, ⟨456, true, (18373/62500)⟩, ⟨127, true, (73397/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 10, [96, 79, 0, 82, 68], ⟨149, true, (1544/15625)⟩⟩, ⟨.polynomial 14, [94, 51, 93, 2, 8, 102, 77], ⟨167, true, (183439/1000000)⟩⟩, ⟨.polynomial 15, [94, 49, 37, 103, 93, 52, 78], ⟨679, true, (193289/1000000)⟩⟩, ⟨.polynomial 50, [13, 102, 11, 17, 68, 67, 72], ⟨15, true, (184743/1000000)⟩⟩, ⟨.polynomial 17, [36, 26, 94, 106, 101, 105, 75], ⟨46, true, (213989/1000000)⟩⟩, ⟨.polynomial 51, [18, 27, 93, 107, 14, 106, 76], ⟨56, true, (13999/62500)⟩⟩, ⟨.polynomial 52, [92, 108, 13, 107, 33, 28, 77], ⟨67, true, (6329/50000)⟩⟩, ⟨.polynomial 18, [39, 28, 97, 48, 19, 107, 77], ⟨37, true, (33377/125000)⟩⟩]
def state32 : List Endpoint := [⟨37, true, (33377/125000)⟩, ⟨67, true, (6329/50000)⟩, ⟨56, true, (13999/62500)⟩, ⟨46, true, (213989/1000000)⟩, ⟨15, true, (184743/1000000)⟩, ⟨679, true, (193289/1000000)⟩, ⟨167, true, (183439/1000000)⟩, ⟨149, true, (1544/15625)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨37, true, (33377/125000)⟩, ⟨67, true, (6329/50000)⟩, ⟨56, true, (13999/62500)⟩, ⟨46, true, (213989/1000000)⟩, ⟨15, true, (184743/1000000)⟩, ⟨679, true, (193289/1000000)⟩, ⟨167, true, (183439/1000000)⟩, ⟨149, true, (1544/15625)⟩, ⟨129, true, (21217/200000)⟩, ⟨347, true, (13557/125000)⟩, ⟨247, true, (75489/500000)⟩, ⟨236, true, (56607/500000)⟩, ⟨29, true, (62837/500000)⟩, ⟨456, true, (18373/62500)⟩, ⟨259, true, (7398/15625)⟩, ⟨239, true, (404763/1000000)⟩, ⟨235, true, (511893/1000000)⟩, ⟨14, true, (81357/200000)⟩, ⟨24, true, (434131/1000000)⟩, ⟨23, true, (149293/500000)⟩, ⟨346, true, (244947/1000000)⟩, ⟨246, true, (25707/200000)⟩, ⟨17, true, (44157/200000)⟩, ⟨179, true, (95477/1000000)⟩, ⟨279, false, (305637/500000)⟩, ⟨467, true, (1687/15625)⟩, ⟨146, true, (465673/1000000)⟩, ⟨279, true, (370439/1000000)⟩, ⟨49, true, (201747/500000)⟩, ⟨27, true, (154969/500000)⟩, ⟨25, true, (405773/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 19, 21, 22, 23, 24, 25, 26, 29, 32, 33, 38, 39, 43, 48, 49, 50, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 56, [52, 58, 26, 14, 13, 8, 36], ⟨156, true, (60047/200000)⟩⟩, ⟨.polynomial 20, [65, 69, 18, 12, 71, 21, 43], ⟨136, true, (96649/500000)⟩⟩, ⟨.polynomial 71, [65, 70, 30, 13, 14, 22, 44], ⟨369, true, (204357/1000000)⟩⟩, ⟨.polynomial 69, [22, 10, 18, 20, 15, 60, 40], ⟨39, true, (282369/1000000)⟩⟩, ⟨.polynomial 57, [34, 52, 65, 21, 33, 56, 41], ⟨57, true, (129889/1000000)⟩⟩, ⟨.polynomial 58, [23, 28, 22, 32, 75, 52, 42], ⟨79, true, (5727/25000)⟩⟩, ⟨.polynomial 59, [75, 74, 17], ⟨23, true, (149607/500000)⟩⟩, ⟨.polynomial 60, [25, 38, 44], ⟨14, false, (172841/250000)⟩⟩]
def state33 : List Endpoint := [⟨14, false, (172841/250000)⟩, ⟨23, true, (149607/500000)⟩, ⟨79, true, (5727/25000)⟩, ⟨57, true, (129889/1000000)⟩, ⟨39, true, (282369/1000000)⟩, ⟨369, true, (204357/1000000)⟩, ⟨136, true, (96649/500000)⟩, ⟨156, true, (60047/200000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 21, [77, 11, 29], ⟨24, true, (108881/250000)⟩⟩, ⟨.polynomial 22, [78, 11, 71], ⟨25, true, (6406/15625)⟩⟩, ⟨.polynomial 61, [79, 11, 69], ⟨27, true, (15629/50000)⟩⟩, ⟨.polynomial 62, [78, 5, 58], ⟨49, true, (10377/25000)⟩⟩, ⟨.polynomial 63, [23, 70, 9], ⟨239, true, (410571/1000000)⟩⟩, ⟨.polynomial 70, [49, 27, 45], ⟨245, false, (652023/1000000)⟩⟩, ⟨.polynomial 26, [76, 74, 13], ⟨125, true, (97247/200000)⟩⟩, ⟨.polynomial 28, [75, 74, 21], ⟨127, true, (369439/1000000)⟩⟩]
def state34 : List Endpoint := [⟨127, true, (369439/1000000)⟩, ⟨125, true, (97247/200000)⟩, ⟨245, false, (652023/1000000)⟩, ⟨239, true, (410571/1000000)⟩, ⟨49, true, (10377/25000)⟩, ⟨27, true, (15629/50000)⟩, ⟨25, true, (6406/15625)⟩, ⟨24, true, (108881/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 29, [75, 74, 21], ⟨279, true, (379289/1000000)⟩⟩, ⟨.polynomial 72, [42, 64, 22], ⟨469, true, (394257/1000000)⟩⟩, ⟨.polynomial 73, [7, 42], ⟨29, true, (125803/1000000)⟩⟩, ⟨.polynomial 31, [12], ⟨234, true, (149607/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [63, 31, 88, 89, 37, 84, 77], ⟨146, true, (472199/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [64, 32, 89, 90, 88, 31, 30], ⟨467, true, (108757/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [65, 33, 90, 91, 26, 7, 77], ⟨156, true, (150433/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [66, 34, 91, 92, 45, 7, 76], ⟨167, true, (185697/1000000)⟩⟩]
def state35 : List Endpoint := [⟨167, true, (185697/1000000)⟩, ⟨156, true, (150433/500000)⟩, ⟨467, true, (108757/1000000)⟩, ⟨146, true, (472199/1000000)⟩, ⟨234, true, (149607/500000)⟩, ⟨29, true, (125803/1000000)⟩, ⟨469, true, (394257/1000000)⟩, ⟨279, true, (379289/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [64, 75, 19, 91, 17, 4, 40], ⟨237, true, (327879/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [17, 73, 47, 92, 16, 89], ⟨247, true, (151939/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [18, 74, 48, 93, 7, 62, 34], ⟨279, false, (76187/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [13, 78, 88, 1, 35, 34, 73], ⟨179, true, (19139/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [65, 7, 88, 49, 42, 77, 74], ⟨569, true, (148987/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [65, 11, 87, 50, 99, 46, 95], ⟨16, true, (63147/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [66, 77, 13, 4, 100, 47, 96], ⟨17, true, (45757/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [66, 2, 89, 93, 47, 18], ⟨236, true, (113931/1000000)⟩⟩]
def state36 : List Endpoint := [⟨236, true, (113931/1000000)⟩, ⟨17, true, (45757/200000)⟩, ⟨16, true, (63147/500000)⟩, ⟨569, true, (148987/500000)⟩, ⟨179, true, (19139/200000)⟩, ⟨279, false, (76187/125000)⟩, ⟨247, true, (151939/1000000)⟩, ⟨237, true, (327879/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨236, true, (113931/1000000)⟩, ⟨17, true, (45757/200000)⟩, ⟨16, true, (63147/500000)⟩, ⟨569, true, (148987/500000)⟩, ⟨179, true, (19139/200000)⟩, ⟨279, false, (76187/125000)⟩, ⟨247, true, (151939/1000000)⟩, ⟨237, true, (327879/1000000)⟩, ⟨167, true, (185697/1000000)⟩, ⟨156, true, (150433/500000)⟩, ⟨467, true, (108757/1000000)⟩, ⟨146, true, (472199/1000000)⟩, ⟨234, true, (149607/500000)⟩, ⟨279, true, (379289/1000000)⟩, ⟨49, true, (10377/25000)⟩, ⟨27, true, (15629/50000)⟩, ⟨25, true, (6406/15625)⟩, ⟨14, false, (172841/250000)⟩, ⟨39, true, (282369/1000000)⟩, ⟨369, true, (204357/1000000)⟩, ⟨136, true, (96649/500000)⟩, ⟨37, true, (33377/125000)⟩, ⟨46, true, (213989/1000000)⟩, ⟨679, true, (193289/1000000)⟩, ⟨149, true, (1544/15625)⟩, ⟨129, true, (21217/200000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 20, 21, 22, 24, 28, 29, 30, 32, 35, 37, 39, 40, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [30, 3, 53, 57, 32, 47, 24], ⟨146, false, (39533/62500)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [6, 24, 54, 55, 7, 59], ⟨246, true, (129077/1000000)⟩⟩, ⟨.polynomial 35, [14, 31], ⟨346, true, (246317/1000000)⟩⟩, ⟨.polynomial 0, [66, 65, 3], ⟨23, true, (299931/1000000)⟩⟩, ⟨.polynomial 36, [67, 26, 2], ⟨24, true, (218033/500000)⟩⟩, ⟨.polynomial 39, [66, 6, 48], ⟨14, true, (82957/200000)⟩⟩, ⟨.polynomial 40, [13, 62, 55], ⟨235, true, (513879/1000000)⟩⟩, ⟨.polynomial 64, [7, 62, 27], ⟨123, true, (400229/1000000)⟩⟩]
def state37 : List Endpoint := [⟨123, true, (400229/1000000)⟩, ⟨235, true, (513879/1000000)⟩, ⟨14, true, (82957/200000)⟩, ⟨24, true, (218033/500000)⟩, ⟨23, true, (299931/1000000)⟩, ⟨346, true, (246317/1000000)⟩, ⟨246, true, (129077/1000000)⟩, ⟨146, false, (39533/62500)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 65, [8, 61, 27], ⟨239, true, (51411/125000)⟩⟩, ⟨.polynomial 74, [7, 64, 20], ⟨124, true, (173569/250000)⟩⟩, ⟨.polynomial 42, [67, 65, 19], ⟨125, true, (243433/500000)⟩⟩, ⟨.polynomial 43, [68, 64, 14], ⟨259, true, (241987/500000)⟩⟩, ⟨.polynomial 44, [67, 66, 20], ⟨127, true, (371697/1000000)⟩⟩, ⟨.polynomial 45, [59, 23, 53], ⟨456, true, (294757/1000000)⟩⟩, ⟨.polynomial 66, [9, 39, 78, 72, 46], ⟨29, true, (25283/200000)⟩⟩, ⟨.polynomial 67, [8, 68, 6, 72, 45], ⟨236, true, (22853/200000)⟩⟩]
def state38 : List Endpoint := [⟨236, true, (22853/200000)⟩, ⟨29, true, (25283/200000)⟩, ⟨456, true, (294757/1000000)⟩, ⟨127, true, (371697/1000000)⟩, ⟨259, true, (241987/500000)⟩, ⟨125, true, (243433/500000)⟩, ⟨124, true, (173569/250000)⟩, ⟨239, true, (51411/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 7, [11, 59, 77, 6, 33], ⟨247, true, (152049/1000000)⟩⟩, ⟨.polynomial 48, [69, 27, 14, 60, 16], ⟨347, true, (10919/100000)⟩⟩, ⟨.polynomial 49, [82, 70, 12, 10, 50], ⟨13, true, (234433/1000000)⟩⟩, ⟨.polynomial 9, [83, 43, 79, 9, 36], ⟨129, true, (26671/250000)⟩⟩, ⟨.polynomial 10, [78, 61, 0, 64, 50], ⟨149, true, (9889/100000)⟩⟩, ⟨.polynomial 14, [76, 42, 75, 2, 8, 83, 59], ⟨167, true, (187359/1000000)⟩⟩, ⟨.polynomial 15, [76, 40, 35, 84, 75, 43, 60], ⟨679, true, (99637/500000)⟩⟩, ⟨.polynomial 17, [35, 25, 75, 86, 13, 85, 56], ⟨46, true, (214893/1000000)⟩⟩]
def state39 : List Endpoint := [⟨46, true, (214893/1000000)⟩, ⟨679, true, (99637/500000)⟩, ⟨167, true, (187359/1000000)⟩, ⟨149, true, (9889/100000)⟩, ⟨129, true, (26671/250000)⟩, ⟨13, true, (234433/1000000)⟩, ⟨347, true, (10919/100000)⟩, ⟨247, true, (152049/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 51, [17, 26, 74, 87, 13, 86, 57], ⟨56, true, (28343/125000)⟩⟩, ⟨.polynomial 52, [73, 88, 12, 87, 32, 27, 58], ⟨67, true, (128223/1000000)⟩⟩, ⟨.polynomial 18, [38, 27, 78, 41, 18, 87, 58], ⟨37, true, (135963/500000)⟩⟩, ⟨.polynomial 56, [74, 80, 38, 15, 13, 7, 58], ⟨156, true, (61943/200000)⟩⟩, ⟨.polynomial 20, [18, 90, 22, 12, 92, 25, 65], ⟨136, true, (24433/125000)⟩⟩, ⟨.polynomial 71, [87, 91, 43, 13, 14, 26, 66], ⟨369, true, (51851/250000)⟩⟩, ⟨.polynomial 69, [26, 9, 21, 24, 15, 82, 62], ⟨39, true, (289687/1000000)⟩⟩, ⟨.polynomial 57, [47, 74, 87, 25, 46, 78, 63], ⟨57, true, (131557/1000000)⟩⟩]
def state40 : List Endpoint := [⟨57, true, (131557/1000000)⟩, ⟨39, true, (289687/1000000)⟩, ⟨369, true, (51851/250000)⟩, ⟨136, true, (24433/125000)⟩, ⟨156, true, (61943/200000)⟩, ⟨37, true, (135963/500000)⟩, ⟨67, true, (128223/1000000)⟩, ⟨56, true, (28343/125000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 58, [27, 36, 26, 45, 96, 74, 64], ⟨79, true, (29621/125000)⟩⟩, ⟨.polynomial 59, [96, 95, 17], ⟨23, true, (60053/200000)⟩⟩, ⟨.polynomial 60, [29, 60, 66], ⟨14, false, (689429/1000000)⟩⟩, ⟨.polynomial 21, [98, 11, 33], ⟨24, true, (43697/100000)⟩⟩, ⟨.polynomial 22, [99, 11, 93], ⟨25, true, (51593/125000)⟩⟩, ⟨.polynomial 61, [100, 11, 91], ⟨27, true, (314223/1000000)⟩⟩, ⟨.polynomial 62, [99, 5, 80], ⟨49, true, (52871/125000)⟩⟩, ⟨.polynomial 63, [23, 92, 9], ⟨239, true, (414669/1000000)⟩⟩]
def state41 : List Endpoint := [⟨239, true, (414669/1000000)⟩, ⟨49, true, (52871/125000)⟩, ⟨27, true, (314223/1000000)⟩, ⟨25, true, (51593/125000)⟩, ⟨24, true, (43697/100000)⟩, ⟨14, false, (689429/1000000)⟩, ⟨23, true, (60053/200000)⟩, ⟨79, true, (29621/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨239, true, (414669/1000000)⟩, ⟨49, true, (52871/125000)⟩, ⟨27, true, (314223/1000000)⟩, ⟨25, true, (51593/125000)⟩, ⟨24, true, (43697/100000)⟩, ⟨14, false, (689429/1000000)⟩, ⟨23, true, (60053/200000)⟩, ⟨57, true, (131557/1000000)⟩, ⟨39, true, (289687/1000000)⟩, ⟨369, true, (51851/250000)⟩, ⟨136, true, (24433/125000)⟩, ⟨156, true, (61943/200000)⟩, ⟨37, true, (135963/500000)⟩, ⟨46, true, (214893/1000000)⟩, ⟨679, true, (99637/500000)⟩, ⟨167, true, (187359/1000000)⟩, ⟨149, true, (9889/100000)⟩, ⟨129, true, (26671/250000)⟩, ⟨347, true, (10919/100000)⟩, ⟨247, true, (152049/1000000)⟩, ⟨236, true, (22853/200000)⟩, ⟨259, true, (241987/500000)⟩, ⟨124, true, (173569/250000)⟩, ⟨235, true, (513879/1000000)⟩, ⟨14, true, (82957/200000)⟩, ⟨246, true, (129077/1000000)⟩, ⟨17, true, (45757/200000)⟩, ⟨279, false, (76187/125000)⟩, ⟨467, true, (108757/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 22, 23, 24, 28, 30, 33, 34, 38, 41, 45, 50, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 70, [34, 21, 30], ⟨245, false, (641521/1000000)⟩⟩, ⟨.polynomial 26, [61, 59, 12], ⟨125, true, (99143/200000)⟩⟩, ⟨.polynomial 28, [60, 59, 17], ⟨127, true, (373359/1000000)⟩⟩, ⟨.polynomial 29, [60, 59, 17], ⟨279, true, (192637/500000)⟩⟩, ⟨.polynomial 72, [32, 49, 18], ⟨469, true, (401031/1000000)⟩⟩, ⟨.polynomial 73, [7, 32], ⟨29, true, (127011/1000000)⟩⟩, ⟨.polynomial 31, [12], ⟨234, true, (60053/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [48, 27, 72, 73, 31, 29, 62], ⟨146, true, (19073/40000)⟩⟩]
def state42 : List Endpoint := [⟨146, true, (19073/40000)⟩, ⟨234, true, (60053/200000)⟩, ⟨29, true, (127011/1000000)⟩, ⟨469, true, (401031/1000000)⟩, ⟨279, true, (192637/500000)⟩, ⟨127, true, (373359/1000000)⟩, ⟨125, true, (99143/200000)⟩, ⟨245, false, (641521/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [49, 28, 73, 74, 72, 27, 26], ⟨467, true, (13643/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [50, 29, 74, 75, 35, 6, 60], ⟨167, true, (94479/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [48, 59, 17, 74, 16, 3, 33], ⟨237, true, (10283/31250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [16, 57, 37, 75, 15, 33], ⟨247, true, (76299/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [17, 58, 38, 76, 79, 47], ⟨127, false, (627481/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [18, 59, 39, 77, 7, 47, 30], ⟨279, false, (304251/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [13, 63, 73, 2, 31, 30, 58], ⟨179, true, (95837/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [50, 7, 73, 40, 36, 62, 59], ⟨569, true, (61139/200000)⟩⟩]
def state43 : List Endpoint := [⟨569, true, (61139/200000)⟩, ⟨179, true, (95837/1000000)⟩, ⟨279, false, (304251/500000)⟩, ⟨127, false, (627481/1000000)⟩, ⟨247, true, (76299/500000)⟩, ⟨237, true, (10283/31250)⟩, ⟨167, true, (94479/500000)⟩, ⟨467, true, (13643/125000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [50, 11, 72, 41, 83, 40, 79], ⟨16, true, (63571/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [51, 62, 13, 5, 84, 41, 80], ⟨17, true, (58611/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [51, 2, 74, 78, 41, 18], ⟨236, true, (114683/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [52, 3, 75, 79, 54, 69, 35], ⟨146, false, (632519/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [6, 34, 76, 77, 8, 81], ⟨246, true, (129389/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 1,7, false⟩, [7, 35, 77, 78, 8, 6], ⟨167, false, (421033/1000000)⟩⟩, ⟨.polynomial 35, [15, 54], ⟨346, true, (247183/1000000)⟩⟩, ⟨.polynomial 0, [89, 88, 4], ⟨23, true, (300683/1000000)⟩⟩]
def state44 : List Endpoint := [⟨23, true, (300683/1000000)⟩, ⟨346, true, (247183/1000000)⟩, ⟨167, false, (421033/1000000)⟩, ⟨246, true, (129389/1000000)⟩, ⟨146, false, (632519/1000000)⟩, ⟨236, true, (114683/1000000)⟩, ⟨17, true, (58611/250000)⟩, ⟨16, true, (63571/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 36, [90, 37, 3], ⟨24, true, (218641/500000)⟩⟩, ⟨.polynomial 39, [89, 7, 71], ⟨14, true, (105111/250000)⟩⟩, ⟨.polynomial 40, [15, 85, 78], ⟨235, true, (32191/62500)⟩⟩, ⟨.polynomial 64, [8, 85, 37], ⟨123, true, (403147/1000000)⟩⟩, ⟨.polynomial 65, [9, 84, 37], ⟨239, true, (415087/1000000)⟩⟩, ⟨.polynomial 74, [8, 87, 21], ⟨124, true, (349607/500000)⟩⟩, ⟨.polynomial 43, [90, 86, 14], ⟨259, true, (98339/200000)⟩⟩, ⟨.polynomial 44, [89, 88, 21], ⟨127, true, (187479/500000)⟩⟩]
def state45 : List Endpoint := [⟨127, true, (187479/500000)⟩, ⟨259, true, (98339/200000)⟩, ⟨124, true, (349607/500000)⟩, ⟨239, true, (415087/1000000)⟩, ⟨123, true, (403147/1000000)⟩, ⟨235, true, (32191/62500)⟩, ⟨14, true, (105111/250000)⟩, ⟨24, true, (218641/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 45, [81, 23, 75], ⟨456, true, (36893/125000)⟩⟩, ⟨.polynomial 67, [6, 89, 4, 93, 66], ⟨236, true, (359/3125)⟩⟩, ⟨.polynomial 7, [9, 80, 98, 4, 39], ⟨247, true, (76653/500000)⟩⟩, ⟨.polynomial 48, [90, 26, 12, 81, 15], ⟨347, true, (54789/500000)⟩⟩, ⟨.polynomial 49, [103, 91, 10, 8, 71], ⟨13, true, (238417/1000000)⟩⟩, ⟨.polynomial 9, [104, 53, 100, 7, 42], ⟨129, true, (107659/1000000)⟩⟩, ⟨.polynomial 75, [96, 29, 95, 30, 16], ⟨246, true, (129431/1000000)⟩⟩, ⟨.polynomial 10, [100, 83, 1, 86, 72], ⟨149, true, (99011/1000000)⟩⟩]
def state46 : List Endpoint := [⟨149, true, (99011/1000000)⟩, ⟨246, true, (129431/1000000)⟩, ⟨129, true, (107659/1000000)⟩, ⟨13, true, (238417/1000000)⟩, ⟨347, true, (54789/500000)⟩, ⟨247, true, (76653/500000)⟩, ⟨236, true, (359/3125)⟩, ⟨456, true, (36893/125000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨149, true, (99011/1000000)⟩, ⟨246, true, (129431/1000000)⟩, ⟨129, true, (107659/1000000)⟩, ⟨13, true, (238417/1000000)⟩, ⟨347, true, (54789/500000)⟩, ⟨247, true, (76653/500000)⟩, ⟨236, true, (359/3125)⟩, ⟨456, true, (36893/125000)⟩, ⟨127, true, (187479/500000)⟩, ⟨259, true, (98339/200000)⟩, ⟨124, true, (349607/500000)⟩, ⟨239, true, (415087/1000000)⟩, ⟨123, true, (403147/1000000)⟩, ⟨235, true, (32191/62500)⟩, ⟨14, true, (105111/250000)⟩, ⟨24, true, (218641/500000)⟩, ⟨23, true, (300683/1000000)⟩, ⟨346, true, (247183/1000000)⟩, ⟨17, true, (58611/250000)⟩, ⟨16, true, (63571/500000)⟩, ⟨179, true, (95837/1000000)⟩, ⟨279, false, (304251/500000)⟩, ⟨237, true, (10283/31250)⟩, ⟨467, true, (13643/125000)⟩, ⟨146, true, (19073/40000)⟩, ⟨234, true, (60053/200000)⟩, ⟨29, true, (127011/1000000)⟩, ⟨279, true, (192637/500000)⟩, ⟨125, true, (99143/200000)⟩, ⟨49, true, (52871/125000)⟩, ⟨27, true, (314223/1000000)⟩, ⟨25, true, (51593/125000)⟩, ⟨39, true, (289687/1000000)⟩, ⟨37, true, (135963/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 25, 26, 29, 31, 32, 33, 34, 36, 38, 41, 42, 43, 48, 52, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 14, [63, 33, 62, 3, 8, 70, 46], ⟨167, true, (189967/1000000)⟩⟩, ⟨.polynomial 15, [63, 33, 28, 71, 62, 34, 47], ⟨679, true, (101591/500000)⟩⟩, ⟨.polynomial 17, [27, 21, 62, 73, 12, 72, 43], ⟨46, true, (13511/62500)⟩⟩, ⟨.polynomial 51, [16, 22, 61, 74, 31, 73, 44], ⟨56, true, (114439/500000)⟩⟩, ⟨.polynomial 52, [60, 75, 12, 74, 26, 23, 45], ⟨67, true, (12933/100000)⟩⟩, ⟨.polynomial 18, [30, 23, 65, 35, 17, 74, 45], ⟨37, true, (68811/250000)⟩⟩, ⟨.polynomial 56, [61, 67, 30, 15, 13, 8, 45], ⟨156, true, (63369/200000)⟩⟩, ⟨.polynomial 20, [17, 77, 21, 13, 79, 24, 52], ⟨136, true, (98779/500000)⟩⟩]
def state47 : List Endpoint := [⟨136, true, (98779/500000)⟩, ⟨156, true, (63369/200000)⟩, ⟨37, true, (68811/250000)⟩, ⟨67, true, (12933/100000)⟩, ⟨56, true, (114439/500000)⟩, ⟨46, true, (13511/62500)⟩, ⟨679, true, (101591/500000)⟩, ⟨167, true, (189967/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 71, [74, 78, 37, 14, 34, 25, 53], ⟨369, true, (10473/50000)⟩⟩, ⟨.polynomial 69, [25, 9, 20, 23, 35, 69, 49], ⟨39, true, (294579/1000000)⟩⟩, ⟨.polynomial 57, [41, 61, 74, 24, 40, 65, 50], ⟨57, true, (132681/1000000)⟩⟩, ⟨.polynomial 58, [26, 31, 25, 38, 83, 61, 51], ⟨79, true, (60623/250000)⟩⟩, ⟨.polynomial 59, [83, 82, 18], ⟨23, true, (3761/12500)⟩⟩, ⟨.polynomial 60, [28, 47, 53], ⟨14, false, (688213/1000000)⟩⟩, ⟨.polynomial 21, [85, 11, 15], ⟨24, true, (438607/1000000)⟩⟩, ⟨.polynomial 22, [86, 11, 80], ⟨25, true, (207439/500000)⟩⟩]
def state48 : List Endpoint := [⟨25, true, (207439/500000)⟩, ⟨24, true, (438607/1000000)⟩, ⟨14, false, (688213/1000000)⟩, ⟨23, true, (3761/12500)⟩, ⟨79, true, (60623/250000)⟩, ⟨57, true, (132681/1000000)⟩, ⟨39, true, (294579/1000000)⟩, ⟨369, true, (10473/50000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 61, [87, 11, 78], ⟨27, true, (31533/100000)⟩⟩, ⟨.polynomial 62, [86, 5, 67], ⟨49, true, (107123/250000)⟩⟩, ⟨.polynomial 63, [24, 79, 9], ⟨239, true, (20867/50000)⟩⟩, ⟨.polynomial 70, [58, 28, 54], ⟨245, false, (3169/5000)⟩⟩, ⟨.polynomial 76, [21, 83, 44], ⟨124, true, (87407/125000)⟩⟩, ⟨.polynomial 26, [86, 84, 14], ⟨125, true, (100569/200000)⟩⟩, ⟨.polynomial 28, [85, 84, 21], ⟨127, true, (375967/1000000)⟩⟩, ⟨.polynomial 29, [85, 84, 21], ⟨279, true, (194591/500000)⟩⟩]
def state49 : List Endpoint := [⟨279, true, (194591/500000)⟩, ⟨127, true, (375967/1000000)⟩, ⟨125, true, (100569/200000)⟩, ⟨124, true, (87407/125000)⟩, ⟨245, false, (3169/5000)⟩, ⟨239, true, (20867/50000)⟩, ⟨49, true, (107123/250000)⟩, ⟨27, true, (31533/100000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 72, [47, 74, 22], ⟨469, true, (202663/500000)⟩⟩, ⟨.polynomial 73, [8, 46], ⟨29, true, (25553/200000)⟩⟩, ⟨.polynomial 31, [13], ⟨234, true, (3761/12500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [73, 33, 97, 98, 41, 6, 87], ⟨146, true, (120281/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [74, 34, 98, 99, 97, 33, 32], ⟨467, true, (109497/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [75, 35, 99, 100, 47, 6, 85], ⟨167, true, (19121/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [73, 84, 19, 99, 17, 3, 43], ⟨237, true, (329747/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [17, 82, 49, 100, 16, 10], ⟨247, true, (76881/500000)⟩⟩]
def state50 : List Endpoint := [⟨247, true, (76881/500000)⟩, ⟨237, true, (329747/1000000)⟩, ⟨167, true, (19121/100000)⟩, ⟨467, true, (109497/1000000)⟩, ⟨146, true, (120281/250000)⟩, ⟨234, true, (3761/12500)⟩, ⟨29, true, (25553/200000)⟩, ⟨469, true, (202663/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨247, true, (76881/500000)⟩, ⟨237, true, (329747/1000000)⟩, ⟨167, true, (19121/100000)⟩, ⟨467, true, (109497/1000000)⟩, ⟨146, true, (120281/250000)⟩, ⟨234, true, (3761/12500)⟩, ⟨29, true, (25553/200000)⟩, ⟨469, true, (202663/500000)⟩, ⟨279, true, (194591/500000)⟩, ⟨125, true, (100569/200000)⟩, ⟨245, false, (3169/5000)⟩, ⟨239, true, (20867/50000)⟩, ⟨49, true, (107123/250000)⟩, ⟨27, true, (31533/100000)⟩, ⟨25, true, (207439/500000)⟩, ⟨14, false, (688213/1000000)⟩, ⟨39, true, (294579/1000000)⟩, ⟨369, true, (10473/50000)⟩, ⟨136, true, (98779/500000)⟩, ⟨37, true, (68811/250000)⟩, ⟨46, true, (13511/62500)⟩, ⟨679, true, (101591/500000)⟩, ⟨149, true, (99011/1000000)⟩, ⟨246, true, (129431/1000000)⟩, ⟨129, true, (107659/1000000)⟩, ⟨259, true, (98339/200000)⟩, ⟨235, true, (32191/62500)⟩, ⟨14, true, (105111/250000)⟩, ⟨17, true, (58611/250000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 18, 22, 23, 24, 26, 29, 30, 32, 33, 34, 41, 45, 46, 50, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [15, 46, 28, 64, 67, 35], ⟨127, false, (627041/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [16, 47, 29, 65, 7, 35, 25], ⟨279, false, (121559/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [12, 51, 61, 2, 26, 24, 46], ⟨179, true, (3001/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [38, 7, 61, 26, 28, 50, 47], ⟨569, true, (311851/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [38, 11, 60, 27, 71, 31, 67], ⟨16, true, (127743/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [39, 50, 13, 5, 72, 32, 68], ⟨17, true, (29799/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [39, 2, 62, 66, 32, 17], ⟨236, true, (57579/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [40, 3, 63, 67, 42, 57, 29], ⟨146, false, (79063/125000)⟩⟩]
def state51 : List Endpoint := [⟨146, false, (79063/125000)⟩, ⟨236, true, (57579/500000)⟩, ⟨17, true, (29799/125000)⟩, ⟨16, true, (127743/1000000)⟩, ⟨569, true, (311851/1000000)⟩, ⟨179, true, (3001/31250)⟩, ⟨279, false, (121559/200000)⟩, ⟨127, false, (627041/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [6, 29, 64, 65, 8, 69], ⟨246, true, (129717/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 1,7, false⟩, [7, 30, 65, 66, 8, 6], ⟨167, false, (210229/500000)⟩⟩, ⟨.polynomial 35, [15, 42], ⟨346, true, (247689/1000000)⟩⟩, ⟨.polynomial 0, [77, 76, 4], ⟨23, true, (150579/500000)⟩⟩, ⟨.polynomial 36, [78, 32, 3], ⟨24, true, (438893/1000000)⟩⟩, ⟨.polynomial 39, [77, 7, 59], ⟨14, true, (53049/125000)⟩⟩, ⟨.polynomial 40, [15, 73, 66], ⟨235, true, (515747/1000000)⟩⟩, ⟨.polynomial 64, [8, 73, 33], ⟨123, true, (101429/250000)⟩⟩]
def state52 : List Endpoint := [⟨123, true, (101429/250000)⟩, ⟨235, true, (515747/1000000)⟩, ⟨14, true, (53049/125000)⟩, ⟨24, true, (438893/1000000)⟩, ⟨23, true, (150579/500000)⟩, ⟨346, true, (247689/1000000)⟩, ⟨167, false, (210229/500000)⟩, ⟨246, true, (129717/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 65, [9, 72, 33], ⟨239, true, (208809/500000)⟩⟩, ⟨.polynomial 74, [8, 75, 21], ⟨124, true, (703841/1000000)⟩⟩, ⟨.polynomial 43, [78, 74, 14], ⟨259, true, (497851/1000000)⟩⟩, ⟨.polynomial 44, [77, 76, 21], ⟨127, true, (37721/100000)⟩⟩, ⟨.polynomial 45, [69, 23, 63], ⟨456, true, (295497/1000000)⟩⟩, ⟨.polynomial 67, [6, 77, 4, 81, 54], ⟨236, true, (115277/1000000)⟩⟩, ⟨.polynomial 7, [9, 68, 86, 4, 37], ⟨247, true, (7721/50000)⟩⟩, ⟨.polynomial 48, [78, 26, 12, 69, 15], ⟨347, true, (27473/250000)⟩⟩]
def state53 : List Endpoint := [⟨347, true, (27473/250000)⟩, ⟨247, true, (7721/50000)⟩, ⟨236, true, (115277/1000000)⟩, ⟨456, true, (295497/1000000)⟩, ⟨127, true, (37721/100000)⟩, ⟨259, true, (497851/1000000)⟩, ⟨124, true, (703841/1000000)⟩, ⟨239, true, (208809/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 49, [91, 79, 10, 8, 59], ⟨13, true, (241477/1000000)⟩⟩, ⟨.polynomial 9, [92, 47, 88, 7, 40], ⟨129, true, (108491/1000000)⟩⟩, ⟨.polynomial 75, [84, 29, 83, 30, 16], ⟨246, true, (130637/1000000)⟩⟩, ⟨.polynomial 10, [88, 71, 1, 74, 60], ⟨149, true, (49557/500000)⟩⟩, ⟨.polynomial 14, [86, 47, 85, 3, 8, 93, 69], ⟨167, true, (191819/1000000)⟩⟩, ⟨.polynomial 15, [86, 45, 37, 94, 85, 48, 70], ⟨679, true, (102891/500000)⟩⟩, ⟨.polynomial 17, [35, 25, 85, 96, 12, 95, 66], ⟨46, true, (10861/50000)⟩⟩, ⟨.polynomial 51, [16, 26, 84, 97, 40, 96, 67], ⟨56, true, (115243/500000)⟩⟩]
def state54 : List Endpoint := [⟨56, true, (115243/500000)⟩, ⟨46, true, (10861/50000)⟩, ⟨679, true, (102891/500000)⟩, ⟨167, true, (191819/1000000)⟩, ⟨149, true, (49557/500000)⟩, ⟨246, true, (130637/1000000)⟩, ⟨129, true, (108491/1000000)⟩, ⟨13, true, (241477/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 52, [83, 98, 12, 97, 33, 27, 68], ⟨67, true, (130081/1000000)⟩⟩, ⟨.polynomial 18, [38, 27, 88, 46, 17, 97, 68], ⟨37, true, (69393/250000)⟩⟩, ⟨.polynomial 56, [84, 90, 38, 15, 13, 8, 68], ⟨156, true, (4037/12500)⟩⟩, ⟨.polynomial 20, [17, 100, 21, 13, 102, 24, 75], ⟨136, true, (12447/62500)⟩⟩, ⟨.polynomial 71, [97, 101, 48, 14, 42, 25, 76], ⟨369, true, (21099/100000)⟩⟩, ⟨.polynomial 69, [25, 9, 20, 23, 43, 92, 72], ⟨39, true, (298129/1000000)⟩⟩, ⟨.polynomial 57, [52, 84, 97, 24, 51, 88, 73], ⟨57, true, (133483/1000000)⟩⟩, ⟨.polynomial 59, [105, 104, 17], ⟨23, true, (301277/1000000)⟩⟩]
def state55 : List Endpoint := [⟨23, true, (301277/1000000)⟩, ⟨57, true, (133483/1000000)⟩, ⟨39, true, (298129/1000000)⟩, ⟨369, true, (21099/100000)⟩, ⟨136, true, (12447/62500)⟩, ⟨156, true, (4037/12500)⟩, ⟨37, true, (69393/250000)⟩, ⟨67, true, (130081/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨23, true, (301277/1000000)⟩, ⟨57, true, (133483/1000000)⟩, ⟨39, true, (298129/1000000)⟩, ⟨369, true, (21099/100000)⟩, ⟨136, true, (12447/62500)⟩, ⟨156, true, (4037/12500)⟩, ⟨37, true, (69393/250000)⟩, ⟨67, true, (130081/1000000)⟩, ⟨56, true, (115243/500000)⟩, ⟨46, true, (10861/50000)⟩, ⟨679, true, (102891/500000)⟩, ⟨167, true, (191819/1000000)⟩, ⟨149, true, (49557/500000)⟩, ⟨246, true, (130637/1000000)⟩, ⟨129, true, (108491/1000000)⟩, ⟨347, true, (27473/250000)⟩, ⟨247, true, (7721/50000)⟩, ⟨236, true, (115277/1000000)⟩, ⟨259, true, (497851/1000000)⟩, ⟨235, true, (515747/1000000)⟩, ⟨14, true, (53049/125000)⟩, ⟨24, true, (438893/1000000)⟩, ⟨17, true, (29799/125000)⟩, ⟨279, false, (121559/200000)⟩, ⟨467, true, (109497/1000000)⟩, ⟨146, true, (120281/250000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 21, 25, 26, 27, 34, 38, 43, 44, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 60, [21, 26, 32], ⟨14, false, (343301/500000)⟩⟩, ⟨.polynomial 21, [64, 10, 14], ⟨24, true, (440857/1000000)⟩⟩, ⟨.polynomial 22, [65, 10, 59], ⟨25, true, (208243/500000)⟩⟩, ⟨.polynomial 61, [66, 10, 57], ⟨27, true, (316081/1000000)⟩⟩, ⟨.polynomial 63, [21, 57, 7], ⟨239, true, (419267/1000000)⟩⟩, ⟨.polynomial 70, [36, 23, 32], ⟨245, false, (156911/250000)⟩⟩, ⟨.polynomial 76, [19, 61, 31], ⟨124, true, (704761/1000000)⟩⟩, ⟨.polynomial 26, [64, 62, 12], ⟨125, true, (3181/6250)⟩⟩]
def state56 : List Endpoint := [⟨125, true, (3181/6250)⟩, ⟨124, true, (704761/1000000)⟩, ⟨245, false, (156911/250000)⟩, ⟨239, true, (419267/1000000)⟩, ⟨27, true, (316081/1000000)⟩, ⟨25, true, (208243/500000)⟩, ⟨24, true, (440857/1000000)⟩, ⟨14, false, (343301/500000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 28, [63, 62, 19], ⟨127, true, (377819/1000000)⟩⟩, ⟨.polynomial 29, [63, 62, 19], ⟨279, true, (195891/500000)⟩⟩, ⟨.polynomial 72, [34, 52, 20], ⟨469, true, (408279/1000000)⟩⟩, ⟨.polynomial 73, [7, 34], ⟨29, true, (128287/1000000)⟩⟩, ⟨.polynomial 31, [12], ⟨234, true, (301277/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [51, 30, 75, 76, 33, 6, 65], ⟨146, true, (242279/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [52, 31, 76, 77, 75, 30, 29], ⟨467, true, (27451/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [53, 32, 77, 78, 37, 6, 63], ⟨167, true, (192787/1000000)⟩⟩]
def state57 : List Endpoint := [⟨167, true, (192787/1000000)⟩, ⟨467, true, (27451/250000)⟩, ⟨146, true, (242279/500000)⟩, ⟨234, true, (301277/1000000)⟩, ⟨29, true, (128287/1000000)⟩, ⟨469, true, (408279/1000000)⟩, ⟨279, true, (195891/500000)⟩, ⟨127, true, (377819/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [51, 62, 17, 77, 16, 3, 35], ⟨237, true, (330183/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [16, 60, 39, 78, 15, 10], ⟨247, true, (155173/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [17, 61, 40, 79, 82, 50], ⟨127, false, (78307/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [18, 62, 41, 80, 7, 50, 33], ⟨279, false, (606981/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [14, 66, 76, 2, 34, 32, 61], ⟨179, true, (96201/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [53, 7, 76, 34, 39, 65, 62], ⟨569, true, (19801/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [53, 11, 75, 35, 86, 42, 82], ⟨16, true, (64081/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [54, 65, 13, 5, 87, 43, 83], ⟨17, true, (30141/125000)⟩⟩]
def state58 : List Endpoint := [⟨17, true, (30141/125000)⟩, ⟨16, true, (64081/500000)⟩, ⟨569, true, (19801/62500)⟩, ⟨179, true, (96201/1000000)⟩, ⟨279, false, (606981/1000000)⟩, ⟨127, false, (78307/125000)⟩, ⟨247, true, (155173/1000000)⟩, ⟨237, true, (330183/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [54, 2, 77, 81, 43, 19], ⟨236, true, (115481/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [55, 3, 78, 82, 57, 72, 37], ⟨146, false, (632491/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 1,7, false⟩, [6, 36, 79, 80, 7, 5], ⟨167, false, (419749/1000000)⟩⟩, ⟨.polynomial 35, [14, 56], ⟨346, true, (15501/62500)⟩⟩, ⟨.polynomial 0, [91, 90, 3], ⟨23, true, (301481/1000000)⟩⟩, ⟨.polynomial 39, [90, 5, 72], ⟨14, true, (53391/125000)⟩⟩, ⟨.polynomial 40, [13, 86, 79], ⟨235, true, (516183/1000000)⟩⟩, ⟨.polynomial 64, [6, 86, 35], ⟨123, true, (407633/1000000)⟩⟩]
def state59 : List Endpoint := [⟨123, true, (407633/1000000)⟩, ⟨235, true, (516183/1000000)⟩, ⟨14, true, (53391/125000)⟩, ⟨23, true, (301481/1000000)⟩, ⟨346, true, (15501/62500)⟩, ⟨167, false, (419749/1000000)⟩, ⟨146, false, (632491/1000000)⟩, ⟨236, true, (115481/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 65, [7, 85, 35], ⟨239, true, (419471/1000000)⟩⟩, ⟨.polynomial 74, [46, 88, 19], ⟨124, true, (141639/200000)⟩⟩, ⟨.polynomial 43, [91, 87, 12], ⟨259, true, (15713/31250)⟩⟩, ⟨.polynomial 44, [90, 89, 19], ⟨127, true, (378787/1000000)⟩⟩, ⟨.polynomial 45, [82, 21, 76], ⟨456, true, (73951/250000)⟩⟩, ⟨.polynomial 67, [6, 90, 4, 94, 67], ⟨236, true, (2889/25000)⟩⟩, ⟨.polynomial 7, [36, 81, 99, 4, 37], ⟨247, true, (77819/500000)⟩⟩, ⟨.polynomial 48, [91, 24, 11, 82, 13], ⟨347, true, (110149/1000000)⟩⟩]
def state60 : List Endpoint := [⟨347, true, (110149/1000000)⟩, ⟨247, true, (77819/500000)⟩, ⟨236, true, (2889/25000)⟩, ⟨456, true, (73951/250000)⟩, ⟨127, true, (378787/1000000)⟩, ⟨259, true, (15713/31250)⟩, ⟨124, true, (141639/200000)⟩, ⟨239, true, (419471/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨347, true, (110149/1000000)⟩, ⟨247, true, (77819/500000)⟩, ⟨236, true, (2889/25000)⟩, ⟨456, true, (73951/250000)⟩, ⟨127, true, (378787/1000000)⟩, ⟨259, true, (15713/31250)⟩, ⟨124, true, (141639/200000)⟩, ⟨239, true, (419471/1000000)⟩, ⟨123, true, (407633/1000000)⟩, ⟨235, true, (516183/1000000)⟩, ⟨14, true, (53391/125000)⟩, ⟨23, true, (301481/1000000)⟩, ⟨346, true, (15501/62500)⟩, ⟨167, false, (419749/1000000)⟩, ⟨17, true, (30141/125000)⟩, ⟨16, true, (64081/500000)⟩, ⟨279, false, (606981/1000000)⟩, ⟨237, true, (330183/1000000)⟩, ⟨467, true, (27451/250000)⟩, ⟨146, true, (242279/500000)⟩, ⟨234, true, (301277/1000000)⟩, ⟨29, true, (128287/1000000)⟩, ⟨279, true, (195891/500000)⟩, ⟨125, true, (3181/6250)⟩, ⟨27, true, (316081/1000000)⟩, ⟨25, true, (208243/500000)⟩, ⟨24, true, (440857/1000000)⟩, ⟨14, false, (343301/500000)⟩, ⟨39, true, (298129/1000000)⟩, ⟨37, true, (69393/250000)⟩, ⟨149, true, (49557/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 20, 23, 25, 26, 27, 28, 30, 32, 36, 37, 38, 39, 42, 46, 52, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 49, [69, 57, 10, 8, 37], ⟨13, true, (121839/500000)⟩⟩, ⟨.polynomial 9, [70, 31, 66, 7, 28], ⟨129, true, (109349/1000000)⟩⟩, ⟨.polynomial 75, [62, 20, 61, 21, 15], ⟨246, true, (131687/1000000)⟩⟩, ⟨.polynomial 10, [66, 49, 1, 52, 38], ⟨149, true, (99219/1000000)⟩⟩, ⟨.polynomial 14, [64, 33, 63, 3, 8, 71, 47], ⟨167, true, (193129/1000000)⟩⟩, ⟨.polynomial 15, [64, 33, 27, 72, 63, 34, 48], ⟨679, true, (207601/1000000)⟩⟩, ⟨.polynomial 17, [26, 21, 63, 74, 12, 73, 44], ⟨46, true, (109051/500000)⟩⟩, ⟨.polynomial 51, [16, 22, 62, 75, 30, 74, 45], ⟨56, true, (2897/12500)⟩⟩]
def state61 : List Endpoint := [⟨56, true, (2897/12500)⟩, ⟨46, true, (109051/500000)⟩, ⟨679, true, (207601/1000000)⟩, ⟨167, true, (193129/1000000)⟩, ⟨149, true, (99219/1000000)⟩, ⟨246, true, (131687/1000000)⟩, ⟨129, true, (109349/1000000)⟩, ⟨13, true, (121839/500000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 52, [61, 76, 12, 75, 25, 23, 46], ⟨67, true, (130597/1000000)⟩⟩, ⟨.polynomial 53, [5, 77, 7, 2, 72, 24, 46], ⟨69, true, (69607/500000)⟩⟩, ⟨.polynomial 18, [30, 24, 67, 34, 18, 76, 47], ⟨37, true, (69797/250000)⟩⟩, ⟨.polynomial 77, [78, 16, 1, 20, 39, 73, 52], ⟨369, true, (106049/500000)⟩⟩, ⟨.polynomial 56, [64, 70, 31, 17, 15, 10, 48], ⟨156, true, (327983/1000000)⟩⟩, ⟨.polynomial 20, [19, 80, 23, 15, 82, 25, 55], ⟨136, true, (40083/200000)⟩⟩, ⟨.polynomial 69, [25, 10, 21, 24, 35, 71, 51], ⟨39, true, (300661/1000000)⟩⟩, ⟨.polynomial 57, [40, 63, 76, 25, 39, 67, 52], ⟨57, true, (134049/1000000)⟩⟩]
def state62 : List Endpoint := [⟨57, true, (134049/1000000)⟩, ⟨39, true, (300661/1000000)⟩, ⟨136, true, (40083/200000)⟩, ⟨156, true, (327983/1000000)⟩, ⟨369, true, (106049/500000)⟩, ⟨37, true, (69797/250000)⟩, ⟨69, true, (69607/500000)⟩, ⟨67, true, (130597/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 59, [84, 83, 18], ⟨23, true, (7539/25000)⟩⟩, ⟨.polynomial 60, [43, 48, 54], ⟨14, false, (342319/500000)⟩⟩, ⟨.polynomial 21, [86, 11, 15], ⟨24, true, (442789/1000000)⟩⟩, ⟨.polynomial 22, [87, 11, 81], ⟨25, true, (2611/6250)⟩⟩, ⟨.polynomial 61, [88, 11, 79], ⟨27, true, (316597/1000000)⟩⟩, ⟨.polynomial 63, [23, 79, 9], ⟨239, true, (210329/500000)⟩⟩, ⟨.polynomial 70, [58, 27, 54], ⟨245, false, (622679/1000000)⟩⟩, ⟨.polynomial 76, [20, 83, 42], ⟨124, true, (141849/200000)⟩⟩]
def state63 : List Endpoint := [⟨124, true, (141849/200000)⟩, ⟨245, false, (622679/1000000)⟩, ⟨239, true, (210329/500000)⟩, ⟨27, true, (316597/1000000)⟩, ⟨25, true, (2611/6250)⟩, ⟨24, true, (442789/1000000)⟩, ⟨14, false, (342319/500000)⟩, ⟨23, true, (7539/25000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 26, [86, 84, 11], ⟨125, true, (513983/1000000)⟩⟩, ⟨.polynomial 28, [85, 84, 20], ⟨127, true, (379129/1000000)⟩⟩, ⟨.polynomial 29, [85, 84, 20], ⟨279, true, (393601/1000000)⟩⟩, ⟨.polynomial 72, [45, 74, 21], ⟨469, true, (82081/200000)⟩⟩, ⟨.polynomial 73, [7, 44], ⟨29, true, (128749/1000000)⟩⟩, ⟨.polynomial 78, [46, 62], ⟨278, true, (49963/200000)⟩⟩, ⟨.polynomial 31, [13], ⟨234, true, (7539/25000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [74, 33, 98, 99, 41, 7, 88], ⟨146, true, (243129/500000)⟩⟩]
def state64 : List Endpoint := [⟨146, true, (243129/500000)⟩, ⟨234, true, (7539/25000)⟩, ⟨278, true, (49963/200000)⟩, ⟨29, true, (128749/1000000)⟩, ⟨469, true, (82081/200000)⟩, ⟨279, true, (393601/1000000)⟩, ⟨127, true, (379129/1000000)⟩, ⟨125, true, (513983/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [75, 34, 99, 100, 98, 33, 32], ⟨467, true, (2753/25000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [76, 35, 100, 101, 47, 7, 86], ⟨167, true, (193893/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [74, 85, 18, 100, 17, 3, 43], ⟨237, true, (330487/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [17, 83, 49, 101, 16, 11], ⟨247, true, (15649/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [18, 84, 50, 102, 105, 73], ⟨127, false, (625739/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [19, 85, 51, 103, 8, 73, 35], ⟨279, false, (606029/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [15, 89, 99, 2, 36, 34, 84], ⟨179, true, (9637/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [76, 7, 99, 36, 44, 88, 85], ⟨569, true, (80089/250000)⟩⟩]
def state65 : List Endpoint := [⟨569, true, (80089/250000)⟩, ⟨179, true, (9637/100000)⟩, ⟨279, false, (606029/1000000)⟩, ⟨127, false, (625739/1000000)⟩, ⟨247, true, (15649/100000)⟩, ⟨237, true, (330487/1000000)⟩, ⟨167, true, (193893/1000000)⟩, ⟨467, true, (2753/25000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨569, true, (80089/250000)⟩, ⟨179, true, (9637/100000)⟩, ⟨279, false, (606029/1000000)⟩, ⟨127, false, (625739/1000000)⟩, ⟨247, true, (15649/100000)⟩, ⟨237, true, (330487/1000000)⟩, ⟨167, true, (193893/1000000)⟩, ⟨467, true, (2753/25000)⟩, ⟨146, true, (243129/500000)⟩, ⟨234, true, (7539/25000)⟩, ⟨278, true, (49963/200000)⟩, ⟨469, true, (82081/200000)⟩, ⟨279, true, (393601/1000000)⟩, ⟨125, true, (513983/1000000)⟩, ⟨239, true, (210329/500000)⟩, ⟨27, true, (316597/1000000)⟩, ⟨25, true, (2611/6250)⟩, ⟨24, true, (442789/1000000)⟩, ⟨14, false, (342319/500000)⟩, ⟨39, true, (300661/1000000)⟩, ⟨136, true, (40083/200000)⟩, ⟨369, true, (106049/500000)⟩, ⟨37, true, (69797/250000)⟩, ⟨679, true, (207601/1000000)⟩, ⟨149, true, (99219/1000000)⟩, ⟨246, true, (131687/1000000)⟩, ⟨235, true, (516183/1000000)⟩, ⟨14, true, (53391/125000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 18, 19, 20, 21, 22, 25, 26, 28, 29, 34, 36, 37, 49, 50, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [33, 11, 55, 25, 66, 27, 62], ⟨16, true, (32113/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [34, 45, 13, 5, 67, 28, 63], ⟨17, true, (60761/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [34, 2, 57, 61, 28, 16], ⟨236, true, (115707/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 1,7, false⟩, [5, 26, 58, 59, 6, 4], ⟨167, false, (418901/1000000)⟩⟩, ⟨.polynomial 35, [13, 35], ⟨346, true, (248249/1000000)⟩⟩, ⟨.polynomial 39, [68, 3, 50], ⟨14, true, (107261/250000)⟩⟩, ⟨.polynomial 40, [11, 64, 57], ⟨235, true, (516487/1000000)⟩⟩, ⟨.polynomial 64, [4, 64, 27], ⟨123, true, (204561/500000)⟩⟩]
def state66 : List Endpoint := [⟨123, true, (204561/500000)⟩, ⟨235, true, (516487/1000000)⟩, ⟨14, true, (107261/250000)⟩, ⟨346, true, (248249/1000000)⟩, ⟨167, false, (418901/1000000)⟩, ⟨236, true, (115707/1000000)⟩, ⟨17, true, (60761/250000)⟩, ⟨16, true, (32113/250000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 65, [5, 63, 29], ⟨239, true, (84161/200000)⟩⟩, ⟨.polynomial 74, [34, 66, 17], ⟨124, true, (142189/200000)⟩⟩, ⟨.polynomial 79, [68, 20, 51], ⟨258, true, (87163/200000)⟩⟩, ⟨.polynomial 43, [70, 66, 11], ⟨259, true, (126589/250000)⟩⟩, ⟨.polynomial 44, [69, 68, 18], ⟨127, true, (379893/1000000)⟩⟩, ⟨.polynomial 45, [61, 20, 55], ⟨456, true, (7403/25000)⟩⟩, ⟨.polynomial 67, [7, 69, 5, 73, 46], ⟨236, true, (115763/1000000)⟩⟩, ⟨.polynomial 49, [81, 69, 9, 7, 49], ⟨13, true, (245297/1000000)⟩⟩]
def state67 : List Endpoint := [⟨13, true, (245297/1000000)⟩, ⟨236, true, (115763/1000000)⟩, ⟨456, true, (7403/25000)⟩, ⟨127, true, (379893/1000000)⟩, ⟨259, true, (126589/250000)⟩, ⟨258, true, (87163/200000)⟩, ⟨124, true, (142189/200000)⟩, ⟨239, true, (84161/200000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 9, [82, 40, 78, 6, 34], ⟨129, true, (110051/1000000)⟩⟩, ⟨.polynomial 75, [74, 24, 73, 25, 13], ⟨246, true, (132401/1000000)⟩⟩, ⟨.polynomial 10, [78, 61, 1, 64, 50], ⟨149, true, (49653/500000)⟩⟩, ⟨.polynomial 14, [76, 41, 75, 3, 6, 83, 59], ⟨167, true, (9703/50000)⟩⟩, ⟨.polynomial 15, [76, 39, 32, 84, 75, 42, 60], ⟨679, true, (104441/500000)⟩⟩, ⟨.polynomial 17, [30, 20, 75, 86, 11, 85, 56], ⟨46, true, (218677/1000000)⟩⟩, ⟨.polynomial 51, [15, 21, 74, 87, 35, 86, 57], ⟨56, true, (232753/1000000)⟩⟩, ⟨.polynomial 52, [73, 88, 10, 87, 28, 22, 58], ⟨67, true, (130957/1000000)⟩⟩]
def state68 : List Endpoint := [⟨67, true, (130957/1000000)⟩, ⟨56, true, (232753/1000000)⟩, ⟨46, true, (218677/1000000)⟩, ⟨679, true, (104441/500000)⟩, ⟨167, true, (9703/50000)⟩, ⟨149, true, (49653/500000)⟩, ⟨246, true, (132401/1000000)⟩, ⟨129, true, (110051/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 53, [5, 89, 7, 2, 84, 23, 58], ⟨69, true, (1397/10000)⟩⟩, ⟨.polynomial 77, [89, 13, 0, 18, 44, 84, 63], ⟨369, true, (213341/1000000)⟩⟩, ⟨.polynomial 20, [16, 90, 20, 11, 92, 21, 65], ⟨136, true, (12579/62500)⟩⟩, ⟨.polynomial 57, [43, 72, 85, 21, 42, 76, 61], ⟨57, true, (134461/1000000)⟩⟩, ⟨.polynomial 80, [45, 71, 22, 16, 56, 57, 62], ⟨59, true, (44821/200000)⟩⟩, ⟨.polynomial 58, [46, 30, 23, 41, 95, 73, 63], ⟨79, true, (251219/1000000)⟩⟩, ⟨.polynomial 59, [95, 94, 15], ⟨23, true, (301763/1000000)⟩⟩, ⟨.polynomial 59, [71, 95, 16], ⟨26, false, (56161/250000)⟩⟩]
def state69 : List Endpoint := [⟨26, false, (56161/250000)⟩, ⟨23, true, (301763/1000000)⟩, ⟨79, true, (251219/1000000)⟩, ⟨59, true, (44821/200000)⟩, ⟨57, true, (134461/1000000)⟩, ⟨136, true, (12579/62500)⟩, ⟨369, true, (213341/1000000)⟩, ⟨69, true, (1397/10000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨26, false, (56161/250000)⟩, ⟨23, true, (301763/1000000)⟩, ⟨79, true, (251219/1000000)⟩, ⟨59, true, (44821/200000)⟩, ⟨57, true, (134461/1000000)⟩, ⟨136, true, (12579/62500)⟩, ⟨369, true, (213341/1000000)⟩, ⟨67, true, (130957/1000000)⟩, ⟨56, true, (232753/1000000)⟩, ⟨46, true, (218677/1000000)⟩, ⟨679, true, (104441/500000)⟩, ⟨167, true, (9703/50000)⟩, ⟨149, true, (49653/500000)⟩, ⟨246, true, (132401/1000000)⟩, ⟨13, true, (245297/1000000)⟩, ⟨236, true, (115763/1000000)⟩, ⟨456, true, (7403/25000)⟩, ⟨259, true, (126589/250000)⟩, ⟨258, true, (87163/200000)⟩, ⟨235, true, (516487/1000000)⟩, ⟨14, true, (107261/250000)⟩, ⟨17, true, (60761/250000)⟩, ⟨467, true, (2753/25000)⟩, ⟨146, true, (243129/500000)⟩, ⟨234, true, (7539/25000)⟩, ⟨24, true, (442789/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 25, 26, 30, 39, 40, 41, 49, 60, 62, 63, 64, 65, 66, 68, 69, 72, 75, 76, 77, 78, 79, 80, 81, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 60, [25, 26, 31], ⟨14, false, (341353/500000)⟩⟩, ⟨.polynomial 21, [56, 10, 14], ⟨24, true, (222039/500000)⟩⟩, ⟨.polynomial 22, [57, 10, 51], ⟨25, true, (418753/1000000)⟩⟩, ⟨.polynomial 61, [58, 10, 49], ⟨27, true, (316957/1000000)⟩⟩, ⟨.polynomial 62, [57, 6, 40], ⟨49, true, (437219/1000000)⟩⟩, ⟨.polynomial 81, [29, 32, 48], ⟨248, true, (3639/25000)⟩⟩, ⟨.polynomial 63, [21, 51, 12], ⟨239, true, (52763/125000)⟩⟩, ⟨.polynomial 76, [20, 54, 30], ⟨124, true, (711659/1000000)⟩⟩]
def state70 : List Endpoint := [⟨124, true, (711659/1000000)⟩, ⟨239, true, (52763/125000)⟩, ⟨248, true, (3639/25000)⟩, ⟨49, true, (437219/1000000)⟩, ⟨27, true, (316957/1000000)⟩, ⟨25, true, (418753/1000000)⟩, ⟨24, true, (222039/500000)⟩, ⟨14, false, (341353/500000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 28, [55, 54, 19], ⟨127, true, (19003/50000)⟩⟩, ⟨.polynomial 29, [55, 54, 19], ⟨279, true, (197441/500000)⟩⟩, ⟨.polynomial 72, [32, 46, 20], ⟨469, true, (206001/500000)⟩⟩, ⟨.polynomial 31, [12], ⟨234, true, (301763/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [46, 27, 66, 67, 32, 4, 56], ⟨146, true, (487289/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [46, 53, 17, 66, 14, 1, 32], ⟨237, true, (20669/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [13, 51, 35, 67, 12, 6], ⟨247, true, (157437/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [47, 57, 63, 1, 9, 58, 54], ⟨478, true, (99491/1000000)⟩⟩]
def state71 : List Endpoint := [⟨478, true, (99491/1000000)⟩, ⟨247, true, (157437/1000000)⟩, ⟨237, true, (20669/62500)⟩, ⟨146, true, (487289/1000000)⟩, ⟨234, true, (301763/1000000)⟩, ⟨469, true, (206001/500000)⟩, ⟨279, true, (197441/500000)⟩, ⟨127, true, (19003/50000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [47, 3, 63, 29, 33, 54, 51], ⟨569, true, (161403/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [48, 54, 8, 2, 34, 55, 52], ⟨579, true, (68429/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [48, 7, 63, 31, 74, 38, 70], ⟨16, true, (25731/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [49, 55, 9, 4, 75, 39, 71], ⟨17, true, (61099/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [49, 3, 65, 69, 39, 13], ⟨236, true, (115923/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [50, 4, 66, 70, 52, 62, 33], ⟨146, false, (158117/250000)⟩⟩]
def state72 : List Endpoint := [⟨146, false, (158117/250000)⟩, ⟨236, true, (115923/1000000)⟩, ⟨17, true, (61099/250000)⟩, ⟨16, true, (25731/200000)⟩, ⟨579, true, (68429/500000)⟩, ⟨569, true, (161403/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-301763/1000000),[])]
def factor1 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-418753/1000000),[])]
def factor2 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-245297/1000000),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-437219/1000000),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[0]), ((-107261/250000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-44821/200000),[])]
def factor7 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-301763/1000000),[])]
def factor10 : Polynomial := [(1,[2]), (-1,[1]), ((-516487/1000000),[])]
def factor11 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-87163/200000),[])]
def factor12 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor13 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-126589/250000),[])]
def factor14 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6]), ((56161/250000),[])]
def factor17 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-115923/1000000),[])]
def factor18 : Polynomial := [(-1,[2, 7]), (1,[1, 7]), ((247407/1000000),[])]
def factor19 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((17597/25000),[]), (1,[3, 6])]
def factor20 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-161403/500000),[])]
def factor21 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-25731/200000),[])]
def factor22 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-12579/62500),[])]
def factor23 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-316957/1000000),[])]
def factor24 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-20669/62500),[])]
def factor25 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-99491/1000000),[])]
def factor26 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-68429/500000),[])]
def factor27 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-61099/250000),[])]
def factor28 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6]), ((158117/250000),[])]
def factor34 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor35 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
theorem coordinateFactors_hold (_p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state72, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (301763/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((301763/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨25, true, (418753/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((418753/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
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
  · have he := hb (⟨13, true, (245297/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((245297/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (437219/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((437219/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (107261/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((107261/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (44821/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((44821/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (301763/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((301763/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (516487/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((516487/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨258, true, (87163/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((87163/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (126589/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((126589/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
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
  · have he := hb (⟨26, false, (56161/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,6)) ≤ (((56161/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (115923/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((115923/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, false, (247407/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,3,6)) ≤ (((247407/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨456, true, (7403/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((7403/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (161403/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((161403/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (25731/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((25731/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (12579/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((12579/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨27, true, (316957/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((316957/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (20669/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((20669/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (99491/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((99491/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (68429/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((68429/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (61099/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((61099/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, false, (158117/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,6)) ≤ (((158117/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((406381/1000000),(447451/1000000)), ((48871/250000),(250781/1000000)), ((785807/1000000),(874313/1000000)), ((91889/200000),(417409/500000)), ((741893/1000000),(220/251)), ((414899/500000),(863439/1000000)), ((72121/250000),(332789/1000000)), ((170769/1000000),(99389/500000)), ((115333/200000),(783001/1000000)), ((52741/100000),(773753/1000000)), ((862951/1000000),1), ((136561/1000000),(55361/100000)), ((48871/250000),(66017/200000)), ((486931/500000),1)]

def box0 : Box := [((200377/500000),(31657/55000)), ((48871/250000),(17611/50000)), ((32389/50000),(220/251)), ((23343/55000),(220/251)), ((116953/250000),(220/251)), ((136123/200000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((168179/200000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(200377/500000)⟩, ⟨0,1,false,(17611/50000)⟩, ⟨0,2,true,(32389/50000)⟩, ⟨1,4,true,(116953/250000)⟩, ⟨2,1,true,(48871/250000)⟩, ⟨2,5,true,(664793/1000000)⟩, ⟨3,5,true,(136123/200000)⟩, ⟨4,13,true,(168179/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((200377/500000),(447451/1000000)), ((48871/250000),(17611/50000)), ((711971/1000000),(220/251)), ((44311/100000),(220/251)), ((124371/250000),(220/251)), ((414899/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((136561/1000000),(31657/55000)), ((48871/250000),(125629/250000)), ((168179/200000),1)]
def cutGroup1 : List Cut := [⟨5,0,false,(447451/1000000)⟩, ⟨5,5,true,(414899/500000)⟩, ⟨6,4,true,(124371/250000)⟩, ⟨6,12,false,(125629/250000)⟩, ⟨7,12,true,(48871/250000)⟩, ⟨8,11,true,(136561/1000000)⟩, ⟨9,3,true,(44311/100000)⟩, ⟨10,2,true,(711971/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((200377/500000),(447451/1000000)), ((48871/250000),(17611/50000)), ((711971/1000000),(874313/1000000)), ((91889/200000),(220/251)), ((8773/12500),(220/251)), ((414899/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((862951/1000000),1), ((136561/1000000),(31657/55000)), ((48871/250000),(370139/1000000)), ((214819/250000),1)]
def cutGroup2 : List Cut := [⟨11,10,true,(33627/50000)⟩, ⟨12,12,false,(222447/500000)⟩, ⟨12,13,true,(214819/250000)⟩, ⟨13,4,true,(8773/12500)⟩, ⟨13,12,false,(370139/1000000)⟩, ⟨14,2,false,(874313/1000000)⟩, ⟨14,3,true,(91889/200000)⟩, ⟨14,10,true,(862951/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((200377/500000),(447451/1000000)), ((48871/250000),(17611/50000)), ((711971/1000000),(874313/1000000)), ((91889/200000),(220/251)), ((741893/1000000),(220/251)), ((414899/500000),(863439/1000000)), ((31/251),(32169/40000)), ((170769/1000000),(343859/500000)), ((31/251),(220/251)), ((31/251),(220/251)), ((862951/1000000),1), ((136561/1000000),(55361/100000)), ((48871/250000),(66017/200000)), ((486931/500000),1)]
def cutGroup3 : List Cut := [⟨14,11,false,(55361/100000)⟩, ⟨15,4,true,(741893/1000000)⟩, ⟨15,5,false,(863439/1000000)⟩, ⟨15,12,false,(66017/200000)⟩, ⟨15,13,true,(486931/500000)⟩, ⟨16,6,false,(32169/40000)⟩, ⟨17,7,true,(170769/1000000)⟩, ⟨18,7,false,(343859/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((200377/500000),(447451/1000000)), ((48871/250000),(17611/50000)), ((711971/1000000),(874313/1000000)), ((91889/200000),(216813/250000)), ((741893/1000000),(220/251)), ((414899/500000),(863439/1000000)), ((278061/1000000),(234149/500000)), ((170769/1000000),(4483/12500)), ((370631/1000000),(220/251)), ((7612/15625),(220/251)), ((862951/1000000),1), ((136561/1000000),(55361/100000)), ((48871/250000),(66017/200000)), ((486931/500000),1)]
def cutGroup4 : List Cut := [⟨19,3,false,(216813/250000)⟩, ⟨19,6,false,(36877/62500)⟩, ⟨20,7,false,(52599/100000)⟩, ⟨21,6,true,(278061/1000000)⟩, ⟨22,6,false,(234149/500000)⟩, ⟨22,7,false,(4483/12500)⟩, ⟨23,8,true,(370631/1000000)⟩, ⟨24,9,true,(7612/15625)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((406381/1000000),(447451/1000000)), ((48871/250000),(17611/50000)), ((785807/1000000),(874313/1000000)), ((91889/200000),(216813/250000)), ((741893/1000000),(220/251)), ((414899/500000),(863439/1000000)), ((278061/1000000),(332789/1000000)), ((170769/1000000),(99389/500000)), ((132053/250000),(434443/500000)), ((7612/15625),(773753/1000000)), ((862951/1000000),1), ((136561/1000000),(55361/100000)), ((48871/250000),(66017/200000)), ((486931/500000),1)]
def cutGroup5 : List Cut := [⟨25,8,false,(434443/500000)⟩, ⟨26,9,false,(799037/1000000)⟩, ⟨27,8,true,(132053/250000)⟩, ⟨28,9,false,(773753/1000000)⟩, ⟨29,0,true,(406381/1000000)⟩, ⟨29,2,true,(785807/1000000)⟩, ⟨29,6,false,(332789/1000000)⟩, ⟨29,7,false,(99389/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨30,1,false,(58479/200000)⟩, ⟨31,1,false,(250781/1000000)⟩, ⟨31,6,true,(72121/250000)⟩, ⟨32,8,false,(783001/1000000)⟩, ⟨33,3,false,(417409/500000)⟩, ⟨34,9,true,(52741/100000)⟩, ⟨35,8,true,(115333/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state72, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state72, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor36.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor36 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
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
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  exact coordinate_false p hs hstate72

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rpmmpp
