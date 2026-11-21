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
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rpmmpp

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

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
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
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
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
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨2,0,3,5,6⟩
def clause : Clause := [[(-1,[23, 256]), (1,[25, 236]), (-1,[26, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨4,0,2,3,1⟩
def clause : Clause := [[(-1,[24, 134]), (1,[34, 124]), (-1,[14, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨4,3,1,6,7⟩
def clause : Clause := [[(-1,[134, 467]), (-1,[346, 147]), (1,[347, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 0 1 2 4 5 9
def clause : Clause := [[(-1,[245, 19]), (1,[459, 12]), (-1,[259, 14]), (1,[249, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 0 6 2 3 5 1
def clause : Clause := [[(-1,[235, 16]), (-1,[135, 26]), (-1,[125, 36]), (1,[123, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 0 6 2 3 1 7
def clause : Clause := [[(1,[123, 67]), (-1,[137, 26]), (-1,[127, 36]), (-1,[237, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 2 4 0 3 1 9
def clause : Clause := [[(-1,[13, 249]), (-1,[139, 24]), (-1,[19, 234]), (1,[39, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(-1,[36, 249]), (1,[369, 24]), (-1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 2 9 4 5 1 6
def clause : Clause := [[(-1,[145, 269]), (1,[156, 249]), (-1,[146, 259]), (-1,[456, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,2,3,6)
def clause : Clause := [[(1,[23]), (-1,[36]), (-1,[26]), (-1,[236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,2,4,1)
def clause : Clause := [[(-1,[24]), (-1,[14]), (1,[12]), (1,[124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [[(-1,[26]), (-1,[67]), (1,[27]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨2,3,5,6,9⟩
def clause : Clause := [[(-1,[235, 269]), (1,[236, 259]), (-1,[239, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 0 9 2 3 4 1
def clause : Clause := [[(-1,[234, 19]), (-1,[134, 29]), (1,[124, 39]), (-1,[123, 49])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 4 1 0 2 3 9
def clause : Clause := [[(-1,[23, 149]), (-1,[239, 14]), (1,[39, 124]), (-1,[29, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (2,4,5,9)
def clause : Clause := [[(-1,[245]), (-1,[259]), (1,[249]), (1,[459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(1,[246, 279]), (-1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨2,3,6,7,9⟩
def clause : Clause := [[(1,[236, 279]), (-1,[237, 269]), (-1,[239, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.supportPent (2,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 5 9 0 2 4 1
def clause : Clause := [[(-1,[24, 159]), (1,[124, 59]), (-1,[14, 259]), (1,[12, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (2,3,4,8)
def clause : Clause := [[(-1,[234]), (1,[248]), (1,[238]), (-1,[348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    signed_clause hs C36.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C37.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 9) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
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

def steps6 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [32, 45, 16, 5, 70, 21, 66], ⟨17, true, (20821/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [32, 3, 58, 62, 20, 63], ⟨246, true, (30987/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [33, 4, 59, 63, 35, 52, 28], ⟨146, false, (79083/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,6, false⟩, [33, 49, 55, 4, 71, 28, 3], ⟨67, true, (25959/250000)⟩⟩, ⟨.polynomial 35, [19, 33], ⟨346, true, (229677/1000000)⟩⟩, ⟨.polynomial 36, [63, 14], ⟨124, true, (699409/1000000)⟩⟩, ⟨.polynomial 37, [64, 15], ⟨249, true, (699409/1000000)⟩⟩, ⟨.polynomial 38, [76, 32, 5], ⟨24, true, (194979/500000)⟩⟩]
def state6 : List Endpoint := [⟨24, true, (194979/500000)⟩, ⟨249, true, (699409/1000000)⟩, ⟨124, true, (699409/1000000)⟩, ⟨346, true, (229677/1000000)⟩, ⟨67, true, (25959/250000)⟩, ⟨146, false, (79083/125000)⟩, ⟨246, true, (30987/250000)⟩, ⟨17, true, (20821/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 39, [77, 19, 69], ⟨25, true, (349371/1000000)⟩⟩, ⟨.polynomial 40, [78, 5, 67], ⟨27, true, (72459/250000)⟩⟩, ⟨.polynomial 41, [77, 9, 56], ⟨14, true, (44071/125000)⟩⟩, ⟨.polynomial 42, [17, 71, 64], ⟨235, true, (471259/1000000)⟩⟩, ⟨.polynomial 43, [17, 72, 61], ⟨245, true, (319411/1000000)⟩⟩, ⟨.polynomial 44, [74, 72, 21], ⟨125, true, (6432/15625)⟩⟩, ⟨.polynomial 45, [75, 71, 16], ⟨259, true, (25679/62500)⟩⟩, ⟨.polynomial 46, [74, 73, 22], ⟨127, true, (65843/200000)⟩⟩]
def state7 : List Endpoint := [⟨127, true, (65843/200000)⟩, ⟨259, true, (25679/62500)⟩, ⟨125, true, (6432/15625)⟩, ⟨245, true, (319411/1000000)⟩, ⟨235, true, (471259/1000000)⟩, ⟨14, true, (44071/125000)⟩, ⟨27, true, (72459/250000)⟩, ⟨25, true, (349371/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 47, [65, 25, 59], ⟨456, true, (285559/1000000)⟩⟩, ⟨.polynomial 48, [88, 78, 86, 5, 56], ⟨236, true, (101121/1000000)⟩⟩, ⟨.polynomial 6, [5, 75, 11, 79, 49], ⟨246, true, (15729/125000)⟩⟩, ⟨.polynomial 49, [11, 75, 8, 34, 52], ⟨34, true, (301053/1000000)⟩⟩, ⟨.polynomial 7, [12, 66, 87, 14, 57], ⟨247, true, (26909/200000)⟩⟩, ⟨.polynomial 50, [77, 30, 16, 67, 18], ⟨347, true, (2011/20000)⟩⟩, ⟨.polynomial 51, [92, 78, 11, 42, 55], ⟨13, true, (35529/200000)⟩⟩, ⟨.polynomial 9, [93, 49, 89, 17, 60], ⟨129, true, (98451/1000000)⟩⟩]
def state8 : List Endpoint := [⟨129, true, (98451/1000000)⟩, ⟨13, true, (35529/200000)⟩, ⟨347, true, (2011/20000)⟩, ⟨247, true, (26909/200000)⟩, ⟨34, true, (301053/1000000)⟩, ⟨246, true, (15729/125000)⟩, ⟨236, true, (101121/1000000)⟩, ⟨456, true, (285559/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 10, [17, 68, 0, 71, 55], ⟨149, true, (49271/500000)⟩⟩, ⟨.polynomial 11, [0, 96, 1, 5, 18, 2, 58], ⟨39, true, (25867/125000)⟩⟩, ⟨.polynomial 14, [85, 50, 84, 3, 10, 94, 67], ⟨167, true, (73709/500000)⟩⟩, ⟨.polynomial 15, [85, 1, 43, 95, 84, 51, 68], ⟨679, true, (15029/100000)⟩⟩, ⟨.polynomial 52, [15, 94, 13, 17, 41, 40, 60], ⟨15, true, (64211/500000)⟩⟩, ⟨.polynomial 17, [44, 29, 85, 98, 23, 97, 64], ⟨46, true, (41381/200000)⟩⟩, ⟨.polynomial 53, [18, 30, 84, 99, 16, 98, 65], ⟨56, true, (199809/1000000)⟩⟩, ⟨.polynomial 54, [83, 100, 15, 99, 37, 31, 66], ⟨67, true, (109129/1000000)⟩⟩]
def state9 : List Endpoint := [⟨67, true, (109129/1000000)⟩, ⟨56, true, (199809/1000000)⟩, ⟨46, true, (41381/200000)⟩, ⟨15, true, (64211/500000)⟩, ⟨679, true, (15029/100000)⟩, ⟨167, true, (73709/500000)⟩, ⟨39, true, (25867/125000)⟩, ⟨149, true, (49271/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨67, true, (109129/1000000)⟩, ⟨56, true, (199809/1000000)⟩, ⟨46, true, (41381/200000)⟩, ⟨15, true, (64211/500000)⟩, ⟨679, true, (15029/100000)⟩, ⟨167, true, (73709/500000)⟩, ⟨149, true, (49271/500000)⟩, ⟨129, true, (98451/1000000)⟩, ⟨13, true, (35529/200000)⟩, ⟨347, true, (2011/20000)⟩, ⟨247, true, (26909/200000)⟩, ⟨246, true, (15729/125000)⟩, ⟨236, true, (101121/1000000)⟩, ⟨456, true, (285559/1000000)⟩, ⟨259, true, (25679/62500)⟩, ⟨235, true, (471259/1000000)⟩, ⟨14, true, (44071/125000)⟩, ⟨27, true, (72459/250000)⟩, ⟨25, true, (349371/1000000)⟩, ⟨24, true, (194979/500000)⟩, ⟨249, true, (699409/1000000)⟩, ⟨124, true, (699409/1000000)⟩, ⟨346, true, (229677/1000000)⟩, ⟨17, true, (20821/125000)⟩, ⟨16, true, (114837/1000000)⟩, ⟨179, true, (47101/500000)⟩, ⟨146, true, (102641/250000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨279, true, (156653/500000)⟩, ⟨123, true, (329679/1000000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨139, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 17, 20, 21, 22, 23, 24, 25, 26, 27, 31, 32, 36, 42, 44, 45, 46, 47, 48, 52, 61, 63, 64, 65, 66, 67, 68, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 96, 98, 99, 100, 101, 102] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 55, [6, 67, 7, 2, 20, 24, 36], ⟨69, true, (125331/1000000)⟩⟩, ⟨.polynomial 18, [31, 24, 58, 18, 33, 66, 37], ⟨37, true, (114173/500000)⟩⟩, ⟨.polynomial 56, [10, 22, 54, 21, 66, 32, 38], ⟨39, true, (212733/1000000)⟩⟩, ⟨.polynomial 57, [69, 23, 2, 33, 0, 14, 44], ⟨369, true, (9187/50000)⟩⟩, ⟨.polynomial 58, [55, 62, 30, 18, 17, 11, 39], ⟨156, true, (118817/500000)⟩⟩, ⟨.polynomial 20, [26, 71, 21, 17, 73, 27, 46], ⟨136, true, (88447/500000)⟩⟩, ⟨.polynomial 59, [24, 53, 67, 22, 23, 57, 42], ⟨57, true, (115319/1000000)⟩⟩, ⟨.polynomial 60, [26, 32, 23, 38, 75, 53, 43], ⟨79, true, (35561/200000)⟩⟩]
def state10 : List Endpoint := [⟨79, true, (35561/200000)⟩, ⟨57, true, (115319/1000000)⟩, ⟨136, true, (88447/500000)⟩, ⟨156, true, (118817/500000)⟩, ⟨369, true, (9187/50000)⟩, ⟨39, true, (212733/1000000)⟩, ⟨37, true, (114173/500000)⟩, ⟨69, true, (125331/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 61, [75, 74, 20], ⟨23, true, (287121/1000000)⟩⟩, ⟨.polynomial 62, [28, 36, 45], ⟨14, false, (735537/1000000)⟩⟩, ⟨.polynomial 21, [77, 12, 21], ⟨24, true, (425737/1000000)⟩⟩, ⟨.polynomial 22, [78, 12, 73], ⟨25, true, (385809/1000000)⟩⟩, ⟨.polynomial 63, [79, 12, 71], ⟨27, true, (295129/1000000)⟩⟩, ⟨.polynomial 64, [78, 5, 59], ⟨49, true, (72761/200000)⟩⟩, ⟨.polynomial 65, [26, 72, 10], ⟨239, true, (377861/1000000)⟩⟩, ⟨.polynomial 25, [25, 76, 65], ⟨245, true, (64109/200000)⟩⟩]
def state11 : List Endpoint := [⟨245, true, (64109/200000)⟩, ⟨239, true, (377861/1000000)⟩, ⟨49, true, (72761/200000)⟩, ⟨27, true, (295129/1000000)⟩, ⟨25, true, (385809/1000000)⟩, ⟨24, true, (425737/1000000)⟩, ⟨14, false, (735537/1000000)⟩, ⟨23, true, (287121/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 26, [78, 76, 11], ⟨125, true, (211817/500000)⟩⟩, ⟨.polynomial 28, [77, 76, 22], ⟨127, true, (166709/500000)⟩⟩, ⟨.polynomial 29, [77, 76, 22], ⟨279, true, (33629/100000)⟩⟩, ⟨.polynomial 31, [10], ⟨234, true, (287121/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [62, 32, 86, 87, 7, 18], ⟨67, true, (56163/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [63, 33, 87, 88, 37, 42, 78], ⟨146, true, (44241/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [64, 34, 88, 89, 87, 32, 31], ⟨467, true, (51767/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [65, 35, 89, 90, 26, 6, 78], ⟨156, true, (255283/1000000)⟩⟩]
def state12 : List Endpoint := [⟨156, true, (255283/1000000)⟩, ⟨467, true, (51767/500000)⟩, ⟨146, true, (44241/100000)⟩, ⟨67, true, (56163/500000)⟩, ⟨234, true, (287121/1000000)⟩, ⟨279, true, (33629/100000)⟩, ⟨127, true, (166709/500000)⟩, ⟨125, true, (211817/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [66, 36, 90, 91, 47, 6, 77], ⟨167, true, (161753/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [65, 75, 18, 90, 16, 5, 40], ⟨237, true, (311939/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [16, 73, 49, 91, 15, 47], ⟨247, true, (142261/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [64, 77, 88, 0, 34, 33, 72], ⟨179, true, (94481/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [64, 6, 88, 39, 48, 34], ⟨469, true, (367173/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [65, 7, 89, 40, 43, 77, 74], ⟨569, true, (253441/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [65, 1, 88, 41, 98, 46, 94], ⟨16, true, (120541/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [66, 77, 12, 4, 99, 47, 95], ⟨17, true, (19259/100000)⟩⟩]
def state13 : List Endpoint := [⟨17, true, (19259/100000)⟩, ⟨16, true, (120541/1000000)⟩, ⟨569, true, (253441/1000000)⟩, ⟨469, true, (367173/1000000)⟩, ⟨179, true, (94481/1000000)⟩, ⟨247, true, (142261/1000000)⟩, ⟨237, true, (311939/1000000)⟩, ⟨167, true, (161753/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨17, true, (19259/100000)⟩, ⟨16, true, (120541/1000000)⟩, ⟨569, true, (253441/1000000)⟩, ⟨179, true, (94481/1000000)⟩, ⟨247, true, (142261/1000000)⟩, ⟨237, true, (311939/1000000)⟩, ⟨167, true, (161753/1000000)⟩, ⟨156, true, (255283/1000000)⟩, ⟨467, true, (51767/500000)⟩, ⟨146, true, (44241/100000)⟩, ⟨67, true, (56163/500000)⟩, ⟨234, true, (287121/1000000)⟩, ⟨279, true, (33629/100000)⟩, ⟨245, true, (64109/200000)⟩, ⟨239, true, (377861/1000000)⟩, ⟨49, true, (72761/200000)⟩, ⟨25, true, (385809/1000000)⟩, ⟨14, false, (735537/1000000)⟩, ⟨136, true, (88447/500000)⟩, ⟨369, true, (9187/50000)⟩, ⟨37, true, (114173/500000)⟩, ⟨46, true, (41381/200000)⟩, ⟨149, true, (49271/500000)⟩, ⟨129, true, (98451/1000000)⟩, ⟨235, true, (471259/1000000)⟩, ⟨249, true, (699409/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 20, 22, 26, 28, 30, 34, 38, 39, 47, 52, 59, 60, 61, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [30, 2, 52, 56, 24, 14], ⟨236, true, (104873/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [31, 3, 53, 57, 14, 26], ⟨246, true, (31493/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [32, 4, 54, 58, 34, 48, 24], ⟨146, false, (316281/500000)⟩⟩, ⟨.polynomial 35, [14, 32], ⟨346, true, (118181/500000)⟩⟩, ⟨.polynomial 36, [57, 12], ⟨124, true, (87923/125000)⟩⟩, ⟨.polynomial 37, [58, 13], ⟨249, true, (87923/125000)⟩⟩, ⟨.polynomial 0, [67, 66, 5], ⟨23, true, (290873/1000000)⟩⟩, ⟨.polynomial 38, [68, 28, 5], ⟨24, true, (425877/1000000)⟩⟩]
def state14 : List Endpoint := [⟨24, true, (425877/1000000)⟩, ⟨23, true, (290873/1000000)⟩, ⟨249, true, (87923/125000)⟩, ⟨124, true, (87923/125000)⟩, ⟨346, true, (118181/500000)⟩, ⟨146, false, (316281/500000)⟩, ⟨246, true, (31493/250000)⟩, ⟨236, true, (104873/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 40, [69, 18, 61], ⟨27, true, (149163/500000)⟩⟩, ⟨.polynomial 41, [68, 9, 51], ⟨14, true, (37859/100000)⟩⟩, ⟨.polynomial 42, [15, 65, 58], ⟨235, true, (497939/1000000)⟩⟩, ⟨.polynomial 66, [10, 65, 29], ⟨123, true, (374767/1000000)⟩⟩, ⟨.polynomial 67, [11, 64, 31], ⟨239, true, (381613/1000000)⟩⟩, ⟨.polynomial 43, [17, 68, 58], ⟨245, true, (328261/1000000)⟩⟩, ⟨.polynomial 44, [70, 68, 21], ⟨125, true, (441283/1000000)⟩⟩, ⟨.polynomial 45, [71, 67, 17], ⟨259, true, (439441/1000000)⟩⟩]
def state15 : List Endpoint := [⟨259, true, (439441/1000000)⟩, ⟨125, true, (441283/1000000)⟩, ⟨245, true, (328261/1000000)⟩, ⟨239, true, (381613/1000000)⟩, ⟨123, true, (374767/1000000)⟩, ⟨235, true, (497939/1000000)⟩, ⟨14, true, (37859/100000)⟩, ⟨27, true, (149163/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 46, [70, 69, 22], ⟨127, true, (347753/1000000)⟩⟩, ⟨.polynomial 47, [62, 25, 56], ⟨456, true, (144767/500000)⟩⟩, ⟨.polynomial 68, [10, 41, 80, 12, 50], ⟨29, true, (30617/250000)⟩⟩, ⟨.polynomial 69, [8, 71, 6, 75, 49], ⟨236, true, (108631/1000000)⟩⟩, ⟨.polynomial 6, [6, 72, 14, 76, 50], ⟨246, true, (15927/125000)⟩⟩, ⟨.polynomial 49, [13, 72, 11, 32, 53], ⟨34, true, (330237/1000000)⟩⟩, ⟨.polynomial 7, [14, 64, 81, 17, 39], ⟨247, true, (142781/1000000)⟩⟩, ⟨.polynomial 50, [74, 31, 19, 65, 20], ⟨347, true, (13027/125000)⟩⟩]
def state16 : List Endpoint := [⟨347, true, (13027/125000)⟩, ⟨247, true, (142781/1000000)⟩, ⟨34, true, (330237/1000000)⟩, ⟨246, true, (15927/125000)⟩, ⟨236, true, (108631/1000000)⟩, ⟨29, true, (30617/250000)⟩, ⟨456, true, (144767/500000)⟩, ⟨127, true, (347753/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 51, [86, 75, 14, 12, 56], ⟨13, true, (51727/250000)⟩⟩, ⟨.polynomial 9, [87, 47, 83, 20, 42], ⟨129, true, (50697/500000)⟩⟩, ⟨.polynomial 10, [20, 66, 0, 69, 56], ⟨149, true, (24849/250000)⟩⟩, ⟨.polynomial 11, [0, 20, 1, 5, 21, 2, 59], ⟨39, true, (23723/100000)⟩⟩, ⟨.polynomial 14, [82, 48, 81, 3, 11, 88, 65], ⟨167, true, (168017/1000000)⟩⟩, ⟨.polynomial 15, [82, 1, 41, 89, 81, 49, 66], ⟨679, true, (172063/1000000)⟩⟩, ⟨.polynomial 52, [16, 88, 14, 20, 57, 56, 61], ⟨15, true, (153903/1000000)⟩⟩, ⟨.polynomial 17, [42, 32, 82, 92, 26, 91, 64], ⟨46, true, (1321/6250)⟩⟩]
def state17 : List Endpoint := [⟨46, true, (1321/6250)⟩, ⟨15, true, (153903/1000000)⟩, ⟨679, true, (172063/1000000)⟩, ⟨167, true, (168017/1000000)⟩, ⟨39, true, (23723/100000)⟩, ⟨149, true, (24849/250000)⟩, ⟨129, true, (50697/500000)⟩, ⟨13, true, (51727/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 53, [21, 33, 81, 93, 17, 92, 65], ⟨56, true, (212931/1000000)⟩⟩, ⟨.polynomial 54, [80, 94, 16, 93, 38, 34, 66], ⟨67, true, (119079/1000000)⟩⟩, ⟨.polynomial 55, [7, 95, 8, 2, 28, 35, 66], ⟨69, true, (13173/100000)⟩⟩, ⟨.polynomial 18, [46, 35, 86, 26, 23, 94, 67], ⟨37, true, (247309/1000000)⟩⟩, ⟨.polynomial 70, [47, 94, 87, 17, 24, 51, 68], ⟨39, true, (6133/25000)⟩⟩, ⟨.polynomial 57, [97, 31, 2, 48, 0, 16, 73], ⟨369, true, (4873/25000)⟩⟩, ⟨.polynomial 58, [84, 90, 47, 22, 20, 12, 69], ⟨156, true, (53681/200000)⟩⟩, ⟨.polynomial 20, [34, 99, 29, 19, 101, 35, 75], ⟨136, true, (37253/200000)⟩⟩]
def state18 : List Endpoint := [⟨136, true, (37253/200000)⟩, ⟨156, true, (53681/200000)⟩, ⟨369, true, (4873/25000)⟩, ⟨39, true, (6133/25000)⟩, ⟨37, true, (247309/1000000)⟩, ⟨69, true, (13173/100000)⟩, ⟨67, true, (119079/1000000)⟩, ⟨56, true, (212931/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨136, true, (37253/200000)⟩, ⟨156, true, (53681/200000)⟩, ⟨369, true, (4873/25000)⟩, ⟨37, true, (247309/1000000)⟩, ⟨67, true, (119079/1000000)⟩, ⟨56, true, (212931/1000000)⟩, ⟨46, true, (1321/6250)⟩, ⟨15, true, (153903/1000000)⟩, ⟨679, true, (172063/1000000)⟩, ⟨167, true, (168017/1000000)⟩, ⟨149, true, (24849/250000)⟩, ⟨129, true, (50697/500000)⟩, ⟨347, true, (13027/125000)⟩, ⟨247, true, (142781/1000000)⟩, ⟨246, true, (15927/125000)⟩, ⟨236, true, (108631/1000000)⟩, ⟨29, true, (30617/250000)⟩, ⟨259, true, (439441/1000000)⟩, ⟨239, true, (381613/1000000)⟩, ⟨235, true, (497939/1000000)⟩, ⟨14, true, (37859/100000)⟩, ⟨27, true, (149163/500000)⟩, ⟨24, true, (425877/1000000)⟩, ⟨23, true, (290873/1000000)⟩, ⟨249, true, (87923/125000)⟩, ⟨124, true, (87923/125000)⟩, ⟨17, true, (19259/100000)⟩, ⟨179, true, (94481/1000000)⟩, ⟨279, true, (33629/100000)⟩, ⟨25, true, (385809/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 19, 20, 21, 24, 27, 29, 30, 31, 32, 33, 34, 35, 40, 43, 52, 56, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 71, [23, 10, 18, 20, 16, 55, 36], ⟨39, true, (257119/1000000)⟩⟩, ⟨.polynomial 59, [30, 47, 60, 21, 22, 51, 37], ⟨57, true, (123143/1000000)⟩⟩, ⟨.polynomial 60, [24, 29, 22, 30, 68, 47, 38], ⟨79, true, (20103/100000)⟩⟩, ⟨.polynomial 61, [68, 67, 18], ⟨23, true, (294631/1000000)⟩⟩, ⟨.polynomial 62, [26, 34, 40], ⟨14, false, (349809/500000)⟩⟩, ⟨.polynomial 21, [70, 11, 19], ⟨24, true, (13493/31250)⟩⟩, ⟨.polynomial 22, [71, 11, 66], ⟨25, true, (398931/1000000)⟩⟩, ⟨.polynomial 63, [72, 11, 64], ⟨27, true, (305079/1000000)⟩⟩]
def state19 : List Endpoint := [⟨27, true, (305079/1000000)⟩, ⟨25, true, (398931/1000000)⟩, ⟨24, true, (13493/31250)⟩, ⟨14, false, (349809/500000)⟩, ⟨23, true, (294631/1000000)⟩, ⟨79, true, (20103/100000)⟩, ⟨57, true, (123143/1000000)⟩, ⟨39, true, (257119/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 64, [71, 5, 53], ⟨49, true, (38703/100000)⟩⟩, ⟨.polynomial 65, [24, 65, 11], ⟨239, true, (396551/1000000)⟩⟩, ⟨.polynomial 72, [45, 27, 41], ⟨245, false, (343027/500000)⟩⟩, ⟨.polynomial 26, [71, 69, 12], ⟨125, true, (90881/200000)⟩⟩, ⟨.polynomial 28, [70, 69, 21], ⟨127, true, (354017/1000000)⟩⟩, ⟨.polynomial 29, [70, 69, 21], ⟨279, true, (358063/1000000)⟩⟩, ⟨.polynomial 31, [10], ⟨234, true, (294631/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [56, 30, 79, 80, 35, 40, 70], ⟨146, true, (458117/1000000)⟩⟩]
def state20 : List Endpoint := [⟨146, true, (458117/1000000)⟩, ⟨234, true, (294631/1000000)⟩, ⟨279, true, (358063/1000000)⟩, ⟨127, true, (354017/1000000)⟩, ⟨125, true, (90881/200000)⟩, ⟨245, false, (343027/500000)⟩, ⟨239, true, (396551/1000000)⟩, ⟨49, true, (38703/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [57, 31, 80, 81, 79, 29, 28], ⟨467, true, (13261/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [58, 32, 81, 82, 24, 5, 70], ⟨156, true, (276431/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [59, 33, 82, 83, 44, 5, 69], ⟨167, true, (17397/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [58, 68, 17, 82, 15, 4, 38], ⟨237, true, (322033/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [15, 66, 46, 83, 14, 45], ⟨247, true, (9431/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [16, 67, 47, 84, 37, 56, 32], ⟨279, false, (38357/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [11, 71, 81, 1, 33, 32, 66], ⟨179, true, (23751/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [59, 7, 81, 37, 47, 33], ⟨469, true, (191043/500000)⟩⟩]
def state21 : List Endpoint := [⟨469, true, (191043/500000)⟩, ⟨179, true, (23751/250000)⟩, ⟨279, false, (38357/62500)⟩, ⟨247, true, (9431/62500)⟩, ⟨237, true, (322033/1000000)⟩, ⟨167, true, (17397/100000)⟩, ⟨156, true, (276431/1000000)⟩, ⟨467, true, (13261/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [60, 8, 82, 38, 41, 71, 68], ⟨569, true, (137037/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [60, 1, 81, 39, 91, 45, 87], ⟨16, true, (61651/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [61, 71, 12, 5, 92, 46, 88], ⟨17, true, (52417/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [61, 2, 83, 87, 46, 17], ⟨236, true, (27619/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [62, 3, 84, 88, 64, 78, 38], ⟨146, false, (79057/125000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [7, 37, 85, 86, 8, 53], ⟨246, true, (64727/500000)⟩⟩, ⟨.polynomial 35, [15, 63], ⟨346, true, (48509/200000)⟩⟩, ⟨.polynomial 36, [88, 14], ⟨124, true, (352969/500000)⟩⟩]
def state22 : List Endpoint := [⟨124, true, (352969/500000)⟩, ⟨346, true, (48509/200000)⟩, ⟨246, true, (64727/500000)⟩, ⟨146, false, (79057/125000)⟩, ⟨236, true, (27619/250000)⟩, ⟨17, true, (52417/250000)⟩, ⟨16, true, (61651/500000)⟩, ⟨569, true, (137037/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨124, true, (352969/500000)⟩, ⟨346, true, (48509/200000)⟩, ⟨246, true, (64727/500000)⟩, ⟨146, false, (79057/125000)⟩, ⟨236, true, (27619/250000)⟩, ⟨17, true, (52417/250000)⟩, ⟨16, true, (61651/500000)⟩, ⟨569, true, (137037/500000)⟩, ⟨179, true, (23751/250000)⟩, ⟨279, false, (38357/62500)⟩, ⟨247, true, (9431/62500)⟩, ⟨237, true, (322033/1000000)⟩, ⟨167, true, (17397/100000)⟩, ⟨156, true, (276431/1000000)⟩, ⟨467, true, (13261/125000)⟩, ⟨146, true, (458117/1000000)⟩, ⟨234, true, (294631/1000000)⟩, ⟨279, true, (358063/1000000)⟩, ⟨49, true, (38703/100000)⟩, ⟨27, true, (305079/1000000)⟩, ⟨25, true, (398931/1000000)⟩, ⟨14, false, (349809/500000)⟩, ⟨39, true, (257119/1000000)⟩, ⟨136, true, (37253/200000)⟩, ⟨369, true, (4873/25000)⟩, ⟨37, true, (247309/1000000)⟩, ⟨46, true, (1321/6250)⟩, ⟨149, true, (24849/250000)⟩, ⟨129, true, (50697/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 23, 24, 25, 27, 31, 32, 34, 35, 38, 42, 43, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 37, [56, 14], ⟨249, true, (352969/500000)⟩⟩, ⟨.polynomial 0, [65, 64, 5], ⟨23, true, (74119/250000)⟩⟩, ⟨.polynomial 38, [66, 28, 4], ⟨24, true, (216907/500000)⟩⟩, ⟨.polynomial 41, [65, 8, 48], ⟨14, true, (98917/250000)⟩⟩, ⟨.polynomial 42, [15, 62, 55], ⟨235, true, (508033/1000000)⟩⟩, ⟨.polynomial 66, [9, 62, 28], ⟨123, true, (389741/1000000)⟩⟩, ⟨.polynomial 67, [10, 61, 30], ⟨239, true, (99599/250000)⟩⟩, ⟨.polynomial 43, [17, 65, 55], ⟨245, true, (5264/15625)⟩⟩]
def state23 : List Endpoint := [⟨245, true, (5264/15625)⟩, ⟨239, true, (99599/250000)⟩, ⟨123, true, (389741/1000000)⟩, ⟨235, true, (508033/1000000)⟩, ⟨14, true, (98917/250000)⟩, ⟨24, true, (216907/500000)⟩, ⟨23, true, (74119/250000)⟩, ⟨249, true, (352969/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 44, [67, 65, 21], ⟨125, true, (462431/1000000)⟩⟩, ⟨.polynomial 45, [68, 64, 16], ⟨259, true, (230037/500000)⟩⟩, ⟨.polynomial 46, [67, 66, 22], ⟨127, true, (35997/100000)⟩⟩, ⟨.polynomial 47, [59, 25, 53], ⟨456, true, (36511/125000)⟩⟩, ⟨.polynomial 68, [9, 40, 77, 11, 47], ⟨29, true, (125087/1000000)⟩⟩, ⟨.polynomial 69, [8, 68, 6, 72, 46], ⟨236, true, (111951/1000000)⟩⟩, ⟨.polynomial 73, [24, 69, 13, 70, 23], ⟨246, true, (129841/1000000)⟩⟩, ⟨.polynomial 7, [12, 60, 77, 15, 36], ⟨247, true, (75753/500000)⟩⟩]
def state24 : List Endpoint := [⟨247, true, (75753/500000)⟩, ⟨246, true, (129841/1000000)⟩, ⟨236, true, (111951/1000000)⟩, ⟨29, true, (125087/1000000)⟩, ⟨456, true, (36511/125000)⟩, ⟨127, true, (35997/100000)⟩, ⟨259, true, (230037/500000)⟩, ⟨125, true, (462431/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 50, [70, 30, 17, 61, 19], ⟨347, true, (106857/1000000)⟩⟩, ⟨.polynomial 51, [82, 71, 13, 11, 52], ⟨13, true, (22097/100000)⟩⟩, ⟨.polynomial 9, [83, 45, 79, 18, 39], ⟨129, true, (26763/250000)⟩⟩, ⟨.polynomial 10, [18, 62, 0, 65, 52], ⟨149, true, (10041/100000)⟩⟩, ⟨.polynomial 14, [77, 45, 76, 2, 9, 83, 60], ⟨167, true, (7109/40000)⟩⟩, ⟨.polynomial 15, [77, 43, 38, 84, 76, 46, 61], ⟨679, true, (11567/62500)⟩⟩, ⟨.polynomial 52, [14, 83, 12, 18, 52, 51, 56], ⟨15, true, (34539/200000)⟩⟩, ⟨.polynomial 17, [39, 29, 77, 87, 23, 86, 59], ⟨46, true, (53581/250000)⟩⟩]
def state25 : List Endpoint := [⟨46, true, (53581/250000)⟩, ⟨15, true, (34539/200000)⟩, ⟨679, true, (11567/62500)⟩, ⟨167, true, (7109/40000)⟩, ⟨149, true, (10041/100000)⟩, ⟨129, true, (26763/250000)⟩, ⟨13, true, (22097/100000)⟩, ⟨347, true, (106857/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 53, [19, 30, 76, 88, 15, 87, 60], ⟨56, true, (219879/1000000)⟩⟩, ⟨.polynomial 54, [75, 89, 14, 88, 36, 31, 61], ⟨67, true, (15499/125000)⟩⟩, ⟨.polynomial 55, [6, 90, 7, 2, 25, 32, 61], ⟨69, true, (136139/1000000)⟩⟩, ⟨.polynomial 18, [43, 32, 81, 46, 21, 89, 62], ⟨37, true, (129779/500000)⟩⟩, ⟨.polynomial 70, [44, 89, 82, 15, 22, 46, 63], ⟨39, true, (32991/125000)⟩⟩, ⟨.polynomial 57, [92, 28, 2, 45, 0, 14, 68], ⟨369, true, (3171/15625)⟩⟩, ⟨.polynomial 58, [79, 85, 45, 20, 18, 11, 64], ⟨156, true, (57849/200000)⟩⟩, ⟨.polynomial 20, [31, 94, 27, 17, 96, 32, 70], ⟨136, true, (38407/200000)⟩⟩]
def state26 : List Endpoint := [⟨136, true, (38407/200000)⟩, ⟨156, true, (57849/200000)⟩, ⟨369, true, (3171/15625)⟩, ⟨39, true, (32991/125000)⟩, ⟨37, true, (129779/500000)⟩, ⟨69, true, (136139/1000000)⟩, ⟨67, true, (15499/125000)⟩, ⟨56, true, (219879/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 71, [30, 12, 25, 28, 19, 86, 67], ⟨39, true, (137189/500000)⟩⟩, ⟨.polynomial 59, [53, 78, 91, 29, 52, 82, 68], ⟨57, true, (63649/500000)⟩⟩, ⟨.polynomial 60, [31, 42, 30, 51, 99, 78, 69], ⟨79, true, (109263/500000)⟩⟩, ⟨.polynomial 61, [99, 98, 21], ⟨23, true, (297951/1000000)⟩⟩, ⟨.polynomial 62, [33, 65, 71], ⟨14, false, (691681/1000000)⟩⟩, ⟨.polynomial 21, [101, 13, 22], ⟨24, true, (87433/200000)⟩⟩, ⟨.polynomial 22, [102, 13, 97], ⟨25, true, (405879/1000000)⟩⟩, ⟨.polynomial 63, [103, 13, 95], ⟨27, true, (38749/125000)⟩⟩]
def state27 : List Endpoint := [⟨27, true, (38749/125000)⟩, ⟨25, true, (405879/1000000)⟩, ⟨24, true, (87433/200000)⟩, ⟨14, false, (691681/1000000)⟩, ⟨23, true, (297951/1000000)⟩, ⟨79, true, (109263/500000)⟩, ⟨57, true, (63649/500000)⟩, ⟨39, true, (137189/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨27, true, (38749/125000)⟩, ⟨25, true, (405879/1000000)⟩, ⟨24, true, (87433/200000)⟩, ⟨14, false, (691681/1000000)⟩, ⟨23, true, (297951/1000000)⟩, ⟨79, true, (109263/500000)⟩, ⟨57, true, (63649/500000)⟩, ⟨39, true, (137189/500000)⟩, ⟨136, true, (38407/200000)⟩, ⟨156, true, (57849/200000)⟩, ⟨369, true, (3171/15625)⟩, ⟨37, true, (129779/500000)⟩, ⟨46, true, (53581/250000)⟩, ⟨15, true, (34539/200000)⟩, ⟨679, true, (11567/62500)⟩, ⟨167, true, (7109/40000)⟩, ⟨149, true, (10041/100000)⟩, ⟨129, true, (26763/250000)⟩, ⟨347, true, (106857/1000000)⟩, ⟨247, true, (75753/500000)⟩, ⟨246, true, (129841/1000000)⟩, ⟨236, true, (111951/1000000)⟩, ⟨29, true, (125087/1000000)⟩, ⟨259, true, (230037/500000)⟩, ⟨235, true, (508033/1000000)⟩, ⟨14, true, (98917/250000)⟩, ⟨249, true, (352969/500000)⟩, ⟨124, true, (352969/500000)⟩, ⟨17, true, (52417/250000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 30, 35, 36, 39, 40, 45, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 64, [62, 5, 44], ⟨49, true, (202263/500000)⟩⟩, ⟨.polynomial 65, [22, 56, 11], ⟨239, true, (81579/200000)⟩⟩, ⟨.polynomial 26, [61, 59, 11], ⟨125, true, (95049/200000)⟩⟩, ⟨.polynomial 28, [60, 59, 18], ⟨127, true, (14549/40000)⟩⟩, ⟨.polynomial 29, [60, 59, 18], ⟨279, true, (5798/15625)⟩⟩, ⟨.polynomial 31, [9], ⟨234, true, (297951/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [46, 27, 69, 70, 31, 33, 60], ⟨146, true, (234207/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [47, 28, 70, 71, 69, 26, 25], ⟨467, true, (108527/1000000)⟩⟩]
def state28 : List Endpoint := [⟨467, true, (108527/1000000)⟩, ⟨146, true, (234207/500000)⟩, ⟨234, true, (297951/1000000)⟩, ⟨279, true, (5798/15625)⟩, ⟨127, true, (14549/40000)⟩, ⟨125, true, (95049/200000)⟩, ⟨239, true, (81579/200000)⟩, ⟨49, true, (202263/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [48, 29, 71, 72, 21, 5, 60], ⟨156, true, (29163/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [49, 30, 72, 73, 37, 5, 59], ⟨167, true, (181227/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [48, 58, 16, 72, 14, 4, 34], ⟨237, true, (163133/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [14, 56, 39, 73, 13, 38], ⟨247, true, (30739/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [15, 57, 40, 74, 34, 46, 29], ⟨279, false, (38099/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [48, 6, 70, 33, 39, 29], ⟨469, true, (19607/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [49, 7, 71, 34, 37, 60, 57], ⟨569, true, (28917/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [49, 1, 70, 35, 80, 40, 76], ⟨16, true, (62557/500000)⟩⟩]
def state29 : List Endpoint := [⟨16, true, (62557/500000)⟩, ⟨569, true, (28917/100000)⟩, ⟨469, true, (19607/50000)⟩, ⟨279, false, (38099/62500)⟩, ⟨247, true, (30739/200000)⟩, ⟨237, true, (163133/500000)⟩, ⟨167, true, (181227/1000000)⟩, ⟨156, true, (29163/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [50, 60, 11, 4, 81, 41, 77], ⟨17, true, (221137/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [50, 2, 72, 76, 41, 15], ⟨236, true, (28281/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [51, 3, 73, 77, 53, 67, 34], ⟨146, false, (632331/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [6, 33, 74, 75, 7, 45], ⟨246, true, (32787/250000)⟩⟩, ⟨.polynomial 35, [14, 52], ⟨346, true, (122639/500000)⟩⟩, ⟨.polynomial 36, [77, 13], ⟨124, true, (708377/1000000)⟩⟩, ⟨.polynomial 37, [78, 14], ⟨249, true, (708377/1000000)⟩⟩, ⟨.polynomial 0, [87, 86, 5], ⟨23, true, (74781/250000)⟩⟩]
def state30 : List Endpoint := [⟨23, true, (74781/250000)⟩, ⟨249, true, (708377/1000000)⟩, ⟨124, true, (708377/1000000)⟩, ⟨346, true, (122639/500000)⟩, ⟨246, true, (32787/250000)⟩, ⟨146, false, (632331/1000000)⟩, ⟨236, true, (28281/250000)⟩, ⟨17, true, (221137/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 38, [88, 36, 4], ⟨24, true, (54809/125000)⟩⟩, ⟨.polynomial 41, [87, 8, 70], ⟨14, true, (407137/1000000)⟩⟩, ⟨.polynomial 42, [15, 84, 77], ⟨235, true, (256133/500000)⟩⟩, ⟨.polynomial 66, [9, 84, 35], ⟨123, true, (398159/1000000)⟩⟩, ⟨.polynomial 67, [10, 83, 38], ⟨239, true, (102267/250000)⟩⟩, ⟨.polynomial 44, [88, 86, 20], ⟨125, true, (47763/100000)⟩⟩, ⟨.polynomial 45, [89, 85, 15], ⟨259, true, (47517/100000)⟩⟩, ⟨.polynomial 46, [88, 87, 21], ⟨127, true, (367227/1000000)⟩⟩]
def state31 : List Endpoint := [⟨127, true, (367227/1000000)⟩, ⟨259, true, (47517/100000)⟩, ⟨125, true, (47763/100000)⟩, ⟨239, true, (102267/250000)⟩, ⟨123, true, (398159/1000000)⟩, ⟨235, true, (256133/500000)⟩, ⟨14, true, (407137/1000000)⟩, ⟨24, true, (54809/125000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨127, true, (367227/1000000)⟩, ⟨259, true, (47517/100000)⟩, ⟨125, true, (47763/100000)⟩, ⟨239, true, (102267/250000)⟩, ⟨123, true, (398159/1000000)⟩, ⟨235, true, (256133/500000)⟩, ⟨14, true, (407137/1000000)⟩, ⟨24, true, (54809/125000)⟩, ⟨23, true, (74781/250000)⟩, ⟨249, true, (708377/1000000)⟩, ⟨124, true, (708377/1000000)⟩, ⟨346, true, (122639/500000)⟩, ⟨146, false, (632331/1000000)⟩, ⟨17, true, (221137/1000000)⟩, ⟨16, true, (62557/500000)⟩, ⟨279, false, (38099/62500)⟩, ⟨247, true, (30739/200000)⟩, ⟨237, true, (163133/500000)⟩, ⟨467, true, (108527/1000000)⟩, ⟨146, true, (234207/500000)⟩, ⟨234, true, (297951/1000000)⟩, ⟨279, true, (5798/15625)⟩, ⟨49, true, (202263/500000)⟩, ⟨27, true, (38749/125000)⟩, ⟨25, true, (405879/1000000)⟩, ⟨14, false, (691681/1000000)⟩, ⟨39, true, (137189/500000)⟩, ⟨37, true, (129779/500000)⟩, ⟨149, true, (10041/100000)⟩, ⟨129, true, (26763/250000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 19, 20, 21, 24, 25, 26, 27, 31, 32, 33, 35, 39, 43, 48, 49, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 47, [48, 18, 43], ⟨456, true, (294527/1000000)⟩⟩, ⟨.polynomial 68, [8, 30, 66, 10, 37], ⟨29, true, (25743/200000)⟩⟩, ⟨.polynomial 69, [7, 57, 5, 61, 36], ⟨236, true, (1778/15625)⟩⟩, ⟨.polynomial 73, [19, 58, 12, 59, 18], ⟨246, true, (411/3125)⟩⟩, ⟨.polynomial 7, [11, 49, 66, 14, 29], ⟨247, true, (154199/1000000)⟩⟩, ⟨.polynomial 50, [59, 23, 16, 50, 17], ⟨347, true, (108917/1000000)⟩⟩, ⟨.polynomial 51, [71, 60, 12, 10, 42], ⟨13, true, (11499/50000)⟩⟩, ⟨.polynomial 9, [72, 35, 68, 17, 32], ⟨129, true, (21749/200000)⟩⟩]
def state32 : List Endpoint := [⟨129, true, (21749/200000)⟩, ⟨13, true, (11499/50000)⟩, ⟨347, true, (108917/1000000)⟩, ⟨247, true, (154199/1000000)⟩, ⟨246, true, (411/3125)⟩, ⟨236, true, (1778/15625)⟩, ⟨29, true, (25743/200000)⟩, ⟨456, true, (294527/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 10, [17, 52, 0, 54, 42], ⟨149, true, (100921/1000000)⟩⟩, ⟨.polynomial 14, [66, 36, 65, 2, 9, 72, 50], ⟨167, true, (45961/250000)⟩⟩, ⟨.polynomial 15, [66, 36, 31, 73, 65, 37, 51], ⟨679, true, (38839/200000)⟩⟩, ⟨.polynomial 17, [31, 25, 65, 75, 21, 74, 48], ⟨46, true, (108053/500000)⟩⟩, ⟨.polynomial 53, [17, 26, 64, 76, 14, 75, 49], ⟨56, true, (112109/500000)⟩⟩, ⟨.polynomial 54, [63, 77, 13, 76, 30, 27, 50], ⟨67, true, (126701/1000000)⟩⟩, ⟨.polynomial 55, [5, 78, 6, 2, 23, 28, 50], ⟨69, true, (34659/250000)⟩⟩, ⟨.polynomial 18, [35, 28, 69, 38, 19, 77, 51], ⟨37, true, (267523/1000000)⟩⟩]
def state33 : List Endpoint := [⟨37, true, (267523/1000000)⟩, ⟨69, true, (34659/250000)⟩, ⟨67, true, (126701/1000000)⟩, ⟨56, true, (112109/500000)⟩, ⟨46, true, (108053/500000)⟩, ⟨679, true, (38839/200000)⟩, ⟨167, true, (45961/250000)⟩, ⟨149, true, (100921/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 70, [36, 77, 70, 14, 20, 38, 52], ⟨39, true, (277701/1000000)⟩⟩, ⟨.polynomial 57, [80, 26, 2, 37, 0, 13, 57], ⟨369, true, (208273/1000000)⟩⟩, ⟨.polynomial 58, [67, 73, 37, 19, 17, 10, 53], ⟨156, true, (60717/200000)⟩⟩, ⟨.polynomial 20, [29, 82, 25, 16, 84, 30, 59], ⟨136, true, (195679/1000000)⟩⟩, ⟨.polynomial 71, [28, 11, 23, 26, 18, 74, 56], ⟨39, true, (286783/1000000)⟩⟩, ⟨.polynomial 59, [45, 66, 79, 27, 44, 70, 57], ⟨57, true, (25989/200000)⟩⟩, ⟨.polynomial 61, [86, 85, 19], ⟨23, true, (18737/62500)⟩⟩, ⟨.polynomial 62, [30, 53, 59], ⟨14, false, (687023/1000000)⟩⟩]
def state34 : List Endpoint := [⟨14, false, (687023/1000000)⟩, ⟨23, true, (18737/62500)⟩, ⟨57, true, (25989/200000)⟩, ⟨39, true, (286783/1000000)⟩, ⟨136, true, (195679/1000000)⟩, ⟨156, true, (60717/200000)⟩, ⟨369, true, (208273/1000000)⟩, ⟨39, true, (277701/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 21, [88, 12, 20], ⟨24, true, (220313/500000)⟩⟩, ⟨.polynomial 22, [89, 12, 84], ⟨25, true, (205109/500000)⟩⟩, ⟨.polynomial 63, [90, 12, 82], ⟨27, true, (312701/1000000)⟩⟩, ⟨.polynomial 65, [24, 82, 9], ⟨239, true, (83013/200000)⟩⟩, ⟨.polynomial 26, [87, 85, 9], ⟨125, true, (97917/200000)⟩⟩, ⟨.polynomial 28, [86, 85, 19], ⟨127, true, (92461/250000)⟩⟩, ⟨.polynomial 29, [86, 85, 19], ⟨279, true, (76039/200000)⟩⟩, ⟨.polynomial 31, [8], ⟨234, true, (18737/62500)⟩⟩]
def state35 : List Endpoint := [⟨234, true, (18737/62500)⟩, ⟨279, true, (76039/200000)⟩, ⟨127, true, (92461/250000)⟩, ⟨125, true, (97917/200000)⟩, ⟨239, true, (83013/200000)⟩, ⟨27, true, (312701/1000000)⟩, ⟨25, true, (205109/500000)⟩, ⟨24, true, (220313/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨234, true, (18737/62500)⟩, ⟨279, true, (76039/200000)⟩, ⟨127, true, (92461/250000)⟩, ⟨125, true, (97917/200000)⟩, ⟨239, true, (83013/200000)⟩, ⟨27, true, (312701/1000000)⟩, ⟨25, true, (205109/500000)⟩, ⟨24, true, (220313/500000)⟩, ⟨14, false, (687023/1000000)⟩, ⟨23, true, (18737/62500)⟩, ⟨57, true, (25989/200000)⟩, ⟨39, true, (286783/1000000)⟩, ⟨136, true, (195679/1000000)⟩, ⟨369, true, (208273/1000000)⟩, ⟨37, true, (267523/1000000)⟩, ⟨46, true, (108053/500000)⟩, ⟨679, true, (38839/200000)⟩, ⟨149, true, (100921/1000000)⟩, ⟨129, true, (21749/200000)⟩, ⟨347, true, (108917/1000000)⟩, ⟨247, true, (154199/1000000)⟩, ⟨246, true, (411/3125)⟩, ⟨236, true, (1778/15625)⟩, ⟨29, true, (25743/200000)⟩, ⟨259, true, (47517/100000)⟩, ⟨235, true, (256133/500000)⟩, ⟨14, true, (407137/1000000)⟩, ⟨249, true, (708377/1000000)⟩, ⟨124, true, (708377/1000000)⟩, ⟨17, true, (221137/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 20, 21, 23, 24, 26, 27, 28, 29, 30, 33, 37, 38, 41, 42, 45, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [41, 22, 63, 64, 26, 28, 54], ⟨146, true, (95097/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [42, 23, 64, 65, 63, 21, 20], ⟨467, true, (109547/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [43, 24, 65, 66, 31, 4, 52], ⟨167, true, (186047/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [42, 51, 13, 65, 12, 3, 28], ⟨237, true, (328429/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [12, 49, 33, 66, 11, 32], ⟨247, true, (9721/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [13, 50, 34, 67, 28, 40, 23], ⟨279, false, (303527/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [42, 5, 63, 27, 33, 23], ⟨469, true, (399427/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [43, 6, 64, 28, 31, 53, 51], ⟨569, true, (300321/1000000)⟩⟩]
def state36 : List Endpoint := [⟨569, true, (300321/1000000)⟩, ⟨469, true, (399427/1000000)⟩, ⟨279, false, (303527/500000)⟩, ⟨247, true, (9721/62500)⟩, ⟨237, true, (328429/1000000)⟩, ⟨167, true, (186047/1000000)⟩, ⟨467, true, (109547/1000000)⟩, ⟨146, true, (95097/200000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [44, 53, 10, 3, 35, 25], ⟨479, true, (9307/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [44, 2, 64, 30, 74, 35, 70], ⟨16, true, (126331/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [45, 1, 11, 5, 75, 36, 71], ⟨17, true, (114631/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [45, 3, 66, 70, 36, 15], ⟨236, true, (28633/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [46, 4, 67, 71, 48, 61, 29], ⟨146, false, (158067/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [7, 29, 68, 69, 8, 40], ⟨246, true, (2647/20000)⟩⟩, ⟨.polynomial 35, [14, 47], ⟨346, true, (246793/1000000)⟩⟩, ⟨.polynomial 36, [71, 13], ⟨124, true, (709397/1000000)⟩⟩]
def state37 : List Endpoint := [⟨124, true, (709397/1000000)⟩, ⟨346, true, (246793/1000000)⟩, ⟨246, true, (2647/20000)⟩, ⟨146, false, (158067/250000)⟩, ⟨236, true, (28633/250000)⟩, ⟨17, true, (114631/500000)⟩, ⟨16, true, (126331/1000000)⟩, ⟨479, true, (9307/100000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 37, [72, 14], ⟨249, true, (709397/1000000)⟩⟩, ⟨.polynomial 0, [81, 80, 5], ⟨23, true, (75133/250000)⟩⟩, ⟨.polynomial 38, [82, 33, 4], ⟨24, true, (27591/62500)⟩⟩, ⟨.polynomial 41, [81, 8, 64], ⟨14, true, (207631/500000)⟩⟩, ⟨.polynomial 42, [16, 78, 71], ⟨235, true, (514429/1000000)⟩⟩, ⟨.polynomial 66, [9, 78, 33], ⟨123, true, (403211/1000000)⟩⟩, ⟨.polynomial 67, [10, 77, 35], ⟨239, true, (83161/200000)⟩⟩, ⟨.polynomial 45, [82, 78, 15], ⟨259, true, (486321/1000000)⟩⟩]
def state38 : List Endpoint := [⟨259, true, (486321/1000000)⟩, ⟨239, true, (83161/200000)⟩, ⟨123, true, (403211/1000000)⟩, ⟨235, true, (514429/1000000)⟩, ⟨14, true, (207631/500000)⟩, ⟨24, true, (27591/62500)⟩, ⟨23, true, (75133/250000)⟩, ⟨249, true, (709397/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 46, [81, 80, 21], ⟨127, true, (372047/1000000)⟩⟩, ⟨.polynomial 47, [73, 23, 68], ⟨456, true, (295547/1000000)⟩⟩, ⟨.polynomial 68, [7, 44, 91, 9, 62], ⟨29, true, (3251/25000)⟩⟩, ⟨.polynomial 69, [6, 82, 4, 86, 61], ⟨236, true, (114891/1000000)⟩⟩, ⟨.polynomial 73, [23, 83, 11, 84, 22], ⟨246, true, (66253/500000)⟩⟩, ⟨.polynomial 7, [10, 74, 91, 13, 37], ⟨247, true, (155787/1000000)⟩⟩, ⟨.polynomial 50, [84, 28, 15, 75, 17], ⟨347, true, (21967/200000)⟩⟩, ⟨.polynomial 51, [96, 85, 11, 9, 67], ⟨13, true, (7377/31250)⟩⟩]
def state39 : List Endpoint := [⟨13, true, (7377/31250)⟩, ⟨347, true, (21967/200000)⟩, ⟨247, true, (155787/1000000)⟩, ⟨246, true, (66253/500000)⟩, ⟨236, true, (114891/1000000)⟩, ⟨29, true, (3251/25000)⟩, ⟨456, true, (295547/1000000)⟩, ⟨127, true, (372047/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 9, [97, 49, 93, 16, 40], ⟨129, true, (10969/100000)⟩⟩, ⟨.polynomial 10, [16, 77, 0, 79, 67], ⟨149, true, (101163/1000000)⟩⟩, ⟨.polynomial 14, [91, 48, 90, 2, 9, 97, 75], ⟨167, true, (46973/250000)⟩⟩, ⟨.polynomial 15, [91, 46, 36, 98, 90, 49, 76], ⟨679, true, (50131/250000)⟩⟩, ⟨.polynomial 17, [36, 26, 90, 100, 20, 99, 73], ⟨46, true, (217151/1000000)⟩⟩, ⟨.polynomial 53, [16, 27, 89, 101, 40, 100, 74], ⟨56, true, (113631/500000)⟩⟩, ⟨.polynomial 54, [88, 102, 13, 101, 34, 28, 75], ⟨67, true, (32099/250000)⟩⟩, ⟨.polynomial 55, [5, 103, 6, 2, 22, 29, 75], ⟨69, true, (35039/250000)⟩⟩]
def state40 : List Endpoint := [⟨69, true, (35039/250000)⟩, ⟨67, true, (32099/250000)⟩, ⟨56, true, (113631/500000)⟩, ⟨46, true, (217151/1000000)⟩, ⟨679, true, (50131/250000)⟩, ⟨167, true, (46973/250000)⟩, ⟨149, true, (101163/1000000)⟩, ⟨129, true, (10969/100000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨69, true, (35039/250000)⟩, ⟨67, true, (32099/250000)⟩, ⟨56, true, (113631/500000)⟩, ⟨46, true, (217151/1000000)⟩, ⟨679, true, (50131/250000)⟩, ⟨167, true, (46973/250000)⟩, ⟨149, true, (101163/1000000)⟩, ⟨129, true, (10969/100000)⟩, ⟨347, true, (21967/200000)⟩, ⟨247, true, (155787/1000000)⟩, ⟨246, true, (66253/500000)⟩, ⟨236, true, (114891/1000000)⟩, ⟨29, true, (3251/25000)⟩, ⟨456, true, (295547/1000000)⟩, ⟨259, true, (486321/1000000)⟩, ⟨239, true, (83161/200000)⟩, ⟨123, true, (403211/1000000)⟩, ⟨235, true, (514429/1000000)⟩, ⟨14, true, (207631/500000)⟩, ⟨24, true, (27591/62500)⟩, ⟨23, true, (75133/250000)⟩, ⟨249, true, (709397/1000000)⟩, ⟨124, true, (709397/1000000)⟩, ⟨346, true, (246793/1000000)⟩, ⟨17, true, (114631/500000)⟩, ⟨146, true, (95097/200000)⟩, ⟨234, true, (18737/62500)⟩, ⟨27, true, (312701/1000000)⟩, ⟨25, true, (205109/500000)⟩, ⟨39, true, (286783/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 39, 40, 45, 46, 51, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 18, [26, 24, 54, 27, 16, 62, 36], ⟨37, true, (54523/200000)⟩⟩, ⟨.polynomial 57, [64, 22, 1, 27, 30, 11, 41], ⟨369, true, (105791/500000)⟩⟩, ⟨.polynomial 58, [51, 57, 27, 16, 15, 9, 37], ⟨156, true, (313913/1000000)⟩⟩, ⟨.polynomial 20, [25, 66, 21, 14, 68, 26, 43], ⟨136, true, (99011/500000)⟩⟩, ⟨.polynomial 71, [24, 10, 19, 22, 16, 58, 40], ⟨39, true, (294653/1000000)⟩⟩, ⟨.polynomial 59, [33, 50, 63, 23, 32, 54, 41], ⟨57, true, (131649/1000000)⟩⟩, ⟨.polynomial 61, [70, 69, 17], ⟨23, true, (300891/1000000)⟩⟩, ⟨.polynomial 62, [26, 37, 43], ⟨14, false, (684039/1000000)⟩⟩]
def state41 : List Endpoint := [⟨14, false, (684039/1000000)⟩, ⟨23, true, (300891/1000000)⟩, ⟨57, true, (131649/1000000)⟩, ⟨39, true, (294653/1000000)⟩, ⟨136, true, (99011/500000)⟩, ⟨156, true, (313913/1000000)⟩, ⟨369, true, (105791/500000)⟩, ⟨37, true, (54523/200000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 21, [72, 11, 18], ⟨24, true, (442657/1000000)⟩⟩, ⟨.polynomial 22, [73, 11, 68], ⟨25, true, (206631/500000)⟩⟩, ⟨.polynomial 63, [74, 11, 66], ⟨27, true, (78599/250000)⟩⟩, ⟨.polynomial 65, [22, 66, 9], ⟨239, true, (419473/1000000)⟩⟩, ⟨.polynomial 26, [71, 69, 9], ⟨125, true, (499913/1000000)⟩⟩, ⟨.polynomial 28, [70, 69, 18], ⟨127, true, (93473/250000)⟩⟩, ⟨.polynomial 29, [70, 69, 18], ⟨279, true, (96631/250000)⟩⟩, ⟨.polynomial 31, [8], ⟨234, true, (300891/1000000)⟩⟩]
def state42 : List Endpoint := [⟨234, true, (300891/1000000)⟩, ⟨279, true, (96631/250000)⟩, ⟨127, true, (93473/250000)⟩, ⟨125, true, (499913/1000000)⟩, ⟨239, true, (419473/1000000)⟩, ⟨27, true, (78599/250000)⟩, ⟨25, true, (206631/500000)⟩, ⟨24, true, (442657/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [57, 27, 79, 80, 34, 38, 70], ⟨146, true, (240171/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [58, 28, 80, 81, 79, 26, 25], ⟨467, true, (22017/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [59, 29, 81, 82, 42, 4, 68], ⟨167, true, (37879/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [58, 67, 13, 81, 12, 3, 36], ⟨237, true, (41209/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [12, 65, 44, 82, 11, 42], ⟨247, true, (156629/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [13, 66, 45, 83, 33, 56, 28], ⟨279, false, (60557/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [58, 5, 79, 32, 43, 28], ⟨469, true, (404061/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [59, 6, 80, 33, 37, 69, 67], ⟨569, true, (6171/20000)⟩⟩]
def state43 : List Endpoint := [⟨569, true, (6171/20000)⟩, ⟨469, true, (404061/1000000)⟩, ⟨279, false, (60557/100000)⟩, ⟨247, true, (156629/1000000)⟩, ⟨237, true, (41209/125000)⟩, ⟨167, true, (37879/200000)⟩, ⟨467, true, (22017/200000)⟩, ⟨146, true, (240171/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [60, 69, 10, 3, 45, 30], ⟨479, true, (23337/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [60, 2, 80, 35, 90, 43, 86], ⟨16, true, (127193/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [61, 1, 11, 5, 91, 44, 87], ⟨17, true, (235113/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [61, 3, 82, 86, 44, 15], ⟨236, true, (7209/62500)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [62, 4, 83, 87, 64, 77, 34], ⟨146, false, (316119/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [7, 33, 84, 85, 8, 50], ⟨246, true, (132999/1000000)⟩⟩, ⟨.polynomial 35, [14, 63], ⟨346, true, (123849/500000)⟩⟩, ⟨.polynomial 36, [87, 13], ⟨124, true, (141987/200000)⟩⟩]
def state44 : List Endpoint := [⟨124, true, (141987/200000)⟩, ⟨346, true, (123849/500000)⟩, ⟨246, true, (132999/1000000)⟩, ⟨146, false, (316119/500000)⟩, ⟨236, true, (7209/62500)⟩, ⟨17, true, (235113/1000000)⟩, ⟨16, true, (127193/1000000)⟩, ⟨479, true, (23337/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨124, true, (141987/200000)⟩, ⟨346, true, (123849/500000)⟩, ⟨246, true, (132999/1000000)⟩, ⟨146, false, (316119/500000)⟩, ⟨236, true, (7209/62500)⟩, ⟨17, true, (235113/1000000)⟩, ⟨16, true, (127193/1000000)⟩, ⟨569, true, (6171/20000)⟩, ⟨279, false, (60557/100000)⟩, ⟨247, true, (156629/1000000)⟩, ⟨237, true, (41209/125000)⟩, ⟨167, true, (37879/200000)⟩, ⟨467, true, (22017/200000)⟩, ⟨146, true, (240171/500000)⟩, ⟨234, true, (300891/1000000)⟩, ⟨279, true, (96631/250000)⟩, ⟨125, true, (499913/1000000)⟩, ⟨27, true, (78599/250000)⟩, ⟨25, true, (206631/500000)⟩, ⟨14, false, (684039/1000000)⟩, ⟨39, true, (294653/1000000)⟩, ⟨136, true, (99011/500000)⟩, ⟨369, true, (105791/500000)⟩, ⟨37, true, (54523/200000)⟩, ⟨46, true, (217151/1000000)⟩, ⟨149, true, (101163/1000000)⟩, ⟨129, true, (10969/100000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 24, 27, 28, 30, 31, 35, 38, 39, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 37, [53, 12], ⟨249, true, (141987/200000)⟩⟩, ⟨.polynomial 0, [62, 61, 5], ⟨23, true, (9417/31250)⟩⟩, ⟨.polynomial 38, [63, 26, 4], ⟨24, true, (8863/20000)⟩⟩, ⟨.polynomial 41, [62, 8, 45], ⟨14, true, (421113/1000000)⟩⟩, ⟨.polynomial 42, [14, 59, 52], ⟨235, true, (64459/125000)⟩⟩, ⟨.polynomial 66, [9, 59, 26], ⟨123, true, (203183/500000)⟩⟩, ⟨.polynomial 67, [10, 58, 28], ⟨239, true, (209963/500000)⟩⟩, ⟨.polynomial 45, [63, 59, 14], ⟨259, true, (9891/20000)⟩⟩]
def state45 : List Endpoint := [⟨259, true, (9891/20000)⟩, ⟨239, true, (209963/500000)⟩, ⟨123, true, (203183/500000)⟩, ⟨235, true, (64459/125000)⟩, ⟨14, true, (421113/1000000)⟩, ⟨24, true, (8863/20000)⟩, ⟨23, true, (9417/31250)⟩, ⟨249, true, (141987/200000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 46, [62, 61, 19], ⟨127, true, (75079/200000)⟩⟩, ⟨.polynomial 47, [54, 21, 49], ⟨456, true, (59217/200000)⟩⟩, ⟨.polynomial 68, [7, 36, 72, 9, 43], ⟨29, true, (26157/200000)⟩⟩, ⟨.polynomial 69, [6, 63, 4, 67, 42], ⟨236, true, (115553/1000000)⟩⟩, ⟨.polynomial 73, [21, 64, 11, 65, 20], ⟨246, true, (133081/1000000)⟩⟩, ⟨.polynomial 7, [10, 55, 72, 13, 32], ⟨247, true, (15677/100000)⟩⟩, ⟨.polynomial 74, [0, 39, 13, 56, 47], ⟨479, true, (93421/1000000)⟩⟩, ⟨.polynomial 50, [66, 27, 16, 57, 18], ⟨347, true, (22067/200000)⟩⟩]
def state46 : List Endpoint := [⟨347, true, (22067/200000)⟩, ⟨479, true, (93421/1000000)⟩, ⟨247, true, (15677/100000)⟩, ⟨246, true, (133081/1000000)⟩, ⟨236, true, (115553/1000000)⟩, ⟨29, true, (26157/200000)⟩, ⟨456, true, (59217/200000)⟩, ⟨127, true, (75079/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 51, [78, 67, 12, 10, 49], ⟨13, true, (240271/1000000)⟩⟩, ⟨.polynomial 9, [79, 42, 75, 17, 36], ⟨129, true, (55137/500000)⟩⟩, ⟨.polynomial 10, [17, 59, 0, 61, 49], ⟨149, true, (50651/500000)⟩⟩, ⟨.polynomial 14, [73, 42, 72, 2, 10, 79, 57], ⟨167, true, (95303/500000)⟩⟩, ⟨.polynomial 15, [73, 40, 35, 80, 72, 43, 58], ⟨679, true, (25583/125000)⟩⟩, ⟨.polynomial 17, [35, 27, 72, 82, 21, 81, 55], ⟨46, true, (21783/100000)⟩⟩, ⟨.polynomial 53, [17, 28, 71, 83, 38, 82, 56], ⟨56, true, (57407/250000)⟩⟩, ⟨.polynomial 54, [70, 84, 14, 83, 33, 29, 57], ⟨67, true, (2024/15625)⟩⟩]
def state47 : List Endpoint := [⟨67, true, (2024/15625)⟩, ⟨56, true, (57407/250000)⟩, ⟨46, true, (21783/100000)⟩, ⟨679, true, (25583/125000)⟩, ⟨167, true, (95303/500000)⟩, ⟨149, true, (50651/500000)⟩, ⟨129, true, (55137/500000)⟩, ⟨13, true, (240271/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 55, [5, 85, 6, 2, 23, 30, 57], ⟨69, true, (141177/1000000)⟩⟩, ⟨.polynomial 18, [39, 30, 76, 42, 19, 84, 58], ⟨37, true, (138033/500000)⟩⟩, ⟨.polynomial 57, [86, 25, 1, 40, 46, 13, 63], ⟨369, true, (669/3125)⟩⟩, ⟨.polynomial 58, [73, 79, 40, 19, 17, 9, 59], ⟨156, true, (160691/500000)⟩⟩, ⟨.polynomial 20, [28, 88, 24, 16, 90, 29, 65], ⟨136, true, (39919/200000)⟩⟩, ⟨.polynomial 71, [27, 10, 22, 25, 18, 80, 62], ⟨39, true, (299911/1000000)⟩⟩, ⟨.polynomial 59, [48, 72, 85, 26, 47, 76, 63], ⟨57, true, (4151/31250)⟩⟩, ⟨.polynomial 61, [92, 91, 19], ⟨23, true, (301553/1000000)⟩⟩]
def state48 : List Endpoint := [⟨23, true, (301553/1000000)⟩, ⟨57, true, (4151/31250)⟩, ⟨39, true, (299911/1000000)⟩, ⟨136, true, (39919/200000)⟩, ⟨156, true, (160691/500000)⟩, ⟨369, true, (669/3125)⟩, ⟨37, true, (138033/500000)⟩, ⟨69, true, (141177/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 62, [29, 59, 65], ⟨14, false, (136469/200000)⟩⟩, ⟨.polynomial 21, [94, 11, 20], ⟨24, true, (443911/1000000)⟩⟩, ⟨.polynomial 22, [95, 11, 90], ⟨25, true, (103907/250000)⟩⟩, ⟨.polynomial 63, [96, 11, 88], ⟨27, true, (19721/62500)⟩⟩, ⟨.polynomial 65, [24, 88, 9], ⟨239, true, (422633/1000000)⟩⟩, ⟨.polynomial 26, [93, 91, 9], ⟨125, true, (253691/500000)⟩⟩, ⟨.polynomial 28, [92, 91, 18], ⟨127, true, (188303/500000)⟩⟩, ⟨.polynomial 29, [92, 91, 18], ⟨279, true, (48833/125000)⟩⟩]
def state49 : List Endpoint := [⟨279, true, (48833/125000)⟩, ⟨127, true, (188303/500000)⟩, ⟨125, true, (253691/500000)⟩, ⟨239, true, (422633/1000000)⟩, ⟨27, true, (19721/62500)⟩, ⟨25, true, (103907/250000)⟩, ⟨24, true, (443911/1000000)⟩, ⟨14, false, (136469/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨279, true, (48833/125000)⟩, ⟨127, true, (188303/500000)⟩, ⟨125, true, (253691/500000)⟩, ⟨239, true, (422633/1000000)⟩, ⟨27, true, (19721/62500)⟩, ⟨25, true, (103907/250000)⟩, ⟨24, true, (443911/1000000)⟩, ⟨14, false, (136469/200000)⟩, ⟨23, true, (301553/1000000)⟩, ⟨57, true, (4151/31250)⟩, ⟨39, true, (299911/1000000)⟩, ⟨136, true, (39919/200000)⟩, ⟨369, true, (669/3125)⟩, ⟨37, true, (138033/500000)⟩, ⟨46, true, (21783/100000)⟩, ⟨679, true, (25583/125000)⟩, ⟨149, true, (50651/500000)⟩, ⟨129, true, (55137/500000)⟩, ⟨347, true, (22067/200000)⟩, ⟨479, true, (93421/1000000)⟩, ⟨247, true, (15677/100000)⟩, ⟨246, true, (133081/1000000)⟩, ⟨236, true, (115553/1000000)⟩, ⟨29, true, (26157/200000)⟩, ⟨259, true, (9891/20000)⟩, ⟨235, true, (64459/125000)⟩, ⟨14, true, (421113/1000000)⟩, ⟨249, true, (141987/200000)⟩, ⟨124, true, (141987/200000)⟩, ⟨17, true, (235113/1000000)⟩, ⟨467, true, (22017/200000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 18, 19, 21, 22, 24, 25, 26, 27, 28, 29, 32, 35, 36, 39, 40, 45, 52, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 75, [30, 19, 15], ⟨469, true, (40817/100000)⟩⟩, ⟨.polynomial 31, [9], ⟨234, true, (301553/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [44, 24, 66, 67, 28, 30, 57], ⟨146, true, (483797/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [45, 25, 67, 68, 66, 23, 21], ⟨467, true, (110403/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [46, 26, 68, 69, 33, 5, 55], ⟨167, true, (38349/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [45, 54, 14, 68, 13, 3, 30], ⟨237, true, (82603/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [13, 52, 35, 69, 12, 34], ⟨247, true, (157263/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [14, 53, 36, 70, 30, 43, 24], ⟨279, false, (604717/1000000)⟩⟩]
def state50 : List Endpoint := [⟨279, false, (604717/1000000)⟩, ⟨247, true, (157263/1000000)⟩, ⟨237, true, (82603/250000)⟩, ⟨167, true, (38349/200000)⟩, ⟨467, true, (110403/1000000)⟩, ⟨146, true, (483797/1000000)⟩, ⟨234, true, (301553/1000000)⟩, ⟨469, true, (40817/100000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [45, 5, 66, 29, 32, 55, 53], ⟨569, true, (157321/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [46, 55, 10, 2, 36, 25], ⟨479, true, (93503/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [46, 9, 66, 31, 76, 36, 72], ⟨16, true, (63907/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [47, 1, 11, 4, 77, 37, 73], ⟨17, true, (239243/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [47, 3, 68, 72, 37, 15], ⟨236, true, (7243/62500)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [48, 4, 69, 73, 50, 63, 29], ⟨146, false, (632221/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [6, 29, 70, 71, 7, 41], ⟨246, true, (133367/1000000)⟩⟩, ⟨.polynomial 35, [13, 49], ⟨346, true, (248243/1000000)⟩⟩]
def state51 : List Endpoint := [⟨346, true, (248243/1000000)⟩, ⟨246, true, (133367/1000000)⟩, ⟨146, false, (632221/1000000)⟩, ⟨236, true, (7243/62500)⟩, ⟨17, true, (239243/1000000)⟩, ⟨16, true, (63907/500000)⟩, ⟨479, true, (93503/1000000)⟩, ⟨569, true, (157321/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 36, [73, 12], ⟨124, true, (710253/1000000)⟩⟩, ⟨.polynomial 37, [74, 13], ⟨249, true, (710253/1000000)⟩⟩, ⟨.polynomial 0, [83, 82, 5], ⟨23, true, (4717/15625)⟩⟩, ⟨.polynomial 38, [84, 33, 4], ⟨24, true, (444197/1000000)⟩⟩, ⟨.polynomial 41, [83, 8, 66], ⟨14, true, (425243/1000000)⟩⟩, ⟨.polynomial 42, [15, 80, 73], ⟨235, true, (129103/250000)⟩⟩, ⟨.polynomial 66, [9, 80, 33], ⟨123, true, (408483/1000000)⟩⟩, ⟨.polynomial 67, [10, 79, 35], ⟨239, true, (52871/125000)⟩⟩]
def state52 : List Endpoint := [⟨239, true, (52871/125000)⟩, ⟨123, true, (408483/1000000)⟩, ⟨235, true, (129103/250000)⟩, ⟨14, true, (425243/1000000)⟩, ⟨24, true, (444197/1000000)⟩, ⟨23, true, (4717/15625)⟩, ⟨249, true, (710253/1000000)⟩, ⟨124, true, (710253/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 45, [84, 80, 15], ⟨259, true, (250321/500000)⟩⟩, ⟨.polynomial 46, [83, 82, 20], ⟨127, true, (75549/200000)⟩⟩, ⟨.polynomial 47, [75, 22, 70], ⟨456, true, (296403/1000000)⟩⟩, ⟨.polynomial 68, [7, 44, 93, 9, 64], ⟨29, true, (65623/500000)⟩⟩, ⟨.polynomial 69, [6, 84, 4, 88, 63], ⟨236, true, (5801/50000)⟩⟩, ⟨.polynomial 73, [22, 85, 11, 86, 21], ⟨246, true, (16677/125000)⟩⟩, ⟨.polynomial 7, [10, 76, 93, 13, 37], ⟨247, true, (31469/200000)⟩⟩, ⟨.polynomial 74, [0, 47, 13, 77, 68], ⟨479, true, (46773/500000)⟩⟩]
def state53 : List Endpoint := [⟨479, true, (46773/500000)⟩, ⟨247, true, (31469/200000)⟩, ⟨246, true, (16677/125000)⟩, ⟨236, true, (5801/50000)⟩, ⟨29, true, (65623/500000)⟩, ⟨456, true, (296403/1000000)⟩, ⟨127, true, (75549/200000)⟩, ⟨259, true, (250321/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 50, [87, 28, 16, 78, 18], ⟨347, true, (110631/1000000)⟩⟩, ⟨.polynomial 51, [99, 88, 12, 10, 70], ⟨13, true, (243213/1000000)⟩⟩, ⟨.polynomial 9, [100, 50, 96, 17, 41], ⟨129, true, (11061/100000)⟩⟩, ⟨.polynomial 10, [17, 80, 0, 82, 70], ⟨149, true, (101383/1000000)⟩⟩, ⟨.polynomial 14, [94, 49, 93, 2, 10, 100, 78], ⟨167, true, (96241/500000)⟩⟩, ⟨.polynomial 15, [94, 47, 37, 101, 93, 50, 79], ⟨679, true, (207421/1000000)⟩⟩, ⟨.polynomial 17, [36, 27, 93, 103, 21, 102, 76], ⟨46, true, (109143/500000)⟩⟩, ⟨.polynomial 53, [17, 28, 92, 104, 41, 103, 77], ⟨56, true, (231309/1000000)⟩⟩]
def state54 : List Endpoint := [⟨56, true, (231309/1000000)⟩, ⟨46, true, (109143/500000)⟩, ⟨679, true, (207421/1000000)⟩, ⟨167, true, (96241/500000)⟩, ⟨149, true, (101383/1000000)⟩, ⟨129, true, (11061/100000)⟩, ⟨13, true, (243213/1000000)⟩, ⟨347, true, (110631/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨56, true, (231309/1000000)⟩, ⟨46, true, (109143/500000)⟩, ⟨679, true, (207421/1000000)⟩, ⟨167, true, (96241/500000)⟩, ⟨149, true, (101383/1000000)⟩, ⟨129, true, (11061/100000)⟩, ⟨347, true, (110631/1000000)⟩, ⟨479, true, (46773/500000)⟩, ⟨247, true, (31469/200000)⟩, ⟨246, true, (16677/125000)⟩, ⟨236, true, (5801/50000)⟩, ⟨29, true, (65623/500000)⟩, ⟨456, true, (296403/1000000)⟩, ⟨127, true, (75549/200000)⟩, ⟨259, true, (250321/500000)⟩, ⟨239, true, (52871/125000)⟩, ⟨123, true, (408483/1000000)⟩, ⟨235, true, (129103/250000)⟩, ⟨14, true, (425243/1000000)⟩, ⟨24, true, (444197/1000000)⟩, ⟨23, true, (4717/15625)⟩, ⟨249, true, (710253/1000000)⟩, ⟨124, true, (710253/1000000)⟩, ⟨346, true, (248243/1000000)⟩, ⟨17, true, (239243/1000000)⟩, ⟨16, true, (63907/500000)⟩, ⟨237, true, (82603/250000)⟩, ⟨467, true, (110403/1000000)⟩, ⟨146, true, (483797/1000000)⟩, ⟨234, true, (301553/1000000)⟩, ⟨27, true, (19721/62500)⟩, ⟨25, true, (103907/250000)⟩, ⟨39, true, (299911/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 28, 29, 34, 36, 37, 38, 44, 45, 50, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 54, [53, 67, 13, 66, 26, 25, 40], ⟨67, true, (130321/1000000)⟩⟩, ⟨.polynomial 55, [5, 68, 6, 2, 22, 26, 40], ⟨69, true, (35469/250000)⟩⟩, ⟨.polynomial 18, [31, 26, 59, 32, 18, 67, 41], ⟨37, true, (278441/1000000)⟩⟩, ⟨.polynomial 57, [69, 24, 1, 32, 35, 12, 46], ⟨369, true, (53931/250000)⟩⟩, ⟨.polynomial 58, [56, 62, 32, 18, 16, 9, 42], ⟨156, true, (326847/1000000)⟩⟩, ⟨.polynomial 20, [27, 71, 23, 15, 73, 28, 48], ⟨136, true, (200691/1000000)⟩⟩, ⟨.polynomial 71, [26, 10, 21, 24, 17, 63, 45], ⟨39, true, (303679/1000000)⟩⟩, ⟨.polynomial 59, [38, 55, 68, 25, 37, 59, 46], ⟨57, true, (66841/500000)⟩⟩]
def state55 : List Endpoint := [⟨57, true, (66841/500000)⟩, ⟨39, true, (303679/1000000)⟩, ⟨136, true, (200691/1000000)⟩, ⟨156, true, (326847/1000000)⟩, ⟨369, true, (53931/250000)⟩, ⟨37, true, (278441/1000000)⟩, ⟨69, true, (35469/250000)⟩, ⟨67, true, (130321/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 61, [75, 74, 18], ⟨23, true, (15101/50000)⟩⟩, ⟨.polynomial 62, [28, 42, 48], ⟨14, false, (340649/500000)⟩⟩, ⟨.polynomial 21, [77, 11, 19], ⟨24, true, (222351/500000)⟩⟩, ⟨.polynomial 22, [78, 11, 73], ⟨25, true, (417309/1000000)⟩⟩, ⟨.polynomial 63, [79, 11, 71], ⟨27, true, (316321/1000000)⟩⟩, ⟨.polynomial 65, [23, 71, 9], ⟨239, true, (53093/125000)⟩⟩, ⟨.polynomial 26, [76, 74, 9], ⟨125, true, (512847/1000000)⟩⟩, ⟨.polynomial 28, [75, 74, 18], ⟨127, true, (189241/500000)⟩⟩]
def state56 : List Endpoint := [⟨127, true, (189241/500000)⟩, ⟨125, true, (512847/1000000)⟩, ⟨239, true, (53093/125000)⟩, ⟨27, true, (316321/1000000)⟩, ⟨25, true, (417309/1000000)⟩, ⟨24, true, (222351/500000)⟩, ⟨14, false, (340649/500000)⟩, ⟨23, true, (15101/50000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 29, [75, 74, 18], ⟨279, true, (393421/1000000)⟩⟩, ⟨.polynomial 75, [44, 24, 19], ⟨469, true, (41137/100000)⟩⟩, ⟨.polynomial 31, [9], ⟨234, true, (15101/50000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [63, 29, 85, 86, 37, 41, 76], ⟨146, true, (485973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [64, 30, 86, 87, 85, 28, 26], ⟨467, true, (11059/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [65, 31, 87, 88, 45, 5, 74], ⟨167, true, (96703/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [64, 73, 14, 87, 13, 3, 39], ⟨237, true, (82729/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [13, 71, 47, 88, 12, 45], ⟨247, true, (19707/125000)⟩⟩]
def state57 : List Endpoint := [⟨247, true, (19707/125000)⟩, ⟨237, true, (82729/250000)⟩, ⟨167, true, (96703/500000)⟩, ⟨467, true, (11059/100000)⟩, ⟨146, true, (485973/1000000)⟩, ⟨234, true, (15101/50000)⟩, ⟨469, true, (41137/100000)⟩, ⟨279, true, (393421/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [14, 72, 48, 89, 35, 62, 29], ⟨279, false, (60419/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [64, 5, 85, 34, 39, 74, 72], ⟨569, true, (319017/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [65, 74, 10, 2, 47, 30], ⟨479, true, (23399/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [65, 9, 85, 36, 95, 45, 91], ⟨16, true, (32063/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [66, 1, 11, 4, 96, 46, 92], ⟨17, true, (242129/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [66, 3, 87, 91, 68, 81, 33], ⟨146, false, (632211/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [5, 32, 88, 89, 7, 16], ⟨236, true, (23263/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [6, 33, 89, 90, 7, 52], ⟨246, true, (16699/125000)⟩⟩]
def state58 : List Endpoint := [⟨246, true, (16699/125000)⟩, ⟨236, true, (23263/200000)⟩, ⟨146, false, (632211/1000000)⟩, ⟨17, true, (242129/1000000)⟩, ⟨16, true, (32063/250000)⟩, ⟨479, true, (23399/250000)⟩, ⟨569, true, (319017/1000000)⟩, ⟨279, false, (60419/100000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨246, true, (16699/125000)⟩, ⟨236, true, (23263/200000)⟩, ⟨146, false, (632211/1000000)⟩, ⟨17, true, (242129/1000000)⟩, ⟨16, true, (32063/250000)⟩, ⟨569, true, (319017/1000000)⟩, ⟨279, false, (60419/100000)⟩, ⟨247, true, (19707/125000)⟩, ⟨237, true, (82729/250000)⟩, ⟨167, true, (96703/500000)⟩, ⟨467, true, (11059/100000)⟩, ⟨146, true, (485973/1000000)⟩, ⟨234, true, (15101/50000)⟩, ⟨279, true, (393421/1000000)⟩, ⟨125, true, (512847/1000000)⟩, ⟨27, true, (316321/1000000)⟩, ⟨25, true, (417309/1000000)⟩, ⟨14, false, (340649/500000)⟩, ⟨39, true, (303679/1000000)⟩, ⟨136, true, (200691/1000000)⟩, ⟨369, true, (53931/250000)⟩, ⟨37, true, (278441/1000000)⟩, ⟨46, true, (109143/500000)⟩, ⟨149, true, (101383/1000000)⟩, ⟨129, true, (11061/100000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 19, 20, 22, 25, 26, 28, 29, 33, 36, 37, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 35, [12, 28], ⟨346, true, (248627/1000000)⟩⟩, ⟨.polynomial 37, [52, 11], ⟨249, true, (17761/25000)⟩⟩, ⟨.polynomial 0, [61, 60, 3], ⟨23, true, (60463/200000)⟩⟩, ⟨.polynomial 38, [62, 25, 3], ⟨24, true, (222439/500000)⟩⟩, ⟨.polynomial 41, [61, 7, 44], ⟨14, true, (428129/1000000)⟩⟩, ⟨.polynomial 42, [13, 58, 51], ⟨235, true, (129229/250000)⟩⟩, ⟨.polynomial 66, [7, 58, 25], ⟨123, true, (205003/500000)⟩⟩, ⟨.polynomial 67, [8, 57, 27], ⟨239, true, (425039/1000000)⟩⟩]
def state59 : List Endpoint := [⟨239, true, (425039/1000000)⟩, ⟨123, true, (205003/500000)⟩, ⟨235, true, (129229/250000)⟩, ⟨14, true, (428129/1000000)⟩, ⟨24, true, (222439/500000)⟩, ⟨23, true, (60463/200000)⟩, ⟨249, true, (17761/25000)⟩, ⟨346, true, (248627/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 76, [8, 60, 19], ⟨124, true, (142513/200000)⟩⟩, ⟨.polynomial 45, [63, 59, 14], ⟨259, true, (505017/1000000)⟩⟩, ⟨.polynomial 46, [62, 61, 19], ⟨127, true, (189703/500000)⟩⟩, ⟨.polynomial 47, [54, 21, 49], ⟨456, true, (29659/100000)⟩⟩, ⟨.polynomial 68, [8, 36, 72, 10, 43], ⟨29, true, (65761/500000)⟩⟩, ⟨.polynomial 77, [21, 63, 5, 64, 19], ⟨236, true, (2909/25000)⟩⟩, ⟨.polynomial 73, [21, 64, 12, 65, 20], ⟨246, true, (133621/1000000)⟩⟩, ⟨.polynomial 7, [11, 55, 72, 6, 32], ⟨247, true, (31599/200000)⟩⟩]
def state60 : List Endpoint := [⟨247, true, (31599/200000)⟩, ⟨246, true, (133621/1000000)⟩, ⟨236, true, (2909/25000)⟩, ⟨29, true, (65761/500000)⟩, ⟨456, true, (29659/100000)⟩, ⟨127, true, (189703/500000)⟩, ⟨259, true, (505017/1000000)⟩, ⟨124, true, (142513/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 74, [0, 39, 14, 56, 47], ⟨479, true, (11707/125000)⟩⟩, ⟨.polynomial 50, [66, 27, 16, 57, 19], ⟨347, true, (22163/200000)⟩⟩, ⟨.polynomial 51, [78, 67, 13, 11, 49], ⟨13, true, (122651/500000)⟩⟩, ⟨.polynomial 9, [79, 42, 75, 10, 36], ⟨129, true, (111107/1000000)⟩⟩, ⟨.polynomial 10, [18, 59, 0, 61, 49], ⟨149, true, (101467/1000000)⟩⟩, ⟨.polynomial 14, [73, 42, 72, 2, 10, 79, 57], ⟨167, true, (193797/1000000)⟩⟩, ⟨.polynomial 15, [73, 40, 35, 80, 72, 43, 58], ⟨679, true, (20933/100000)⟩⟩, ⟨.polynomial 17, [35, 27, 72, 82, 14, 81, 55], ⟨46, true, (218903/1000000)⟩⟩]
def state61 : List Endpoint := [⟨46, true, (218903/1000000)⟩, ⟨679, true, (20933/100000)⟩, ⟨167, true, (193797/1000000)⟩, ⟨149, true, (101467/1000000)⟩, ⟨129, true, (111107/1000000)⟩, ⟨13, true, (122651/500000)⟩, ⟨347, true, (22163/200000)⟩, ⟨479, true, (11707/125000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 53, [18, 28, 71, 83, 38, 82, 56], ⟨56, true, (5813/25000)⟩⟩, ⟨.polynomial 54, [70, 84, 14, 83, 33, 29, 57], ⟨67, true, (16359/125000)⟩⟩, ⟨.polynomial 55, [5, 85, 6, 2, 24, 30, 57], ⟨69, true, (142469/1000000)⟩⟩, ⟨.polynomial 18, [39, 30, 76, 42, 20, 84, 58], ⟨37, true, (56021/200000)⟩⟩, ⟨.polynomial 57, [86, 26, 1, 40, 46, 13, 63], ⟨369, true, (216923/1000000)⟩⟩, ⟨.polynomial 58, [73, 79, 40, 19, 17, 9, 59], ⟨156, true, (82677/250000)⟩⟩, ⟨.polynomial 20, [21, 88, 25, 16, 90, 29, 65], ⟨136, true, (807/4000)⟩⟩, ⟨.polynomial 71, [28, 10, 23, 26, 18, 80, 62], ⟨39, true, (38287/125000)⟩⟩]
def state62 : List Endpoint := [⟨39, true, (38287/125000)⟩, ⟨136, true, (807/4000)⟩, ⟨156, true, (82677/250000)⟩, ⟨369, true, (216923/1000000)⟩, ⟨37, true, (56021/200000)⟩, ⟨69, true, (142469/1000000)⟩, ⟨67, true, (16359/125000)⟩, ⟨56, true, (5813/25000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 59, [48, 72, 85, 27, 47, 76, 63], ⟨57, true, (134277/1000000)⟩⟩, ⟨.polynomial 61, [92, 91, 19], ⟨23, true, (7559/25000)⟩⟩, ⟨.polynomial 62, [30, 59, 65], ⟨14, false, (680617/1000000)⟩⟩, ⟨.polynomial 21, [94, 11, 20], ⟨24, true, (111381/250000)⟩⟩, ⟨.polynomial 22, [95, 11, 90], ⟨25, true, (10463/25000)⟩⟩, ⟨.polynomial 63, [96, 11, 88], ⟨27, true, (39609/125000)⟩⟩, ⟨.polynomial 65, [24, 88, 9], ⟨239, true, (426283/1000000)⟩⟩, ⟨.polynomial 72, [69, 29, 65], ⟨245, false, (310239/500000)⟩⟩]
def state63 : List Endpoint := [⟨245, false, (310239/500000)⟩, ⟨239, true, (426283/1000000)⟩, ⟨27, true, (39609/125000)⟩, ⟨25, true, (10463/25000)⟩, ⟨24, true, (111381/250000)⟩, ⟨14, false, (680617/1000000)⟩, ⟨23, true, (7559/25000)⟩, ⟨57, true, (134277/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨245, false, (310239/500000)⟩, ⟨239, true, (426283/1000000)⟩, ⟨27, true, (39609/125000)⟩, ⟨25, true, (10463/25000)⟩, ⟨24, true, (111381/250000)⟩, ⟨14, false, (680617/1000000)⟩, ⟨23, true, (7559/25000)⟩, ⟨57, true, (134277/1000000)⟩, ⟨39, true, (38287/125000)⟩, ⟨136, true, (807/4000)⟩, ⟨156, true, (82677/250000)⟩, ⟨369, true, (216923/1000000)⟩, ⟨37, true, (56021/200000)⟩, ⟨46, true, (218903/1000000)⟩, ⟨679, true, (20933/100000)⟩, ⟨167, true, (193797/1000000)⟩, ⟨149, true, (101467/1000000)⟩, ⟨129, true, (111107/1000000)⟩, ⟨347, true, (22163/200000)⟩, ⟨479, true, (11707/125000)⟩, ⟨247, true, (31599/200000)⟩, ⟨246, true, (133621/1000000)⟩, ⟨236, true, (2909/25000)⟩, ⟨29, true, (65761/500000)⟩, ⟨259, true, (505017/1000000)⟩, ⟨235, true, (129229/250000)⟩, ⟨14, true, (428129/1000000)⟩, ⟨249, true, (17761/25000)⟩, ⟨17, true, (242129/1000000)⟩, ⟨237, true, (82729/250000)⟩, ⟨467, true, (11059/100000)⟩, ⟨146, true, (485973/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 30, 34, 35, 38, 43, 48, 50, 51, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 78, [21, 59, 31], ⟨124, true, (356297/500000)⟩⟩, ⟨.polynomial 26, [62, 60, 11], ⟨125, true, (129177/250000)⟩⟩, ⟨.polynomial 28, [61, 60, 17], ⟨127, true, (379797/1000000)⟩⟩, ⟨.polynomial 29, [61, 60, 17], ⟨279, true, (39533/100000)⟩⟩, ⟨.polynomial 75, [34, 23, 18], ⟨469, true, (51697/125000)⟩⟩, ⟨.polynomial 79, [34, 39], ⟨278, true, (25037/100000)⟩⟩, ⟨.polynomial 31, [12], ⟨234, true, (7559/25000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [50, 29, 72, 73, 33, 6, 63], ⟨146, true, (487251/1000000)⟩⟩]
def state64 : List Endpoint := [⟨146, true, (487251/1000000)⟩, ⟨234, true, (7559/25000)⟩, ⟨278, true, (25037/100000)⟩, ⟨469, true, (51697/125000)⟩, ⟨279, true, (39533/100000)⟩, ⟨127, true, (379797/1000000)⟩, ⟨125, true, (129177/250000)⟩, ⟨124, true, (356297/500000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [51, 30, 73, 74, 72, 28, 26], ⟨467, true, (110769/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [52, 31, 74, 75, 37, 6, 61], ⟨167, true, (97289/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [51, 60, 17, 74, 16, 3, 35], ⟨237, true, (165639/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [16, 58, 39, 75, 15, 10], ⟨247, true, (79123/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [17, 59, 40, 76, 35, 49, 29], ⟨279, false, (150953/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [13, 63, 73, 1, 30, 29, 59], ⟨179, true, (96983/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [52, 6, 73, 35, 38, 62, 60], ⟨569, true, (322043/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [53, 62, 12, 3, 42, 31], ⟨479, true, (937/10000)⟩⟩]
def state65 : List Endpoint := [⟨479, true, (937/10000)⟩, ⟨569, true, (322043/1000000)⟩, ⟨179, true, (96983/1000000)⟩, ⟨279, false, (150953/250000)⟩, ⟨247, true, (79123/500000)⟩, ⟨237, true, (165639/500000)⟩, ⟨167, true, (97289/500000)⟩, ⟨467, true, (110769/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [53, 11, 73, 37, 83, 42, 79], ⟨16, true, (64279/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [54, 1, 13, 5, 84, 43, 80], ⟨17, true, (48831/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [5, 32, 75, 76, 7, 19], ⟨236, true, (2917/25000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [6, 33, 76, 77, 7, 46], ⟨246, true, (33449/250000)⟩⟩, ⟨.polynomial 35, [13, 55], ⟨346, true, (248907/1000000)⟩⟩, ⟨.polynomial 37, [79, 12], ⟨249, true, (710619/1000000)⟩⟩, ⟨.polynomial 38, [88, 35, 2], ⟨24, true, (445699/1000000)⟩⟩, ⟨.polynomial 41, [87, 5, 70], ⟨14, true, (86031/200000)⟩⟩]
def state66 : List Endpoint := [⟨14, true, (86031/200000)⟩, ⟨24, true, (445699/1000000)⟩, ⟨249, true, (710619/1000000)⟩, ⟨346, true, (248907/1000000)⟩, ⟨246, true, (33449/250000)⟩, ⟨236, true, (2917/25000)⟩, ⟨17, true, (48831/200000)⟩, ⟨16, true, (64279/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 42, [13, 84, 77], ⟨235, true, (258639/500000)⟩⟩, ⟨.polynomial 66, [6, 84, 34], ⟨123, true, (41143/100000)⟩⟩, ⟨.polynomial 67, [7, 83, 37], ⟨239, true, (426603/1000000)⟩⟩, ⟨.polynomial 76, [7, 86, 19], ⟨124, true, (714047/1000000)⟩⟩, ⟨.polynomial 80, [88, 22, 72], ⟨258, true, (43637/100000)⟩⟩, ⟨.polynomial 45, [90, 86, 14], ⟨259, true, (508043/1000000)⟩⟩, ⟨.polynomial 46, [89, 88, 20], ⟨127, true, (190289/500000)⟩⟩, ⟨.polynomial 47, [81, 22, 76], ⟨456, true, (296769/1000000)⟩⟩]
def state67 : List Endpoint := [⟨456, true, (296769/1000000)⟩, ⟨127, true, (190289/500000)⟩, ⟨259, true, (508043/1000000)⟩, ⟨258, true, (43637/100000)⟩, ⟨124, true, (714047/1000000)⟩, ⟨239, true, (426603/1000000)⟩, ⟨123, true, (41143/100000)⟩, ⟨235, true, (258639/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨456, true, (296769/1000000)⟩, ⟨127, true, (190289/500000)⟩, ⟨259, true, (508043/1000000)⟩, ⟨258, true, (43637/100000)⟩, ⟨124, true, (714047/1000000)⟩, ⟨239, true, (426603/1000000)⟩, ⟨123, true, (41143/100000)⟩, ⟨235, true, (258639/500000)⟩, ⟨14, true, (86031/200000)⟩, ⟨24, true, (445699/1000000)⟩, ⟨249, true, (710619/1000000)⟩, ⟨346, true, (248907/1000000)⟩, ⟨17, true, (48831/200000)⟩, ⟨16, true, (64279/500000)⟩, ⟨179, true, (96983/1000000)⟩, ⟨279, false, (150953/250000)⟩, ⟨247, true, (79123/500000)⟩, ⟨237, true, (165639/500000)⟩, ⟨467, true, (110769/1000000)⟩, ⟨146, true, (487251/1000000)⟩, ⟨234, true, (7559/25000)⟩, ⟨279, true, (39533/100000)⟩, ⟨125, true, (129177/250000)⟩, ⟨27, true, (39609/125000)⟩, ⟨25, true, (10463/25000)⟩, ⟨14, false, (680617/1000000)⟩, ⟨39, true, (38287/125000)⟩, ⟨37, true, (56021/200000)⟩, ⟨149, true, (101467/1000000)⟩, ⟨129, true, (111107/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 18, 19, 20, 21, 23, 24, 25, 28, 30, 34, 35, 37, 40, 44, 48, 49, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 68, [9, 29, 63, 10, 36], ⟨29, true, (65949/500000)⟩⟩, ⟨.polynomial 77, [18, 54, 6, 55, 16], ⟨236, true, (116729/1000000)⟩⟩, ⟨.polynomial 73, [18, 55, 12, 56, 17], ⟨246, true, (133823/1000000)⟩⟩, ⟨.polynomial 7, [12, 46, 63, 7, 28], ⟨247, true, (39617/250000)⟩⟩, ⟨.polynomial 74, [0, 32, 14, 47, 40], ⟨479, true, (5859/62500)⟩⟩, ⟨.polynomial 51, [68, 57, 13, 11, 41], ⟨13, true, (246949/1000000)⟩⟩, ⟨.polynomial 9, [69, 34, 65, 10, 31], ⟨129, true, (13929/125000)⟩⟩, ⟨.polynomial 10, [17, 49, 0, 51, 41], ⟨149, true, (101529/1000000)⟩⟩]
def state68 : List Endpoint := [⟨149, true, (101529/1000000)⟩, ⟨129, true, (13929/125000)⟩, ⟨13, true, (246949/1000000)⟩, ⟨479, true, (5859/62500)⟩, ⟨247, true, (39617/250000)⟩, ⟨246, true, (133823/1000000)⟩, ⟨236, true, (116729/1000000)⟩, ⟨29, true, (65949/500000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 14, [63, 35, 62, 2, 9, 69, 49], ⟨167, true, (194759/1000000)⟩⟩, ⟨.polynomial 15, [63, 35, 30, 70, 62, 36, 50], ⟨679, true, (210659/1000000)⟩⟩, ⟨.polynomial 17, [30, 23, 62, 72, 14, 71, 47], ⟨46, true, (109659/500000)⟩⟩, ⟨.polynomial 53, [18, 24, 61, 73, 33, 72, 48], ⟨56, true, (116687/500000)⟩⟩, ⟨.polynomial 54, [60, 74, 13, 73, 29, 25, 49], ⟨67, true, (131261/1000000)⟩⟩, ⟨.polynomial 55, [5, 75, 6, 2, 23, 26, 49], ⟨69, true, (35721/250000)⟩⟩, ⟨.polynomial 57, [75, 24, 0, 34, 40, 11, 54], ⟨369, true, (54449/250000)⟩⟩, ⟨.polynomial 20, [19, 76, 23, 13, 78, 26, 55], ⟨136, true, (202559/1000000)⟩⟩]
def state69 : List Endpoint := [⟨136, true, (202559/1000000)⟩, ⟨369, true, (54449/250000)⟩, ⟨69, true, (35721/250000)⟩, ⟨67, true, (131261/1000000)⟩, ⟨56, true, (116687/500000)⟩, ⟨46, true, (109659/500000)⟩, ⟨679, true, (210659/1000000)⟩, ⟨167, true, (194759/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 59, [40, 59, 72, 24, 39, 63, 52], ⟨57, true, (67349/500000)⟩⟩, ⟨.polynomial 81, [26, 59, 25, 19, 47, 48, 53], ⟨59, true, (56471/250000)⟩⟩, ⟨.polynomial 60, [27, 32, 26, 39, 81, 13, 54], ⟨79, true, (253277/1000000)⟩⟩, ⟨.polynomial 61, [81, 80, 17], ⟨23, true, (302729/1000000)⟩⟩, ⟨.polynomial 61, [61, 81, 18], ⟨26, false, (111839/500000)⟩⟩, ⟨.polynomial 62, [30, 51, 57], ⟨14, false, (169949/250000)⟩⟩, ⟨.polynomial 21, [84, 11, 19], ⟨24, true, (446141/1000000)⟩⟩, ⟨.polynomial 22, [85, 11, 80], ⟨25, true, (209687/500000)⟩⟩]
def state70 : List Endpoint := [⟨25, true, (209687/500000)⟩, ⟨24, true, (446141/1000000)⟩, ⟨14, false, (169949/250000)⟩, ⟨26, false, (111839/500000)⟩, ⟨23, true, (302729/1000000)⟩, ⟨79, true, (253277/1000000)⟩, ⟨59, true, (56471/250000)⟩, ⟨57, true, (67349/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 63, [86, 11, 78], ⟨27, true, (317261/1000000)⟩⟩, ⟨.polynomial 64, [85, 6, 20], ⟨49, true, (440021/1000000)⟩⟩, ⟨.polynomial 82, [46, 58, 77], ⟨248, true, (3659/25000)⟩⟩, ⟨.polynomial 65, [25, 80, 12], ⟨239, true, (17101/40000)⟩⟩, ⟨.polynomial 78, [25, 83, 47], ⟨124, true, (357037/500000)⟩⟩, ⟨.polynomial 28, [84, 83, 20], ⟨127, true, (380759/1000000)⟩⟩, ⟨.polynomial 29, [84, 83, 20], ⟨279, true, (396659/1000000)⟩⟩, ⟨.polynomial 75, [49, 26, 21], ⟨469, true, (103793/250000)⟩⟩]
def state71 : List Endpoint := [⟨469, true, (103793/250000)⟩, ⟨279, true, (396659/1000000)⟩, ⟨127, true, (380759/1000000)⟩, ⟨124, true, (357037/500000)⟩, ⟨239, true, (17101/40000)⟩, ⟨248, true, (3659/25000)⟩, ⟨49, true, (440021/1000000)⟩, ⟨27, true, (317261/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨469, true, (103793/250000)⟩, ⟨279, true, (396659/1000000)⟩, ⟨127, true, (380759/1000000)⟩, ⟨124, true, (357037/500000)⟩, ⟨239, true, (17101/40000)⟩, ⟨248, true, (3659/25000)⟩, ⟨49, true, (440021/1000000)⟩, ⟨27, true, (317261/1000000)⟩, ⟨25, true, (209687/500000)⟩, ⟨24, true, (446141/1000000)⟩, ⟨14, false, (169949/250000)⟩, ⟨26, false, (111839/500000)⟩, ⟨23, true, (302729/1000000)⟩, ⟨59, true, (56471/250000)⟩, ⟨57, true, (67349/500000)⟩, ⟨136, true, (202559/1000000)⟩, ⟨679, true, (210659/1000000)⟩, ⟨149, true, (101529/1000000)⟩, ⟨129, true, (13929/125000)⟩, ⟨13, true, (246949/1000000)⟩, ⟨246, true, (133823/1000000)⟩, ⟨236, true, (116729/1000000)⟩, ⟨29, true, (65949/500000)⟩, ⟨456, true, (296769/1000000)⟩, ⟨259, true, (508043/1000000)⟩, ⟨258, true, (43637/100000)⟩, ⟨235, true, (258639/500000)⟩, ⟨14, true, (86031/200000)⟩, ⟨249, true, (710619/1000000)⟩, ⟨17, true, (48831/200000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 22, 24, 25, 26, 29, 30, 31, 32, 34, 35, 39, 40, 42, 44, 65, 66, 67, 68, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 31, [12], ⟨234, true, (302729/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [37, 22, 55, 56, 28, 4, 46], ⟨146, true, (488117/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [37, 43, 16, 55, 14, 1, 28], ⟨237, true, (165823/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [13, 41, 32, 56, 12, 6], ⟨247, true, (39681/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [14, 42, 33, 57, 26, 36, 22], ⟨279, false, (603387/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [39, 48, 54, 2, 10, 49, 45], ⟨478, true, (9959/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [39, 4, 54, 26, 30, 45, 43], ⟨569, true, (40517/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [40, 45, 9, 3, 35, 24], ⟨479, true, (18757/200000)⟩⟩]
def state72 : List Endpoint := [⟨479, true, (18757/200000)⟩, ⟨569, true, (40517/125000)⟩, ⟨478, true, (9959/100000)⟩, ⟨279, false, (603387/1000000)⟩, ⟨247, true, (39681/250000)⟩, ⟨237, true, (165823/500000)⟩, ⟨146, true, (488117/1000000)⟩, ⟨234, true, (302729/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [41, 46, 10, 4, 32, 47, 45], ⟨579, true, (137037/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [41, 9, 55, 29, 65, 36, 61], ⟨16, true, (128773/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [42, 2, 11, 6, 66, 37, 62], ⟨17, true, (12279/50000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [42, 4, 57, 61, 44, 53, 28], ⟨146, false, (632193/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [7, 28, 58, 59, 9, 16], ⟨236, true, (11701/100000)⟩⟩]
def state73 : List Endpoint := [⟨236, true, (11701/100000)⟩, ⟨146, false, (632193/1000000)⟩, ⟨17, true, (12279/50000)⟩, ⟨16, true, (128773/1000000)⟩, ⟨579, true, (137037/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-302729/1000000),[])]
def factor1 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-209687/500000),[])]
def factor2 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-246949/1000000),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-440021/1000000),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[0]), ((-86031/200000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-56471/250000),[])]
def factor7 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-302729/1000000),[])]
def factor10 : Polynomial := [(1,[2]), (-1,[1]), ((-258639/500000),[])]
def factor11 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-43637/100000),[])]
def factor12 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-710619/1000000),[])]
def factor13 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-508043/1000000),[])]
def factor14 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6]), ((111839/500000),[])]
def factor17 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-11701/100000),[])]
def factor18 : Polynomial := [(-1,[2, 7]), (1,[1, 7]), ((247407/1000000),[])]
def factor19 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((703231/1000000),[]), (1,[3, 6])]
def factor20 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-40517/125000),[])]
def factor21 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-128773/1000000),[])]
def factor22 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-202559/1000000),[])]
def factor23 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-317261/1000000),[])]
def factor24 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-165823/500000),[])]
def factor25 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-9959/100000),[])]
def factor26 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-137037/1000000),[])]
def factor27 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-12279/50000),[])]
def factor28 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6]), ((632193/1000000),[])]
def factor34 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor35 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
theorem coordinateFactors_hold (_p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state73, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (302729/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((302729/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨25, true, (209687/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((209687/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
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
  · have he := hb (⟨13, true, (246949/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((246949/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (440021/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((440021/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (86031/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((86031/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (56471/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((56471/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨234, true, (302729/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((302729/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (258639/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((258639/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨258, true, (43637/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((43637/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (710619/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((710619/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (508043/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((508043/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨26, false, (111839/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,6)) ≤ (((111839/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (11701/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((11701/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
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
  · have he := hb (⟨456, true, (296769/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((296769/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (40517/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((40517/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (128773/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((128773/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (202559/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((202559/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨27, true, (317261/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((317261/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (165823/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((165823/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (9959/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((9959/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (137037/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((137037/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (12279/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((12279/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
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
  · have he := hb (⟨146, false, (632193/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,6)) ≤ (((632193/1000000):ℚ):ℝ) at he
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

def terminalBox : Box := [((40969/100000),(22317/50000)), ((196013/1000000),(12231/50000)), ((794641/1000000),(174859/200000)), ((230519/500000),(164889/200000)), ((375107/500000),(220/251)), ((832191/1000000),(215833/250000)), ((289013/1000000),(164011/500000)), ((172509/1000000),(197457/1000000)), ((582753/1000000),(782981/1000000)), ((265013/500000),(47911/62500)), ((8641/10000),1), ((34167/250000),(138031/250000)), ((196013/1000000),(322293/1000000)), ((975823/1000000),1)]

def box0 : Box := [((100509/250000),(31657/55000)), ((196013/1000000),(350541/1000000)), ((649459/1000000),(220/251)), ((23343/55000),(220/251)), ((470129/1000000),(220/251)), ((341891/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((844821/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(100509/250000)⟩, ⟨0,1,false,(350541/1000000)⟩, ⟨0,2,true,(649459/1000000)⟩, ⟨1,4,true,(470129/1000000)⟩, ⟨2,1,true,(196013/1000000)⟩, ⟨2,5,true,(33367/50000)⟩, ⟨3,5,true,(341891/500000)⟩, ⟨4,13,true,(844821/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((100509/250000),(22317/50000)), ((196013/1000000),(350541/1000000)), ((713291/1000000),(220/251)), ((3559/8000),(220/251)), ((501261/1000000),(220/251)), ((832191/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((34167/250000),(31657/55000)), ((196013/1000000),(498739/1000000)), ((844821/1000000),1)]
def cutGroup1 : List Cut := [⟨5,0,false,(22317/50000)⟩, ⟨5,5,true,(832191/1000000)⟩, ⟨6,4,true,(501261/1000000)⟩, ⟨6,12,false,(498739/1000000)⟩, ⟨7,12,true,(196013/1000000)⟩, ⟨8,11,true,(34167/250000)⟩, ⟨9,3,true,(3559/8000)⟩, ⟨10,2,true,(713291/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((100509/250000),(22317/50000)), ((196013/1000000),(350541/1000000)), ((713291/1000000),(174859/200000)), ((230519/500000),(220/251)), ((88007/125000),(220/251)), ((832191/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((8641/10000),1), ((34167/250000),(31657/55000)), ((196013/1000000),(92113/250000)), ((220967/250000),1)]
def cutGroup2 : List Cut := [⟨11,10,true,(6741/10000)⟩, ⟨12,12,false,(6342/15625)⟩, ⟨12,13,true,(220967/250000)⟩, ⟨13,4,true,(88007/125000)⟩, ⟨13,12,false,(92113/250000)⟩, ⟨14,2,false,(174859/200000)⟩, ⟨14,3,true,(230519/500000)⟩, ⟨14,10,true,(8641/10000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((100509/250000),(22317/50000)), ((196013/1000000),(350541/1000000)), ((713291/1000000),(174859/200000)), ((230519/500000),(220/251)), ((375107/500000),(220/251)), ((832191/1000000),(215833/250000)), ((31/251),(399609/500000)), ((172509/1000000),(42627/62500)), ((31/251),(220/251)), ((31/251),(220/251)), ((8641/10000),1), ((34167/250000),(138031/250000)), ((196013/1000000),(322293/1000000)), ((975823/1000000),1)]
def cutGroup3 : List Cut := [⟨14,11,false,(138031/250000)⟩, ⟨15,4,true,(375107/500000)⟩, ⟨15,5,false,(215833/250000)⟩, ⟨15,12,false,(322293/1000000)⟩, ⟨15,13,true,(975823/1000000)⟩, ⟨16,6,false,(399609/500000)⟩, ⟨17,7,true,(172509/1000000)⟩, ⟨18,7,false,(42627/62500)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((100509/250000),(22317/50000)), ((196013/1000000),(350541/1000000)), ((713291/1000000),(174859/200000)), ((230519/500000),(214069/250000)), ((375107/500000),(220/251)), ((832191/1000000),(215833/250000)), ((139577/500000),(464971/1000000)), ((172509/1000000),(88999/250000)), ((23311/62500),(220/251)), ((9779/20000),(220/251)), ((8641/10000),1), ((34167/250000),(138031/250000)), ((196013/1000000),(322293/1000000)), ((975823/1000000),1)]
def cutGroup4 : List Cut := [⟨19,3,false,(214069/250000)⟩, ⟨19,6,false,(583091/1000000)⟩, ⟨20,7,false,(523667/1000000)⟩, ⟨21,6,true,(139577/500000)⟩, ⟨22,6,false,(464971/1000000)⟩, ⟨22,7,false,(88999/250000)⟩, ⟨23,8,true,(23311/62500)⟩, ⟨24,9,true,(9779/20000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((40969/100000),(22317/50000)), ((196013/1000000),(350541/1000000)), ((794641/1000000),(174859/200000)), ((230519/500000),(214069/250000)), ((375107/500000),(220/251)), ((832191/1000000),(215833/250000)), ((139577/500000),(164011/500000)), ((172509/1000000),(197457/1000000)), ((532369/1000000),(867037/1000000)), ((9779/20000),(47911/62500)), ((8641/10000),1), ((34167/250000),(138031/250000)), ((196013/1000000),(322293/1000000)), ((975823/1000000),1)]
def cutGroup5 : List Cut := [⟨25,8,false,(867037/1000000)⟩, ⟨26,9,false,(399309/500000)⟩, ⟨27,8,true,(532369/1000000)⟩, ⟨28,9,false,(47911/62500)⟩, ⟨29,0,true,(40969/100000)⟩, ⟨29,2,true,(794641/1000000)⟩, ⟨29,6,false,(164011/500000)⟩, ⟨29,7,false,(197457/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨30,1,false,(71407/250000)⟩, ⟨31,1,false,(12231/50000)⟩, ⟨31,6,true,(289013/1000000)⟩, ⟨32,8,false,(782981/1000000)⟩, ⟨33,3,false,(164889/200000)⟩, ⟨34,9,true,(265013/500000)⟩, ⟨35,8,true,(582753/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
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
  exact hbox

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state73, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor36.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor36 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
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
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  exact coordinate_false p hs hstate73

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rpmmpp
