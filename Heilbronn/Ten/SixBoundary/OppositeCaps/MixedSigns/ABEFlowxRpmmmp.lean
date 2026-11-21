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

/-! The scalar contradiction of the AB/EF route rpmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rpmmmp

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

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (0,8,7) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,0) true, Bracket.fact (5,6,2) true, Bracket.fact (7,8,2) false, Bracket.fact (6,8,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (6,8,0) true, Bracket.fact (4,6,1) false, Bracket.fact (4,6,0) false, Bracket.fact (4,6,9) false, Bracket.fact (7,2,1) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,3) true, Bracket.fact (5,6,3) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (6,8,0) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (5,6,3) true) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨2, .central false, .hull 3, .hull 6, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central false, .hull 3, false, false⟩, ⟨0, .hull 4, .central false, .hull 2, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨0, .hull 3, .central false, .hull 2, false, true⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (5,6,2) true) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,8,5) true) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 2, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩]) ht8 (by rfl)
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,0) true) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (0,4,7) true) :: tb18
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

def seeds : List Endpoint := [⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (279/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((31657/55000))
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
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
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
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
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
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,4,1⟩
def clause : Clause := [[(-1,[23, 14]), (1,[24, 13]), (-1,[12, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,4,7⟩
def clause : Clause := [[(-1,[23, 47]), (1,[24, 37]), (-1,[27, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,4,9⟩
def clause : Clause := [[(-1,[23, 49]), (1,[24, 39]), (-1,[29, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,2,3,5,6⟩
def clause : Clause := [[(1,[23, 56]), (-1,[25, 36]), (-1,[26, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(-1,[27, 147]), (-1,[47, 127]), (1,[17, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 3 2 5 1 6
def clause : Clause := [[(-1,[125, 36]), (1,[156, 23]), (-1,[126, 35]), (-1,[256, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 1 6 7
def clause : Clause := [[(-1,[126, 37]), (1,[167, 23]), (-1,[267, 13]), (-1,[127, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 3 2 1 6 9
def clause : Clause := [[(-1,[126, 39]), (1,[169, 23]), (-1,[269, 13]), (-1,[129, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (-1,[124, 36]), (1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 7 2 3 4 1
def clause : Clause := [[(-1,[234, 17]), (-1,[134, 27]), (1,[124, 37]), (-1,[123, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 9 2 3 4 1
def clause : Clause := [[(-1,[234, 19]), (-1,[134, 29]), (1,[124, 39]), (-1,[123, 49])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (-1,[469, 12]), (1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 4 2 1 6 9
def clause : Clause := [[(-1,[126, 349]), (-1,[169, 234]), (-1,[269, 134]), (1,[129, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 6 0 2 4 1
def clause : Clause := [[(1,[24, 136]), (-1,[124, 36]), (-1,[14, 236]), (-1,[12, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 0 2 7 9
def clause : Clause := [[(-1,[27, 149]), (-1,[279, 14]), (1,[79, 124]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.supportPent (2,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[(2,3,4)]),(-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [((249/1000),[]), (-1,[(2,3,8)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := earSupportTerms (1,4,3,6,0) false (1585081/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨2,0,3,4,6⟩
def clause : Clause := [[(-1,[23, 246]), (1,[24, 236]), (-1,[26, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(1,[246, 169]), (-1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 0 6 2 3 5 1
def clause : Clause := [[(-1,[235, 16]), (-1,[135, 26]), (-1,[125, 36]), (1,[123, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (1,[249, 57]), (-1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,2,3,6)
def clause : Clause := [[(1,[23]), (-1,[36]), (-1,[26]), (-1,[236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(-1,[14]), (1,[16]), (-1,[46]), (1,[146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨0,2,3,6,7⟩
def clause : Clause := [[(1,[23, 67]), (-1,[26, 37]), (-1,[27, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [[(-1,[26]), (-1,[67]), (1,[27]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.supportPent (0,9,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.supportPent (1,9,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨7,4,1,6,9⟩
def clause : Clause := [[(-1,[147, 679]), (-1,[467, 179]), (1,[479, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 5 7 0 2 3 9
def clause : Clause := [[(-1,[23, 579]), (1,[239, 57]), (-1,[39, 257]), (-1,[29, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.supportPent (2,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (2,3,4,8)
def clause : Clause := [[(-1,[234]), (1,[248]), (1,[238]), (-1,[348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C36.terms (by simpa [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.1) (by decide +kernel),
    signed_clause hs C37.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 1) (by decide) hO
      change sarea (W 2) (W 3) (W 8) < 249/1000 at hcap
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 1 4 3 6 0 false (651/1000) (38/125) (38/125) (1585081/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (1,4,3) false (651/1000) (23343/55000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (1,4,3) false (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 1 4 3 true
              [(-1,[5]), (-1,[2, 3]), (1,[2, 5])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,3,6) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,6,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,6,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,9,5,7,2) false (by decide +kernel) (by decide +kernel),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,9,5,7,2) false (by decide +kernel) (by decide +kernel),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [16, 61, 56], ⟨236, false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [9, 42, 27], ⟨247, false, (63/125)⟩⟩, ⟨.polynomial 2, [5, 42, 38], ⟨169, false, (194791/500000)⟩⟩, ⟨.polynomial 3, [67, 58, 65, 61, 18], ⟨13, true, (9167/62500)⟩⟩, ⟨.polynomial 4, [68, 58, 64, 62, 19], ⟨37, true, (8699/62500)⟩⟩, ⟨.polynomial 5, [69, 58, 64, 63, 20], ⟨39, true, (26799/125000)⟩⟩, ⟨.polynomial 6, [69, 62, 67, 63, 22], ⟨56, true, (75469/500000)⟩⟩, ⟨.polynomial 7, [71, 53, 69, 56, 17], ⟨24, true, (153241/500000)⟩⟩]
def state0 : List Endpoint := [⟨24, true, (153241/500000)⟩, ⟨56, true, (75469/500000)⟩, ⟨39, true, (26799/125000)⟩, ⟨37, true, (8699/62500)⟩, ⟨13, true, (9167/62500)⟩, ⟨169, false, (194791/500000)⟩, ⟨247, false, (63/125)⟩, ⟨236, false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [72, 54, 70, 57, 23], ⟨123, true, (9161/31250)⟩⟩, ⟨.polynomial 8, [0, 54, 56, 55, 13], ⟨234, true, (109379/1000000)⟩⟩, ⟨.polynomial 9, [56, 46, 54, 50, 13], ⟨246, true, (157213/1000000)⟩⟩, ⟨.polynomial 10, [3, 34, 65, 57, 23], ⟨247, true, (123567/1000000)⟩⟩, ⟨.polynomial 11, [58, 32, 50, 39, 17], ⟨149, true, (117951/1000000)⟩⟩, ⟨.polynomial 12, [73, 36, 67, 52, 11], ⟨17, true, (25741/250000)⟩⟩, ⟨.polynomial 13, [57, 70, 54, 71, 56, 10, 30], ⟨156, true, (182411/1000000)⟩⟩, ⟨.polynomial 14, [55, 10, 52, 11, 54, 71, 31], ⟨167, true, (60603/500000)⟩⟩]
def state1 : List Endpoint := [⟨167, true, (60603/500000)⟩, ⟨156, true, (182411/1000000)⟩, ⟨17, true, (25741/250000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨247, true, (123567/1000000)⟩, ⟨246, true, (157213/1000000)⟩, ⟨234, true, (109379/1000000)⟩, ⟨123, true, (9161/31250)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [56, 10, 52, 12, 54, 72, 32], ⟨169, true, (2146/15625)⟩⟩, ⟨.polynomial 16, [7, 68, 51, 78, 63, 73, 27], ⟨46, true, (17301/100000)⟩⟩, ⟨.polynomial 17, [8, 4, 52, 78, 9, 72, 25], ⟨37, true, (179051/1000000)⟩⟩, ⟨.polynomial 18, [9, 69, 53, 78, 10, 72, 26], ⟨39, true, (240017/1000000)⟩⟩, ⟨.polynomial 19, [75, 61, 43, 83, 74, 63, 28], ⟨17, true, (112813/1000000)⟩⟩, ⟨.polynomial 20, [3, 59, 43, 83, 74, 61, 28], ⟨69, true, (114277/1000000)⟩⟩, ⟨.polynomial 21, [62, 53, 5, 12, 58, 56, 25], ⟨346, true, (61303/500000)⟩⟩, ⟨.polynomial 22, [69, 79, 78, 71, 85, 0, 38], ⟨136, true, (36917/250000)⟩⟩]
def state2 : List Endpoint := [⟨136, true, (36917/250000)⟩, ⟨346, true, (61303/500000)⟩, ⟨69, true, (114277/1000000)⟩, ⟨17, true, (112813/1000000)⟩, ⟨39, true, (240017/1000000)⟩, ⟨37, true, (179051/1000000)⟩, ⟨46, true, (17301/100000)⟩, ⟨169, true, (2146/15625)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [84, 11, 59, 79, 83, 47, 31], ⟨79, true, (96751/1000000)⟩⟩, ⟨.polynomial 24, [86, 7, 14], ⟨24, true, (423223/1000000)⟩⟩, ⟨.polynomial 25, [87, 19, 68], ⟨25, true, (168469/500000)⟩⟩, ⟨.polynomial 26, [88, 5, 63], ⟨29, true, (300277/1000000)⟩⟩, ⟨.polynomial 27, [82, 7, 51], ⟨14, true, (298813/1000000)⟩⟩, ⟨.polynomial 28, [83, 4, 50], ⟨49, true, (282751/1000000)⟩⟩, ⟨.polynomial 29, [78, 70, 6], ⟨123, true, (83417/250000)⟩⟩, ⟨.polynomial 30, [19, 66, 52], ⟨249, true, (309567/1000000)⟩⟩]
def state3 : List Endpoint := [⟨249, true, (309567/1000000)⟩, ⟨123, true, (83417/250000)⟩, ⟨49, true, (282751/1000000)⟩, ⟨14, true, (298813/1000000)⟩, ⟨29, true, (300277/1000000)⟩, ⟨25, true, (168469/500000)⟩, ⟨24, true, (423223/1000000)⟩, ⟨79, true, (96751/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [74, 72, 17], ⟨125, true, (368411/1000000)⟩⟩, ⟨.polynomial 32, [73, 70, 17], ⟨127, true, (153603/500000)⟩⟩, ⟨.polynomial 33, [74, 70, 17], ⟨129, true, (20209/62500)⟩⟩, ⟨.polynomial 34, [6, 48], ⟨15, true, (97267/1000000)⟩⟩, ⟨.polynomial 35, [2, 39], ⟨279, true, (134359/1000000)⟩⟩, ⟨.polynomial 36, [101], ⟨234, true, (279/1000)⟩⟩, ⟨.polynomial 37, [], ⟨238, false, (249/1000)⟩⟩, ⟨.polynomial 38, [], ⟨19, false, (249/1000)⟩⟩]
def state4 : List Endpoint := [⟨19, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨279, true, (134359/1000000)⟩, ⟨15, true, (97267/1000000)⟩, ⟨129, true, (20209/62500)⟩, ⟨127, true, (153603/500000)⟩, ⟨125, true, (368411/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [57, 89, 97, 102, 14, 98], ⟨56, true, (163371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,9, true⟩, [58, 90, 98, 103, 14, 22], ⟨69, true, (23187/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,4, true⟩, [59, 91, 99, 104, 58, 5], ⟨246, false, (334013/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [60, 92, 100, 105, 15, 90, 78], ⟨146, true, (102641/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [61, 93, 101, 106, 99, 33, 78], ⟨467, true, (99559/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [62, 94, 102, 107, 10, 13, 76], ⟨156, true, (14103/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [63, 95, 103, 108, 26, 13, 75], ⟨167, true, (28643/200000)⟩⟩]
def state5 : List Endpoint := [⟨167, true, (28643/200000)⟩, ⟨156, true, (14103/62500)⟩, ⟨467, true, (99559/1000000)⟩, ⟨146, true, (102641/250000)⟩, ⟨246, false, (334013/1000000)⟩, ⟨69, true, (23187/200000)⟩, ⟨56, true, (163371/1000000)⟩, ⟨12, false, (249/1000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨167, true, (28643/200000)⟩, ⟨156, true, (14103/62500)⟩, ⟨467, true, (99559/1000000)⟩, ⟨146, true, (102641/250000)⟩, ⟨246, false, (334013/1000000)⟩, ⟨69, true, (23187/200000)⟩, ⟨56, true, (163371/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨279, true, (134359/1000000)⟩, ⟨129, true, (20209/62500)⟩, ⟨127, true, (153603/500000)⟩, ⟨249, true, (309567/1000000)⟩, ⟨123, true, (83417/250000)⟩, ⟨49, true, (282751/1000000)⟩, ⟨14, true, (298813/1000000)⟩, ⟨29, true, (300277/1000000)⟩, ⟨24, true, (423223/1000000)⟩, ⟨136, true, (36917/250000)⟩, ⟨17, true, (112813/1000000)⟩, ⟨37, true, (179051/1000000)⟩, ⟨46, true, (17301/100000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨246, true, (157213/1000000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 22, 24, 27, 29, 30, 35, 37, 45, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 84, 85, 88, 89, 90, 94, 95, 98, 99, 100, 102, 104, 109, 110, 112] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [42, 25, 23, 73, 75, 10], ⟨236, true, (101173/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 0,1, false⟩, [42, 62, 6, 74, 8, 9], ⟨16, false, (3262/15625)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [41, 52, 23, 73, 77, 12, 17], ⟨237, true, (285751/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [42, 53, 24, 74, 22, 69], ⟨247, true, (27597/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [39, 57, 68, 0, 22, 20, 74], ⟨79, true, (9157/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [40, 58, 69, 1, 66, 54, 51], ⟨679, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [40, 9, 69, 31, 18, 30], ⟨169, true, (81987/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [41, 57, 20, 3, 17, 67], ⟨347, true, (48209/500000)⟩⟩]
def state6 : List Endpoint := [⟨347, true, (48209/500000)⟩, ⟨169, true, (81987/500000)⟩, ⟨679, true, (118069/1000000)⟩, ⟨79, true, (9157/62500)⟩, ⟨247, true, (27597/200000)⟩, ⟨237, true, (285751/1000000)⟩, ⟨16, false, (3262/15625)⟩, ⟨236, true, (101173/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 0,4, false⟩, [39, 1, 69, 71, 50, 25, 24], ⟨46, false, (18653/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [40, 2, 70, 72, 75, 23], ⟨246, true, (162151/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [41, 3, 71, 73, 20, 70, 68], ⟨346, true, (121873/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [42, 4, 72, 74, 45, 35], ⟨146, false, (143549/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,9, true⟩, [43, 5, 73, 75, 45, 40], ⟨469, false, (343127/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,6, false⟩, [43, 63, 68, 5, 85, 36, 82], ⟨67, true, (101489/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [2, 14, 16, 64, 80, 4], ⟨247, true, (73297/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [3, 15, 17, 65, 75, 4], ⟨347, true, (113067/1000000)⟩⟩]
def state7 : List Endpoint := [⟨347, true, (113067/1000000)⟩, ⟨247, true, (73297/500000)⟩, ⟨67, true, (101489/1000000)⟩, ⟨469, false, (343127/500000)⟩, ⟨146, false, (143549/250000)⟩, ⟨346, true, (121873/500000)⟩, ⟨246, true, (162151/1000000)⟩, ⟨46, false, (18653/50000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [3, 10, 64, 18, 33, 85, 84], ⟨17, true, (128409/1000000)⟩⟩, ⟨.polynomial 40, [5, 15], ⟨14, false, (330647/500000)⟩⟩, ⟨.polynomial 41, [84, 49], ⟨249, true, (24029/62500)⟩⟩, ⟨.polynomial 0, [92, 91, 18], ⟨23, true, (287173/1000000)⟩⟩, ⟨.polynomial 42, [93, 43, 10], ⟨24, true, (428161/1000000)⟩⟩, ⟨.polynomial 43, [94, 27, 86], ⟨25, true, (349371/1000000)⟩⟩, ⟨.polynomial 44, [95, 8, 84], ⟨27, true, (287489/1000000)⟩⟩, ⟨.polynomial 45, [96, 28, 84], ⟨29, true, (60387/200000)⟩⟩]
def state8 : List Endpoint := [⟨29, true, (60387/200000)⟩, ⟨27, true, (287489/1000000)⟩, ⟨25, true, (349371/1000000)⟩, ⟨24, true, (428161/1000000)⟩, ⟨23, true, (287173/1000000)⟩, ⟨249, true, (24029/62500)⟩, ⟨14, false, (330647/500000)⟩, ⟨17, true, (128409/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [95, 7, 74], ⟨14, true, (314409/1000000)⟩⟩, ⟨.polynomial 47, [96, 20, 73], ⟨49, true, (10391/31250)⟩⟩, ⟨.polynomial 48, [23, 90, 82], ⟨235, true, (471751/1000000)⟩⟩, ⟨.polynomial 49, [26, 90, 47], ⟨123, true, (341841/1000000)⟩⟩, ⟨.polynomial 1, [13, 92, 81], ⟨245, true, (166297/500000)⟩⟩, ⟨.polynomial 50, [94, 92, 30], ⟨125, true, (6432/15625)⟩⟩, ⟨.polynomial 51, [93, 92, 30], ⟨127, true, (65843/200000)⟩⟩, ⟨.polynomial 2, [94, 92, 24], ⟨129, true, (174987/500000)⟩⟩]
def state9 : List Endpoint := [⟨129, true, (174987/500000)⟩, ⟨127, true, (65843/200000)⟩, ⟨125, true, (6432/15625)⟩, ⟨245, true, (166297/500000)⟩, ⟨123, true, (341841/1000000)⟩, ⟨235, true, (471751/1000000)⟩, ⟨49, true, (10391/31250)⟩, ⟨14, true, (314409/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨129, true, (174987/500000)⟩, ⟨127, true, (65843/200000)⟩, ⟨125, true, (6432/15625)⟩, ⟨245, true, (166297/500000)⟩, ⟨123, true, (341841/1000000)⟩, ⟨235, true, (471751/1000000)⟩, ⟨49, true, (10391/31250)⟩, ⟨14, true, (314409/1000000)⟩, ⟨29, true, (60387/200000)⟩, ⟨27, true, (287489/1000000)⟩, ⟨25, true, (349371/1000000)⟩, ⟨24, true, (428161/1000000)⟩, ⟨23, true, (287173/1000000)⟩, ⟨249, true, (24029/62500)⟩, ⟨14, false, (330647/500000)⟩, ⟨17, true, (128409/1000000)⟩, ⟨347, true, (113067/1000000)⟩, ⟨146, false, (143549/250000)⟩, ⟨346, true, (121873/500000)⟩, ⟨246, true, (162151/1000000)⟩, ⟨46, false, (18653/50000)⟩, ⟨679, true, (118069/1000000)⟩, ⟨16, false, (3262/15625)⟩, ⟨467, true, (99559/1000000)⟩, ⟨146, true, (102641/250000)⟩, ⟨246, false, (334013/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨279, true, (134359/1000000)⟩, ⟨37, true, (179051/1000000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 26, 30, 34, 35, 36, 39, 41, 42, 43, 54, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 72, 74, 75, 76, 77, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [23, 49, 21], ⟨469, true, (77657/250000)⟩⟩, ⟨.polynomial 53, [13, 20, 74, 29, 45], ⟨236, true, (10509/100000)⟩⟩, ⟨.polynomial 9, [68, 63, 15, 65, 37], ⟨246, true, (174253/1000000)⟩⟩, ⟨.polynomial 10, [14, 53, 74, 69, 17], ⟨247, true, (157813/1000000)⟩⟩, ⟨.polynomial 54, [7, 52, 6, 55, 38], ⟨259, true, (120251/1000000)⟩⟩, ⟨.polynomial 55, [79, 65, 12, 9, 43], ⟨13, true, (33531/200000)⟩⟩, ⟨.polynomial 11, [72, 54, 6, 60, 42], ⟨149, true, (25679/200000)⟩⟩, ⟨.polynomial 56, [70, 6, 68, 31, 32], ⟨169, true, (200803/1000000)⟩⟩]
def state10 : List Endpoint := [⟨169, true, (200803/1000000)⟩, ⟨149, true, (25679/200000)⟩, ⟨13, true, (33531/200000)⟩, ⟨259, true, (120251/1000000)⟩, ⟨247, true, (157813/1000000)⟩, ⟨246, true, (174253/1000000)⟩, ⟨236, true, (10509/100000)⟩, ⟨469, true, (77657/250000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 14, [71, 38, 70, 2, 9, 80, 53], ⟨167, true, (72519/500000)⟩⟩, ⟨.polynomial 16, [37, 78, 69, 82, 75, 81, 29], ⟨123, true, (348361/1000000)⟩⟩, ⟨.polynomial 16, [38, 79, 70, 83, 76, 82, 51], ⟨46, true, (12307/62500)⟩⟩, ⟨.polynomial 57, [16, 80, 68, 84, 13, 83, 52], ⟨56, true, (92143/500000)⟩⟩, ⟨.polynomial 17, [40, 27, 72, 21, 2, 83, 50], ⟨37, true, (43409/200000)⟩⟩, ⟨.polynomial 19, [20, 77, 63, 23, 84, 15, 52], ⟨17, true, (36237/250000)⟩⟩, ⟨.polynomial 20, [3, 14, 13, 88, 20, 77, 52], ⟨69, true, (9179/62500)⟩⟩, ⟨.polynomial 22, [81, 87, 22, 13, 89, 33, 59], ⟨136, true, (174277/1000000)⟩⟩]
def state11 : List Endpoint := [⟨136, true, (174277/1000000)⟩, ⟨69, true, (9179/62500)⟩, ⟨17, true, (36237/250000)⟩, ⟨37, true, (43409/200000)⟩, ⟨56, true, (92143/500000)⟩, ⟨46, true, (12307/62500)⟩, ⟨123, true, (348361/1000000)⟩, ⟨167, true, (72519/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 58, [27, 62, 22, 80, 24, 69, 53], ⟨57, true, (112747/1000000)⟩⟩, ⟨.polynomial 59, [90, 89, 15], ⟨23, true, (29109/100000)⟩⟩, ⟨.polynomial 24, [91, 7, 15], ⟨24, true, (92833/200000)⟩⟩, ⟨.polynomial 25, [92, 7, 84], ⟨25, true, (185143/500000)⟩⟩, ⟨.polynomial 26, [93, 5, 81], ⟨29, true, (5201/15625)⟩⟩, ⟨.polynomial 60, [10, 43, 38], ⟨14, false, (146513/250000)⟩⟩, ⟨.polynomial 27, [93, 8, 72], ⟨14, true, (82737/250000)⟩⟩, ⟨.polynomial 30, [19, 52, 72], ⟨249, true, (96293/250000)⟩⟩]
def state12 : List Endpoint := [⟨249, true, (96293/250000)⟩, ⟨14, true, (82737/250000)⟩, ⟨14, false, (146513/250000)⟩, ⟨29, true, (5201/15625)⟩, ⟨25, true, (185143/500000)⟩, ⟨24, true, (92833/200000)⟩, ⟨23, true, (29109/100000)⟩, ⟨57, true, (112747/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 32, [87, 86, 15], ⟨127, true, (165519/500000)⟩⟩, ⟨.polynomial 33, [88, 86, 17], ⟨129, true, (386803/1000000)⟩⟩, ⟨.polynomial 34, [3, 69], ⟨15, true, (107727/1000000)⟩⟩, ⟨.polynomial 35, [2, 62], ⟨279, true, (72391/500000)⟩⟩, ⟨.polynomial 36, [10], ⟨234, true, (29109/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [74, 27, 101, 102, 38, 16], ⟨67, true, (54131/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,4, true⟩, [75, 28, 102, 103, 74, 1], ⟨246, false, (331419/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [76, 29, 103, 104, 8, 97, 91], ⟨146, true, (107227/250000)⟩⟩]
def state13 : List Endpoint := [⟨146, true, (107227/250000)⟩, ⟨246, false, (331419/1000000)⟩, ⟨67, true, (54131/500000)⟩, ⟨234, true, (29109/100000)⟩, ⟨279, true, (72391/500000)⟩, ⟨15, true, (107727/1000000)⟩, ⟨129, true, (386803/1000000)⟩, ⟨127, true, (165519/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨146, true, (107227/250000)⟩, ⟨246, false, (331419/1000000)⟩, ⟨67, true, (54131/500000)⟩, ⟨234, true, (29109/100000)⟩, ⟨279, true, (72391/500000)⟩, ⟨15, true, (107727/1000000)⟩, ⟨129, true, (386803/1000000)⟩, ⟨127, true, (165519/500000)⟩, ⟨249, true, (96293/250000)⟩, ⟨14, true, (82737/250000)⟩, ⟨14, false, (146513/250000)⟩, ⟨29, true, (5201/15625)⟩, ⟨25, true, (185143/500000)⟩, ⟨24, true, (92833/200000)⟩, ⟨23, true, (29109/100000)⟩, ⟨57, true, (112747/1000000)⟩, ⟨136, true, (174277/1000000)⟩, ⟨17, true, (36237/250000)⟩, ⟨37, true, (43409/200000)⟩, ⟨46, true, (12307/62500)⟩, ⟨149, true, (25679/200000)⟩, ⟨259, true, (120251/1000000)⟩, ⟨247, true, (157813/1000000)⟩, ⟨246, true, (174253/1000000)⟩, ⟨236, true, (10509/100000)⟩, ⟨469, true, (77657/250000)⟩, ⟨125, true, (6432/15625)⟩, ⟨235, true, (471751/1000000)⟩, ⟨49, true, (10391/31250)⟩, ⟨347, true, (113067/1000000)⟩, ⟨16, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 25, 27, 28, 29, 30, 31, 34, 37, 38, 48, 54, 58, 59, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [46, 24, 71, 72, 70, 22, 29], ⟨467, true, (111213/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [47, 25, 72, 73, 6, 27, 57], ⟨156, true, (240897/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [48, 26, 73, 74, 19, 9, 56], ⟨167, true, (78337/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [48, 26, 22, 75, 17, 6], ⟨236, true, (22549/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [49, 27, 23, 76, 73, 25, 55], ⟨569, true, (12597/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [49, 58, 20, 75, 19, 8, 32], ⟨237, true, (315439/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [16, 56, 23, 76, 51, 37], ⟨27, false, (510523/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [17, 57, 24, 77, 20, 72], ⟨247, true, (45947/250000)⟩⟩]
def state14 : List Endpoint := [⟨247, true, (45947/250000)⟩, ⟨27, false, (510523/1000000)⟩, ⟨237, true, (315439/1000000)⟩, ⟨569, true, (12597/125000)⟩, ⟨236, true, (22549/200000)⟩, ⟨167, true, (78337/500000)⟩, ⟨156, true, (240897/1000000)⟩, ⟨467, true, (111213/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [48, 61, 71, 0, 19, 36, 77], ⟨79, true, (157611/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [49, 62, 72, 1, 69, 34, 4], ⟨679, true, (124403/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [49, 10, 72, 33, 31, 61, 58], ⟨569, true, (21267/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [50, 11, 73, 34, 17, 31], ⟨169, true, (202903/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [51, 62, 19, 4, 33, 63, 60], ⟨579, true, (95891/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [49, 1, 73, 75, 78, 21], ⟨246, true, (174367/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [50, 2, 74, 76, 17, 73, 71], ⟨346, true, (127593/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [51, 3, 75, 77, 54, 35], ⟨146, false, (572509/1000000)⟩⟩]
def state15 : List Endpoint := [⟨146, false, (572509/1000000)⟩, ⟨346, true, (127593/500000)⟩, ⟨246, true, (174367/1000000)⟩, ⟨579, true, (95891/1000000)⟩, ⟨169, true, (202903/1000000)⟩, ⟨569, true, (21267/200000)⟩, ⟨679, true, (124403/1000000)⟩, ⟨79, true, (157611/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [0, 13, 15, 66, 75, 1], ⟨347, true, (61949/500000)⟩⟩, ⟨.polynomial 0, [89, 88, 13], ⟨23, true, (59749/200000)⟩⟩, ⟨.polynomial 42, [90, 37, 4], ⟨24, true, (464279/1000000)⟩⟩, ⟨.polynomial 44, [91, 21, 80], ⟨27, true, (147131/500000)⟩⟩, ⟨.polynomial 47, [90, 11, 69], ⟨49, true, (343611/1000000)⟩⟩, ⟨.polynomial 48, [15, 84, 76], ⟨235, true, (501439/1000000)⟩⟩, ⟨.polynomial 49, [18, 84, 38], ⟨123, true, (190011/500000)⟩⟩, ⟨.polynomial 1, [15, 86, 76], ⟨245, true, (92447/250000)⟩⟩]
def state16 : List Endpoint := [⟨245, true, (92447/250000)⟩, ⟨123, true, (190011/500000)⟩, ⟨235, true, (501439/1000000)⟩, ⟨49, true, (343611/1000000)⟩, ⟨27, true, (147131/500000)⟩, ⟨24, true, (464279/1000000)⟩, ⟨23, true, (59749/200000)⟩, ⟨347, true, (61949/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 61, [10, 86, 24], ⟨124, true, (27851/40000)⟩⟩, ⟨.polynomial 62, [17, 29, 74], ⟨249, true, (42157/100000)⟩⟩, ⟨.polynomial 50, [90, 88, 24], ⟨125, true, (426897/1000000)⟩⟩, ⟨.polynomial 51, [89, 88, 24], ⟨127, true, (171337/500000)⟩⟩, ⟨.polynomial 2, [90, 88, 16], ⟨129, true, (388903/1000000)⟩⟩, ⟨.polynomial 52, [28, 78, 19], ⟨469, true, (41077/125000)⟩⟩, ⟨.polynomial 63, [102, 48, 10, 101, 76], ⟨67, true, (21943/200000)⟩⟩, ⟨.polynomial 53, [13, 17, 103, 34, 76], ⟨236, true, (14341/125000)⟩⟩]
def state17 : List Endpoint := [⟨236, true, (14341/125000)⟩, ⟨67, true, (21943/200000)⟩, ⟨469, true, (41077/125000)⟩, ⟨129, true, (388903/1000000)⟩, ⟨127, true, (171337/500000)⟩, ⟨125, true, (426897/1000000)⟩, ⟨249, true, (42157/100000)⟩, ⟨124, true, (27851/40000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨236, true, (14341/125000)⟩, ⟨67, true, (21943/200000)⟩, ⟨469, true, (41077/125000)⟩, ⟨129, true, (388903/1000000)⟩, ⟨127, true, (171337/500000)⟩, ⟨125, true, (426897/1000000)⟩, ⟨249, true, (42157/100000)⟩, ⟨124, true, (27851/40000)⟩, ⟨245, true, (92447/250000)⟩, ⟨123, true, (190011/500000)⟩, ⟨235, true, (501439/1000000)⟩, ⟨49, true, (343611/1000000)⟩, ⟨27, true, (147131/500000)⟩, ⟨24, true, (464279/1000000)⟩, ⟨347, true, (61949/500000)⟩, ⟨146, false, (572509/1000000)⟩, ⟨346, true, (127593/500000)⟩, ⟨579, true, (95891/1000000)⟩, ⟨569, true, (21267/200000)⟩, ⟨27, false, (510523/1000000)⟩, ⟨146, true, (107227/250000)⟩, ⟨246, false, (331419/1000000)⟩, ⟨234, true, (29109/100000)⟩, ⟨279, true, (72391/500000)⟩, ⟨14, true, (82737/250000)⟩, ⟨14, false, (146513/250000)⟩, ⟨29, true, (5201/15625)⟩, ⟨25, true, (185143/500000)⟩, ⟨17, true, (36237/250000)⟩, ⟨37, true, (43409/200000)⟩, ⟨149, true, (25679/200000)⟩, ⟨16, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 21, 25, 32, 33, 35, 36, 41, 42, 43, 44, 49, 50, 52, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 10, [13, 51, 70, 7, 25], ⟨247, true, (184167/1000000)⟩⟩, ⟨.polynomial 64, [9, 31, 8, 53, 40], ⟨145, true, (128047/1000000)⟩⟩, ⟨.polynomial 55, [75, 62, 26, 11, 42], ⟨13, true, (94261/500000)⟩⟩, ⟨.polynomial 11, [10, 52, 6, 1, 41], ⟨149, true, (136479/1000000)⟩⟩, ⟨.polynomial 56, [67, 6, 65, 24, 38], ⟨246, true, (90417/500000)⟩⟩, ⟨.polynomial 56, [68, 7, 66, 25, 26], ⟨169, true, (212569/1000000)⟩⟩, ⟨.polynomial 65, [12, 55, 9, 58, 42], ⟨259, true, (16369/125000)⟩⟩, ⟨.polynomial 14, [70, 36, 69, 4, 11, 78, 54], ⟨167, true, (160557/1000000)⟩⟩]
def state18 : List Endpoint := [⟨167, true, (160557/1000000)⟩, ⟨259, true, (16369/125000)⟩, ⟨169, true, (212569/1000000)⟩, ⟨246, true, (90417/500000)⟩, ⟨149, true, (136479/1000000)⟩, ⟨13, true, (94261/500000)⟩, ⟨145, true, (128047/1000000)⟩, ⟨247, true, (184167/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 16, [30, 76, 68, 80, 15, 79, 51], ⟨46, true, (24867/125000)⟩⟩, ⟨.polynomial 57, [19, 77, 66, 81, 14, 80, 52], ⟨56, true, (95309/500000)⟩⟩, ⟨.polynomial 17, [32, 38, 70, 22, 19, 80, 50], ⟨37, true, (57737/250000)⟩⟩, ⟨.polynomial 19, [35, 75, 62, 38, 81, 16, 52], ⟨17, true, (38013/250000)⟩⟩, ⟨.polynomial 20, [3, 15, 14, 85, 23, 75, 52], ⟨69, true, (79797/500000)⟩⟩, ⟨.polynomial 22, [20, 84, 37, 13, 86, 29, 59], ⟨136, true, (183267/1000000)⟩⟩, ⟨.polynomial 58, [27, 31, 25, 78, 40, 68, 53], ⟨57, true, (12257/100000)⟩⟩, ⟨.polynomial 59, [87, 86, 15], ⟨23, true, (37591/125000)⟩⟩]
def state19 : List Endpoint := [⟨23, true, (37591/125000)⟩, ⟨57, true, (12257/100000)⟩, ⟨136, true, (183267/1000000)⟩, ⟨69, true, (79797/500000)⟩, ⟨17, true, (38013/250000)⟩, ⟨37, true, (57737/250000)⟩, ⟨56, true, (95309/500000)⟩, ⟨46, true, (24867/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 24, [88, 7, 11], ⟨24, true, (47277/100000)⟩⟩, ⟨.polynomial 25, [89, 7, 82], ⟨25, true, (188309/500000)⟩⟩, ⟨.polynomial 66, [90, 19, 80], ⟨27, true, (59143/200000)⟩⟩, ⟨.polynomial 26, [91, 6, 80], ⟨29, true, (172797/500000)⟩⟩, ⟨.polynomial 60, [11, 51, 35], ⟨14, false, (582341/1000000)⟩⟩, ⟨.polynomial 27, [91, 9, 72], ⟨14, true, (84513/250000)⟩⟩, ⟨.polynomial 67, [17, 85, 42], ⟨124, true, (351371/500000)⟩⟩, ⟨.polynomial 30, [22, 46, 73], ⟨249, true, (421949/1000000)⟩⟩]
def state20 : List Endpoint := [⟨249, true, (421949/1000000)⟩, ⟨124, true, (351371/500000)⟩, ⟨14, true, (84513/250000)⟩, ⟨14, false, (582341/1000000)⟩, ⟨29, true, (172797/500000)⟩, ⟨27, true, (59143/200000)⟩, ⟨25, true, (188309/500000)⟩, ⟨24, true, (47277/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 32, [87, 86, 16], ⟨127, true, (346557/1000000)⟩⟩, ⟨.polynomial 33, [88, 86, 19], ⟨129, true, (398569/1000000)⟩⟩, ⟨.polynomial 68, [6, 45], ⟨79, true, (173127/1000000)⟩⟩, ⟨.polynomial 34, [5, 72], ⟨15, true, (2751/25000)⟩⟩, ⟨.polynomial 35, [3, 65], ⟨279, true, (151569/1000000)⟩⟩, ⟨.polynomial 36, [13], ⟨234, true, (37591/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [77, 30, 101, 102, 11, 19], ⟨67, true, (11301/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,4, true⟩, [78, 31, 102, 103, 77, 1], ⟨246, false, (329351/1000000)⟩⟩]
def state21 : List Endpoint := [⟨246, false, (329351/1000000)⟩, ⟨67, true, (11301/100000)⟩, ⟨234, true, (37591/125000)⟩, ⟨279, true, (151569/1000000)⟩, ⟨15, true, (2751/25000)⟩, ⟨79, true, (173127/1000000)⟩, ⟨129, true, (398569/1000000)⟩, ⟨127, true, (346557/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [79, 32, 103, 104, 10, 9, 92], ⟨146, true, (434839/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [80, 33, 104, 105, 103, 32, 47], ⟨467, true, (14899/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [81, 34, 105, 106, 6, 39, 91], ⟨156, true, (245489/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [82, 35, 106, 107, 23, 10, 90], ⟨167, true, (163039/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [82, 31, 27, 108, 20, 6], ⟨236, true, (119347/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [82, 91, 22, 107, 21, 7, 47], ⟨237, true, (16389/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [17, 89, 26, 108, 84, 70], ⟨27, false, (25469/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [18, 90, 27, 109, 22, 16], ⟨247, true, (187729/1000000)⟩⟩]
def state22 : List Endpoint := [⟨247, true, (187729/1000000)⟩, ⟨27, false, (25469/50000)⟩, ⟨237, true, (16389/50000)⟩, ⟨236, true, (119347/1000000)⟩, ⟨167, true, (163039/1000000)⟩, ⟨156, true, (245489/1000000)⟩, ⟨467, true, (14899/125000)⟩, ⟨146, true, (434839/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨247, true, (187729/1000000)⟩, ⟨27, false, (25469/50000)⟩, ⟨237, true, (16389/50000)⟩, ⟨236, true, (119347/1000000)⟩, ⟨167, true, (163039/1000000)⟩, ⟨156, true, (245489/1000000)⟩, ⟨467, true, (14899/125000)⟩, ⟨146, true, (434839/1000000)⟩, ⟨246, false, (329351/1000000)⟩, ⟨67, true, (11301/100000)⟩, ⟨234, true, (37591/125000)⟩, ⟨279, true, (151569/1000000)⟩, ⟨79, true, (173127/1000000)⟩, ⟨129, true, (398569/1000000)⟩, ⟨127, true, (346557/1000000)⟩, ⟨249, true, (421949/1000000)⟩, ⟨124, true, (351371/500000)⟩, ⟨14, true, (84513/250000)⟩, ⟨14, false, (582341/1000000)⟩, ⟨29, true, (172797/500000)⟩, ⟨25, true, (188309/500000)⟩, ⟨136, true, (183267/1000000)⟩, ⟨17, true, (38013/250000)⟩, ⟨37, true, (57737/250000)⟩, ⟨46, true, (24867/125000)⟩, ⟨259, true, (16369/125000)⟩, ⟨169, true, (212569/1000000)⟩, ⟨246, true, (90417/500000)⟩, ⟨149, true, (136479/1000000)⟩, ⟨469, true, (41077/125000)⟩, ⟨569, true, (21267/200000)⟩, ⟨16, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 26, 28, 29, 31, 33, 34, 35, 36, 42, 58, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [18, 51, 22, 69, 72, 40], ⟨127, false, (58169/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [42, 55, 64, 1, 61, 30, 31], ⟨679, true, (25677/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [42, 9, 64, 29, 27, 54, 51], ⟨569, true, (27957/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [43, 54, 17, 3, 28, 55, 52], ⟨579, true, (48513/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [41, 30, 64, 66, 20, 19], ⟨246, true, (90861/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [42, 31, 65, 67, 15, 64, 62], ⟨346, true, (260731/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [43, 32, 66, 68, 46, 34], ⟨146, false, (571203/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [0, 11, 13, 58, 46, 20, 67], ⟨279, false, (226291/500000)⟩⟩]
def state23 : List Endpoint := [⟨279, false, (226291/500000)⟩, ⟨146, false, (571203/1000000)⟩, ⟨346, true, (260731/1000000)⟩, ⟨246, true, (90861/500000)⟩, ⟨579, true, (48513/500000)⟩, ⟨569, true, (27957/250000)⟩, ⟨679, true, (25677/200000)⟩, ⟨127, false, (58169/100000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [1, 12, 14, 59, 67, 2], ⟨347, true, (131013/1000000)⟩⟩, ⟨.polynomial 0, [80, 79, 12], ⟨23, true, (305347/1000000)⟩⟩, ⟨.polynomial 42, [81, 34, 5], ⟨24, true, (236829/500000)⟩⟩, ⟨.polynomial 44, [82, 20, 72], ⟨27, true, (29901/100000)⟩⟩, ⟨.polynomial 47, [81, 24, 62], ⟨49, true, (359127/1000000)⟩⟩, ⟨.polynomial 48, [15, 76, 68], ⟨235, true, (25689/50000)⟩⟩, ⟨.polynomial 49, [17, 76, 35], ⟨123, true, (197807/500000)⟩⟩, ⟨.polynomial 1, [15, 78, 69], ⟨245, true, (373729/1000000)⟩⟩]
def state24 : List Endpoint := [⟨245, true, (373729/1000000)⟩, ⟨123, true, (197807/500000)⟩, ⟨235, true, (25689/50000)⟩, ⟨49, true, (359127/1000000)⟩, ⟨27, true, (29901/100000)⟩, ⟨24, true, (236829/500000)⟩, ⟨23, true, (305347/1000000)⟩, ⟨347, true, (131013/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 61, [11, 78, 23], ⟨124, true, (709561/1000000)⟩⟩, ⟨.polynomial 62, [17, 28, 67], ⟨249, true, (216149/500000)⟩⟩, ⟨.polynomial 50, [82, 80, 23], ⟨125, true, (431489/1000000)⟩⟩, ⟨.polynomial 51, [81, 80, 23], ⟨127, true, (349039/1000000)⟩⟩, ⟨.polynomial 52, [26, 70, 18], ⟨469, true, (340577/1000000)⟩⟩, ⟨.polynomial 63, [92, 44, 9, 91, 68], ⟨67, true, (56859/500000)⟩⟩, ⟨.polynomial 53, [12, 17, 93, 32, 68], ⟨236, true, (2419/20000)⟩⟩, ⟨.polynomial 10, [12, 74, 92, 6, 41], ⟨247, true, (1181/6250)⟩⟩]
def state25 : List Endpoint := [⟨247, true, (1181/6250)⟩, ⟨236, true, (2419/20000)⟩, ⟨67, true, (56859/500000)⟩, ⟨469, true, (340577/1000000)⟩, ⟨127, true, (349039/1000000)⟩, ⟨125, true, (431489/1000000)⟩, ⟨249, true, (216149/500000)⟩, ⟨124, true, (709561/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 64, [8, 52, 7, 76, 63], ⟨145, true, (133481/1000000)⟩⟩, ⟨.polynomial 55, [97, 84, 42, 10, 65], ⟨13, true, (39523/200000)⟩⟩, ⟨.polynomial 11, [9, 75, 39, 1, 64], ⟨149, true, (71003/500000)⟩⟩, ⟨.polynomial 56, [89, 6, 87, 34, 61], ⟨246, true, (37021/200000)⟩⟩, ⟨.polynomial 56, [90, 7, 88, 35, 36], ⟨169, true, (54739/250000)⟩⟩, ⟨.polynomial 65, [11, 78, 42, 81, 65], ⟨259, true, (134247/1000000)⟩⟩, ⟨.polynomial 14, [92, 53, 91, 4, 10, 100, 77], ⟨167, true, (166857/1000000)⟩⟩, ⟨.polynomial 16, [41, 98, 90, 102, 14, 101, 74], ⟨46, true, (101083/500000)⟩⟩]
def state26 : List Endpoint := [⟨46, true, (101083/500000)⟩, ⟨167, true, (166857/1000000)⟩, ⟨259, true, (134247/1000000)⟩, ⟨169, true, (54739/250000)⟩, ⟨246, true, (37021/200000)⟩, ⟨149, true, (71003/500000)⟩, ⟨13, true, (39523/200000)⟩, ⟨145, true, (133481/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 57, [18, 99, 88, 103, 13, 102, 75], ⟨56, true, (48251/250000)⟩⟩, ⟨.polynomial 17, [43, 55, 92, 21, 18, 102, 73], ⟨37, true, (238933/1000000)⟩⟩, ⟨.polynomial 19, [51, 97, 85, 54, 103, 15, 75], ⟨17, true, (77241/500000)⟩⟩, ⟨.polynomial 20, [3, 48, 14, 107, 22, 97, 75], ⟨69, true, (41543/250000)⟩⟩, ⟨.polynomial 69, [85, 12, 9, 99, 88, 16, 28], ⟨145, true, (34933/250000)⟩⟩, ⟨.polynomial 22, [20, 107, 54, 14, 109, 31, 83], ⟨136, true, (38007/200000)⟩⟩, ⟨.polynomial 58, [27, 34, 25, 101, 57, 92, 77], ⟨57, true, (127207/1000000)⟩⟩, ⟨.polynomial 59, [110, 109, 16], ⟨23, true, (6139/20000)⟩⟩]
def state27 : List Endpoint := [⟨23, true, (6139/20000)⟩, ⟨57, true, (127207/1000000)⟩, ⟨136, true, (38007/200000)⟩, ⟨145, true, (34933/250000)⟩, ⟨69, true, (41543/250000)⟩, ⟨17, true, (77241/500000)⟩, ⟨37, true, (238933/1000000)⟩, ⟨56, true, (48251/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨23, true, (6139/20000)⟩, ⟨57, true, (127207/1000000)⟩, ⟨136, true, (38007/200000)⟩, ⟨145, true, (34933/250000)⟩, ⟨69, true, (41543/250000)⟩, ⟨17, true, (77241/500000)⟩, ⟨37, true, (238933/1000000)⟩, ⟨56, true, (48251/250000)⟩, ⟨46, true, (101083/500000)⟩, ⟨167, true, (166857/1000000)⟩, ⟨259, true, (134247/1000000)⟩, ⟨169, true, (54739/250000)⟩, ⟨246, true, (37021/200000)⟩, ⟨149, true, (71003/500000)⟩, ⟨247, true, (1181/6250)⟩, ⟨236, true, (2419/20000)⟩, ⟨67, true, (56859/500000)⟩, ⟨469, true, (340577/1000000)⟩, ⟨125, true, (431489/1000000)⟩, ⟨235, true, (25689/50000)⟩, ⟨347, true, (131013/1000000)⟩, ⟨146, false, (571203/1000000)⟩, ⟨569, true, (27957/250000)⟩, ⟨127, false, (58169/100000)⟩, ⟨27, false, (25469/50000)⟩, ⟨146, true, (434839/1000000)⟩, ⟨279, true, (151569/1000000)⟩, ⟨16, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 21, 26, 31, 33, 37, 39, 41, 47, 51, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 24, [67, 8, 12], ⟨24, true, (480271/1000000)⟩⟩, ⟨.polynomial 25, [68, 8, 61], ⟨25, true, (94751/250000)⟩⟩, ⟨.polynomial 66, [69, 18, 59], ⟨27, true, (149859/500000)⟩⟩, ⟨.polynomial 26, [70, 7, 59], ⟨29, true, (88043/250000)⟩⟩, ⟨.polynomial 60, [12, 31, 25], ⟨14, false, (115561/200000)⟩⟩, ⟨.polynomial 27, [70, 10, 52], ⟨14, true, (170241/500000)⟩⟩, ⟨.polynomial 67, [18, 64, 31], ⟨124, true, (44559/62500)⟩⟩, ⟨.polynomial 30, [21, 33, 53], ⟨249, true, (433529/1000000)⟩⟩]
def state28 : List Endpoint := [⟨249, true, (433529/1000000)⟩, ⟨124, true, (44559/62500)⟩, ⟨14, true, (170241/500000)⟩, ⟨14, false, (115561/200000)⟩, ⟨29, true, (88043/250000)⟩, ⟨27, true, (149859/500000)⟩, ⟨25, true, (94751/250000)⟩, ⟨24, true, (480271/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 32, [66, 65, 17], ⟨127, true, (352857/1000000)⟩⟩, ⟨.polynomial 33, [67, 65, 20], ⟨129, true, (101239/250000)⟩⟩, ⟨.polynomial 68, [6, 34], ⟨79, true, (35363/200000)⟩⟩, ⟨.polynomial 34, [5, 52], ⟨15, true, (110831/1000000)⟩⟩, ⟨.polynomial 35, [3, 45], ⟨279, true, (6173/40000)⟩⟩, ⟨.polynomial 70, [3, 36], ⟨179, true, (174693/1000000)⟩⟩, ⟨.polynomial 36, [14], ⟨234, true, (6139/20000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [58, 30, 81, 82, 12, 21], ⟨67, true, (115583/1000000)⟩⟩]
def state29 : List Endpoint := [⟨67, true, (115583/1000000)⟩, ⟨234, true, (6139/20000)⟩, ⟨179, true, (174693/1000000)⟩, ⟨279, true, (6173/40000)⟩, ⟨15, true, (110831/1000000)⟩, ⟨79, true, (35363/200000)⟩, ⟨129, true, (101239/250000)⟩, ⟨127, true, (352857/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 2,4, true⟩, [59, 31, 82, 83, 58, 1], ⟨246, false, (20501/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [60, 32, 83, 84, 11, 10, 72], ⟨146, true, (87683/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [61, 33, 84, 85, 83, 32, 38], ⟨467, true, (121747/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [62, 34, 85, 86, 7, 37, 71], ⟨156, true, (123463/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [62, 32, 28, 87, 20, 5], ⟨236, true, (30929/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [62, 71, 22, 86, 21, 6, 40], ⟨237, true, (334827/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [17, 69, 27, 87, 64, 50], ⟨27, false, (253981/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [18, 70, 28, 88, 22, 16], ⟨247, true, (48013/250000)⟩⟩]
def state30 : List Endpoint := [⟨247, true, (48013/250000)⟩, ⟨27, false, (253981/500000)⟩, ⟨237, true, (334827/1000000)⟩, ⟨236, true, (30929/250000)⟩, ⟨156, true, (123463/500000)⟩, ⟨467, true, (121747/1000000)⟩, ⟨146, true, (87683/200000)⟩, ⟨246, false, (20501/62500)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [19, 71, 29, 89, 92, 60], ⟨127, false, (927/1600)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [62, 75, 84, 1, 81, 42, 47], ⟨679, true, (131609/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [62, 8, 84, 38, 36, 74, 71], ⟨569, true, (113631/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [63, 74, 18, 3, 37, 75, 72], ⟨579, true, (3043/31250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [61, 39, 84, 86, 21, 20], ⟨246, true, (92621/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [62, 40, 85, 87, 14, 84, 82], ⟨346, true, (66129/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [63, 41, 86, 88, 66, 43], ⟨146, false, (57031/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [0, 40, 12, 78, 66, 21, 87], ⟨279, false, (222421/500000)⟩⟩]
def state31 : List Endpoint := [⟨279, false, (222421/500000)⟩, ⟨146, false, (57031/100000)⟩, ⟨346, true, (66129/250000)⟩, ⟨246, true, (92621/500000)⟩, ⟨579, true, (3043/31250)⟩, ⟨569, true, (113631/1000000)⟩, ⟨679, true, (131609/1000000)⟩, ⟨127, false, (927/1600)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [1, 41, 13, 79, 87, 2], ⟨347, true, (133737/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [2, 42, 14, 80, 2], ⟨167, false, (355563/1000000)⟩⟩, ⟨.polynomial 0, [101, 100, 13], ⟨23, true, (77429/250000)⟩⟩, ⟨.polynomial 42, [102, 43, 6], ⟨24, true, (60051/125000)⟩⟩, ⟨.polynomial 44, [103, 20, 93], ⟨27, true, (301583/1000000)⟩⟩, ⟨.polynomial 47, [102, 26, 83], ⟨49, true, (72563/200000)⟩⟩, ⟨.polynomial 48, [16, 97, 89], ⟨235, true, (520827/1000000)⟩⟩, ⟨.polynomial 49, [18, 97, 41], ⟨123, true, (406751/1000000)⟩⟩]
def state32 : List Endpoint := [⟨123, true, (406751/1000000)⟩, ⟨235, true, (520827/1000000)⟩, ⟨49, true, (72563/200000)⟩, ⟨27, true, (301583/1000000)⟩, ⟨24, true, (60051/125000)⟩, ⟨23, true, (77429/250000)⟩, ⟨167, false, (355563/1000000)⟩, ⟨347, true, (133737/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨123, true, (406751/1000000)⟩, ⟨235, true, (520827/1000000)⟩, ⟨49, true, (72563/200000)⟩, ⟨27, true, (301583/1000000)⟩, ⟨24, true, (60051/125000)⟩, ⟨23, true, (77429/250000)⟩, ⟨167, false, (355563/1000000)⟩, ⟨347, true, (133737/1000000)⟩, ⟨279, false, (222421/500000)⟩, ⟨146, false, (57031/100000)⟩, ⟨346, true, (66129/250000)⟩, ⟨246, true, (92621/500000)⟩, ⟨579, true, (3043/31250)⟩, ⟨569, true, (113631/1000000)⟩, ⟨679, true, (131609/1000000)⟩, ⟨127, false, (927/1600)⟩, ⟨247, true, (48013/250000)⟩, ⟨27, false, (253981/500000)⟩, ⟨156, true, (123463/500000)⟩, ⟨467, true, (121747/1000000)⟩, ⟨146, true, (87683/200000)⟩, ⟨246, false, (20501/62500)⟩, ⟨234, true, (6139/20000)⟩, ⟨179, true, (174693/1000000)⟩, ⟨279, true, (6173/40000)⟩, ⟨129, true, (101239/250000)⟩, ⟨127, true, (352857/1000000)⟩, ⟨14, true, (170241/500000)⟩, ⟨14, false, (115561/200000)⟩, ⟨29, true, (88043/250000)⟩, ⟨25, true, (94751/250000)⟩, ⟨145, true, (34933/250000)⟩, ⟨17, true, (77241/500000)⟩, ⟨37, true, (238933/1000000)⟩, ⟨16, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 27, 30, 31, 34, 35, 36, 38, 43, 45, 46, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 61, [11, 65, 20], ⟨124, true, (716657/1000000)⟩⟩, ⟨.polynomial 62, [17, 25, 54], ⟨249, true, (439377/1000000)⟩⟩, ⟨.polynomial 50, [69, 67, 20], ⟨125, true, (216463/500000)⟩⟩, ⟨.polynomial 52, [22, 56, 17], ⟨469, true, (86589/250000)⟩⟩, ⟨.polynomial 63, [78, 37, 7, 77, 54], ⟨67, true, (115983/1000000)⟩⟩, ⟨.polynomial 53, [10, 16, 79, 27, 54], ⟨236, true, (124519/1000000)⟩⟩, ⟨.polynomial 10, [10, 60, 78, 5, 34], ⟨247, true, (6021/31250)⟩⟩, ⟨.polynomial 55, [82, 69, 34, 7, 50], ⟨13, true, (101519/500000)⟩⟩]
def state33 : List Endpoint := [⟨13, true, (101519/500000)⟩, ⟨247, true, (6021/31250)⟩, ⟨236, true, (124519/1000000)⟩, ⟨67, true, (115983/1000000)⟩, ⟨469, true, (86589/250000)⟩, ⟨125, true, (216463/500000)⟩, ⟨249, true, (439377/1000000)⟩, ⟨124, true, (716657/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 11, [7, 60, 33, 39, 49], ⟨149, true, (18353/125000)⟩⟩, ⟨.polynomial 56, [74, 5, 72, 29, 46], ⟨246, true, (93669/500000)⟩⟩, ⟨.polynomial 56, [75, 6, 73, 30, 31], ⟨169, true, (89/400)⟩⟩, ⟨.polynomial 71, [65, 25, 30, 34, 17], ⟨479, true, (94239/1000000)⟩⟩, ⟨.polynomial 65, [10, 64, 37, 67, 51], ⟨259, true, (136423/1000000)⟩⟩, ⟨.polynomial 14, [78, 46, 77, 5, 39, 86, 63], ⟨167, true, (170553/1000000)⟩⟩, ⟨.polynomial 16, [36, 84, 76, 88, 13, 87, 60], ⟨46, true, (204043/1000000)⟩⟩, ⟨.polynomial 57, [16, 85, 74, 89, 12, 88, 61], ⟨56, true, (194199/1000000)⟩⟩]
def state34 : List Endpoint := [⟨56, true, (194199/1000000)⟩, ⟨46, true, (204043/1000000)⟩, ⟨167, true, (170553/1000000)⟩, ⟨259, true, (136423/1000000)⟩, ⟨479, true, (94239/1000000)⟩, ⟨169, true, (89/400)⟩, ⟨246, true, (93669/500000)⟩, ⟨149, true, (18353/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 17, [38, 48, 78, 19, 16, 88, 59], ⟨37, true, (243291/1000000)⟩⟩, ⟨.polynomial 18, [39, 86, 79, 46, 17, 19, 60], ⟨39, true, (92867/250000)⟩⟩, ⟨.polynomial 19, [45, 84, 72, 48, 90, 15, 62], ⟨17, true, (6213/40000)⟩⟩, ⟨.polynomial 20, [4, 44, 15, 94, 21, 84, 62], ⟨69, true, (169517/1000000)⟩⟩, ⟨.polynomial 69, [72, 13, 11, 86, 75, 46, 28], ⟨145, true, (28949/200000)⟩⟩, ⟨.polynomial 22, [20, 94, 48, 15, 96, 31, 70], ⟨136, true, (193689/1000000)⟩⟩, ⟨.polynomial 72, [27, 34, 4, 88, 51, 80, 67], ⟨57, true, (129427/1000000)⟩⟩, ⟨.polynomial 59, [97, 96, 17], ⟨23, true, (310519/1000000)⟩⟩]
def state35 : List Endpoint := [⟨23, true, (310519/1000000)⟩, ⟨57, true, (129427/1000000)⟩, ⟨136, true, (193689/1000000)⟩, ⟨145, true, (28949/200000)⟩, ⟨69, true, (169517/1000000)⟩, ⟨17, true, (6213/40000)⟩, ⟨39, true, (92867/250000)⟩, ⟨37, true, (243291/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 24, [98, 9, 14], ⟨24, true, (484381/1000000)⟩⟩, ⟨.polynomial 25, [99, 9, 92], ⟨25, true, (380199/1000000)⟩⟩, ⟨.polynomial 66, [100, 21, 90], ⟨27, true, (301983/1000000)⟩⟩, ⟨.polynomial 26, [101, 7, 90], ⟨29, true, (355517/1000000)⟩⟩, ⟨.polynomial 60, [13, 62, 37], ⟨14, false, (115007/200000)⟩⟩, ⟨.polynomial 27, [101, 10, 83], ⟨14, true, (13653/40000)⟩⟩, ⟨.polynomial 67, [20, 95, 50], ⟨124, true, (718753/1000000)⟩⟩, ⟨.polynomial 30, [24, 55, 19], ⟨249, true, (110309/250000)⟩⟩]
def state36 : List Endpoint := [⟨249, true, (110309/250000)⟩, ⟨124, true, (718753/1000000)⟩, ⟨14, true, (13653/40000)⟩, ⟨14, false, (115007/200000)⟩, ⟨29, true, (355517/1000000)⟩, ⟨27, true, (301983/1000000)⟩, ⟨25, true, (380199/1000000)⟩, ⟨24, true, (484381/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨249, true, (110309/250000)⟩, ⟨124, true, (718753/1000000)⟩, ⟨14, true, (13653/40000)⟩, ⟨14, false, (115007/200000)⟩, ⟨29, true, (355517/1000000)⟩, ⟨27, true, (301983/1000000)⟩, ⟨25, true, (380199/1000000)⟩, ⟨24, true, (484381/1000000)⟩, ⟨23, true, (310519/1000000)⟩, ⟨57, true, (129427/1000000)⟩, ⟨136, true, (193689/1000000)⟩, ⟨145, true, (28949/200000)⟩, ⟨17, true, (6213/40000)⟩, ⟨37, true, (243291/1000000)⟩, ⟨46, true, (204043/1000000)⟩, ⟨167, true, (170553/1000000)⟩, ⟨259, true, (136423/1000000)⟩, ⟨479, true, (94239/1000000)⟩, ⟨169, true, (89/400)⟩, ⟨246, true, (93669/500000)⟩, ⟨149, true, (18353/125000)⟩, ⟨247, true, (6021/31250)⟩, ⟨236, true, (124519/1000000)⟩, ⟨125, true, (216463/500000)⟩, ⟨235, true, (520827/1000000)⟩, ⟨347, true, (133737/1000000)⟩, ⟨569, true, (113631/1000000)⟩, ⟨679, true, (131609/1000000)⟩, ⟨127, false, (927/1600)⟩, ⟨27, false, (253981/500000)⟩, ⟨467, true, (121747/1000000)⟩, ⟨16, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 18, 19, 20, 21, 22, 23, 25, 26, 29, 33, 39, 45, 46, 47, 49, 51, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 32, [61, 60, 15], ⟨127, true, (356553/1000000)⟩⟩, ⟨.polynomial 33, [62, 60, 19], ⟨129, true, (817/2000)⟩⟩, ⟨.polynomial 73, [32, 19, 29], ⟨469, true, (69519/200000)⟩⟩, ⟨.polynomial 68, [7, 32], ⟨79, true, (44747/250000)⟩⟩, ⟨.polynomial 34, [6, 49], ⟨15, true, (22221/200000)⟩⟩, ⟨.polynomial 35, [4, 42], ⟨279, true, (155941/1000000)⟩⟩, ⟨.polynomial 70, [4, 34], ⟨179, true, (88573/500000)⟩⟩, ⟨.polynomial 36, [15], ⟨234, true, (310519/1000000)⟩⟩]
def state37 : List Endpoint := [⟨234, true, (310519/1000000)⟩, ⟨179, true, (88573/500000)⟩, ⟨279, true, (155941/1000000)⟩, ⟨15, true, (22221/200000)⟩, ⟨79, true, (44747/250000)⟩, ⟨469, true, (69519/200000)⟩, ⟨129, true, (817/2000)⟩, ⟨127, true, (356553/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [55, 30, 77, 78, 13, 21], ⟨67, true, (29251/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,4, true⟩, [56, 31, 78, 79, 55, 1], ⟨246, false, (1309/4000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [57, 32, 79, 80, 12, 11, 68], ⟨146, true, (440143/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [58, 33, 80, 81, 79, 32, 36], ⟨467, true, (15391/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [59, 34, 81, 82, 7, 35, 67], ⟨156, true, (247391/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [59, 32, 27, 83, 21, 5], ⟨236, true, (126159/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [59, 67, 23, 82, 22, 6, 38], ⟨237, true, (21179/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [18, 65, 27, 83, 61, 47], ⟨27, false, (101417/200000)⟩⟩]
def state38 : List Endpoint := [⟨27, false, (101417/200000)⟩, ⟨237, true, (21179/62500)⟩, ⟨236, true, (126159/1000000)⟩, ⟨156, true, (247391/1000000)⟩, ⟨467, true, (15391/125000)⟩, ⟨146, true, (440143/1000000)⟩, ⟨246, false, (1309/4000)⟩, ⟨67, true, (29251/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [19, 66, 28, 84, 23, 17], ⟨247, true, (97291/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [20, 67, 29, 85, 88, 57], ⟨127, false, (72243/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [59, 71, 80, 1, 77, 15, 44], ⟨679, true, (33283/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [59, 8, 80, 38, 35, 70, 68], ⟨569, true, (22961/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [60, 70, 19, 3, 36, 71, 69], ⟨579, true, (97607/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [58, 39, 80, 82, 22, 21], ⟨246, true, (7497/40000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [59, 40, 81, 83, 14, 80, 78], ⟨346, true, (133361/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [60, 41, 82, 84, 63, 43], ⟨146, false, (569531/1000000)⟩⟩]
def state39 : List Endpoint := [⟨146, false, (569531/1000000)⟩, ⟨346, true, (133361/500000)⟩, ⟨246, true, (7497/40000)⟩, ⟨579, true, (97607/1000000)⟩, ⟨569, true, (22961/200000)⟩, ⟨679, true, (33283/250000)⟩, ⟨127, false, (72243/125000)⟩, ⟨247, true, (97291/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [0, 39, 12, 74, 63, 22, 83], ⟨279, false, (220189/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [1, 40, 13, 75, 83, 2], ⟨347, true, (135309/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [2, 41, 14, 76, 2], ⟨167, false, (353403/1000000)⟩⟩, ⟨.polynomial 0, [97, 96, 13], ⟨23, true, (312159/1000000)⟩⟩, ⟨.polynomial 42, [98, 42, 6], ⟨24, true, (121117/250000)⟩⟩, ⟨.polynomial 44, [99, 20, 89], ⟨27, true, (75751/250000)⟩⟩, ⟨.polynomial 47, [98, 26, 47], ⟨49, true, (366227/1000000)⟩⟩, ⟨.polynomial 48, [16, 93, 85], ⟨235, true, (8201/15625)⟩⟩]
def state40 : List Endpoint := [⟨235, true, (8201/15625)⟩, ⟨49, true, (366227/1000000)⟩, ⟨27, true, (75751/250000)⟩, ⟨24, true, (121117/250000)⟩, ⟨23, true, (312159/1000000)⟩, ⟨167, false, (353403/1000000)⟩, ⟨347, true, (135309/1000000)⟩, ⟨279, false, (220189/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 49, [18, 93, 42], ⟨123, true, (25803/62500)⟩⟩, ⟨.polynomial 61, [11, 94, 22], ⟨124, true, (90071/125000)⟩⟩, ⟨.polynomial 62, [17, 28, 51], ⟨249, true, (222381/500000)⟩⟩, ⟨.polynomial 50, [98, 96, 22], ⟨125, true, (433391/1000000)⟩⟩, ⟨.polynomial 52, [24, 53, 17], ⟨469, true, (350499/1000000)⟩⟩, ⟨.polynomial 63, [107, 50, 7, 106, 84], ⟨67, true, (117223/1000000)⟩⟩, ⟨.polynomial 53, [10, 16, 108, 30, 84], ⟨236, true, (31661/250000)⟩⟩, ⟨.polynomial 10, [10, 89, 107, 5, 42], ⟨247, true, (194889/1000000)⟩⟩]
def state41 : List Endpoint := [⟨247, true, (194889/1000000)⟩, ⟨236, true, (31661/250000)⟩, ⟨67, true, (117223/1000000)⟩, ⟨469, true, (350499/1000000)⟩, ⟨125, true, (433391/1000000)⟩, ⟨249, true, (222381/500000)⟩, ⟨124, true, (90071/125000)⟩, ⟨123, true, (25803/62500)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨247, true, (194889/1000000)⟩, ⟨236, true, (31661/250000)⟩, ⟨67, true, (117223/1000000)⟩, ⟨469, true, (350499/1000000)⟩, ⟨125, true, (433391/1000000)⟩, ⟨249, true, (222381/500000)⟩, ⟨124, true, (90071/125000)⟩, ⟨123, true, (25803/62500)⟩, ⟨235, true, (8201/15625)⟩, ⟨49, true, (366227/1000000)⟩, ⟨27, true, (75751/250000)⟩, ⟨23, true, (312159/1000000)⟩, ⟨167, false, (353403/1000000)⟩, ⟨347, true, (135309/1000000)⟩, ⟨279, false, (220189/500000)⟩, ⟨146, false, (569531/1000000)⟩, ⟨346, true, (133361/500000)⟩, ⟨579, true, (97607/1000000)⟩, ⟨569, true, (22961/200000)⟩, ⟨679, true, (33283/250000)⟩, ⟨127, false, (72243/125000)⟩, ⟨27, false, (101417/200000)⟩, ⟨467, true, (15391/125000)⟩, ⟨146, true, (440143/1000000)⟩, ⟨246, false, (1309/4000)⟩, ⟨234, true, (310519/1000000)⟩, ⟨179, true, (88573/500000)⟩, ⟨279, true, (155941/1000000)⟩, ⟨129, true, (817/2000)⟩, ⟨127, true, (356553/1000000)⟩, ⟨14, true, (13653/40000)⟩, ⟨29, true, (355517/1000000)⟩, ⟨25, true, (380199/1000000)⟩, ⟨145, true, (28949/200000)⟩, ⟨17, true, (6213/40000)⟩, ⟨37, true, (243291/1000000)⟩, ⟨16, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 28, 29, 30, 32, 33, 34, 38, 39, 42, 44, 46, 51, 52, 53, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 55, [76, 63, 30, 7, 45], ⟨13, true, (51451/250000)⟩⟩, ⟨.polynomial 11, [7, 55, 29, 34, 44], ⟨149, true, (150287/1000000)⟩⟩, ⟨.polynomial 56, [68, 5, 66, 25, 41], ⟨246, true, (188739/1000000)⟩⟩, ⟨.polynomial 56, [69, 6, 67, 26, 27], ⟨169, true, (224689/1000000)⟩⟩, ⟨.polynomial 71, [59, 23, 26, 30, 16], ⟨479, true, (96753/1000000)⟩⟩, ⟨.polynomial 65, [10, 59, 33, 61, 46], ⟨259, true, (68933/500000)⟩⟩, ⟨.polynomial 14, [72, 41, 71, 5, 35, 80, 58], ⟨167, true, (1383/8000)⟩⟩, ⟨.polynomial 16, [32, 78, 70, 82, 13, 81, 55], ⟨46, true, (205097/1000000)⟩⟩]
def state42 : List Endpoint := [⟨46, true, (205097/1000000)⟩, ⟨167, true, (1383/8000)⟩, ⟨259, true, (68933/500000)⟩, ⟨479, true, (96753/1000000)⟩, ⟨169, true, (224689/1000000)⟩, ⟨246, true, (188739/1000000)⟩, ⟨149, true, (150287/1000000)⟩, ⟨13, true, (51451/250000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 57, [16, 79, 68, 83, 12, 82, 56], ⟨56, true, (97417/500000)⟩⟩, ⟨.polynomial 17, [34, 43, 72, 19, 16, 82, 54], ⟨37, true, (122777/500000)⟩⟩, ⟨.polynomial 18, [35, 80, 73, 41, 17, 19, 55], ⟨39, true, (377597/1000000)⟩⟩, ⟨.polynomial 19, [41, 78, 66, 43, 84, 15, 57], ⟨17, true, (77831/500000)⟩⟩, ⟨.polynomial 20, [4, 40, 15, 88, 21, 78, 57], ⟨69, true, (34327/200000)⟩⟩, ⟨.polynomial 69, [67, 13, 11, 80, 69, 42, 27], ⟨145, true, (4631/31250)⟩⟩, ⟨.polynomial 22, [20, 88, 44, 15, 90, 30, 65], ⟨136, true, (195717/1000000)⟩⟩, ⟨.polynomial 72, [26, 32, 4, 82, 46, 74, 62], ⟨57, true, (131009/1000000)⟩⟩]
def state43 : List Endpoint := [⟨57, true, (131009/1000000)⟩, ⟨136, true, (195717/1000000)⟩, ⟨145, true, (4631/31250)⟩, ⟨69, true, (34327/200000)⟩, ⟨17, true, (77831/500000)⟩, ⟨39, true, (377597/1000000)⟩, ⟨37, true, (122777/500000)⟩, ⟨56, true, (97417/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 59, [91, 90, 17], ⟨23, true, (78161/250000)⟩⟩, ⟨.polynomial 24, [92, 9, 14], ⟨24, true, (121709/250000)⟩⟩, ⟨.polynomial 25, [93, 9, 86], ⟨25, true, (190417/500000)⟩⟩, ⟨.polynomial 66, [94, 21, 84], ⟨27, true, (303223/1000000)⟩⟩, ⟨.polynomial 26, [95, 7, 84], ⟨29, true, (71527/200000)⟩⟩, ⟨.polynomial 60, [13, 57, 36], ⟨14, false, (286601/500000)⟩⟩, ⟨.polynomial 27, [95, 10, 77], ⟨14, true, (170831/500000)⟩⟩, ⟨.polynomial 67, [20, 89, 46], ⟨124, true, (360941/500000)⟩⟩]
def state44 : List Endpoint := [⟨124, true, (360941/500000)⟩, ⟨14, true, (170831/500000)⟩, ⟨14, false, (286601/500000)⟩, ⟨29, true, (71527/200000)⟩, ⟨27, true, (303223/1000000)⟩, ⟨25, true, (190417/500000)⟩, ⟨24, true, (121709/250000)⟩, ⟨23, true, (78161/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 30, [24, 51, 19], ⟨249, true, (447583/1000000)⟩⟩, ⟨.polynomial 32, [91, 90, 18], ⟨127, true, (2871/8000)⟩⟩, ⟨.polynomial 33, [92, 90, 22], ⟨129, true, (410689/1000000)⟩⟩, ⟨.polynomial 73, [49, 22, 46], ⟨469, true, (353013/1000000)⟩⟩, ⟨.polynomial 68, [7, 49], ⟨79, true, (4509/25000)⟩⟩, ⟨.polynomial 34, [6, 79], ⟨15, true, (22243/200000)⟩⟩, ⟨.polynomial 35, [4, 72], ⟨279, true, (156957/1000000)⟩⟩, ⟨.polynomial 70, [4, 51], ⟨179, true, (17867/100000)⟩⟩]
def state45 : List Endpoint := [⟨179, true, (17867/100000)⟩, ⟨279, true, (156957/1000000)⟩, ⟨15, true, (22243/200000)⟩, ⟨79, true, (4509/25000)⟩, ⟨469, true, (353013/1000000)⟩, ⟨129, true, (410689/1000000)⟩, ⟨127, true, (2871/8000)⟩, ⟨249, true, (447583/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨179, true, (17867/100000)⟩, ⟨279, true, (156957/1000000)⟩, ⟨15, true, (22243/200000)⟩, ⟨79, true, (4509/25000)⟩, ⟨469, true, (353013/1000000)⟩, ⟨129, true, (410689/1000000)⟩, ⟨127, true, (2871/8000)⟩, ⟨249, true, (447583/1000000)⟩, ⟨124, true, (360941/500000)⟩, ⟨14, true, (170831/500000)⟩, ⟨14, false, (286601/500000)⟩, ⟨29, true, (71527/200000)⟩, ⟨27, true, (303223/1000000)⟩, ⟨25, true, (190417/500000)⟩, ⟨24, true, (121709/250000)⟩, ⟨23, true, (78161/250000)⟩, ⟨57, true, (131009/1000000)⟩, ⟨136, true, (195717/1000000)⟩, ⟨145, true, (4631/31250)⟩, ⟨17, true, (77831/500000)⟩, ⟨37, true, (122777/500000)⟩, ⟨46, true, (205097/1000000)⟩, ⟨167, true, (1383/8000)⟩, ⟨259, true, (68933/500000)⟩, ⟨479, true, (96753/1000000)⟩, ⟨169, true, (224689/1000000)⟩, ⟨246, true, (188739/1000000)⟩, ⟨149, true, (150287/1000000)⟩, ⟨247, true, (194889/1000000)⟩, ⟨236, true, (31661/250000)⟩, ⟨125, true, (433391/1000000)⟩, ⟨235, true, (8201/15625)⟩, ⟨347, true, (135309/1000000)⟩, ⟨569, true, (22961/200000)⟩, ⟨16, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 24, 25, 26, 27, 28, 29, 30, 32, 33, 36, 40, 45, 50, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 36, [15], ⟨234, true, (78161/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [51, 30, 73, 74, 13, 21], ⟨67, true, (29439/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,4, true⟩, [52, 31, 74, 75, 51, 1], ⟨246, false, (163397/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [53, 32, 75, 76, 12, 11, 64], ⟨146, true, (441007/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [54, 33, 76, 77, 75, 32, 36], ⟨467, true, (123941/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [55, 34, 77, 78, 7, 35, 63], ⟨156, true, (123777/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [55, 32, 27, 79, 21, 5], ⟨236, true, (127657/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [55, 63, 23, 78, 22, 6, 38], ⟨237, true, (341247/1000000)⟩⟩]
def state46 : List Endpoint := [⟨237, true, (341247/1000000)⟩, ⟨236, true, (127657/1000000)⟩, ⟨156, true, (123777/500000)⟩, ⟨467, true, (123941/1000000)⟩, ⟨146, true, (441007/1000000)⟩, ⟨246, false, (163397/500000)⟩, ⟨67, true, (29439/250000)⟩, ⟨234, true, (78161/250000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [18, 61, 27, 79, 57, 43], ⟨27, false, (1013/2000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [19, 62, 28, 80, 23, 17], ⟨247, true, (19611/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [20, 63, 29, 81, 84, 53], ⟨127, false, (576989/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [55, 67, 76, 1, 73, 15, 44], ⟨679, true, (67121/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [55, 8, 76, 38, 35, 66, 64], ⟨569, true, (57787/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [56, 66, 19, 3, 36, 67, 65], ⟨579, true, (611/6250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [54, 39, 76, 78, 22, 21], ⟨246, true, (188957/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [55, 40, 77, 79, 14, 76, 74], ⟨346, true, (10723/40000)⟩⟩]
def state47 : List Endpoint := [⟨346, true, (10723/40000)⟩, ⟨246, true, (188957/1000000)⟩, ⟨579, true, (611/6250)⟩, ⟨569, true, (57787/500000)⟩, ⟨679, true, (67121/500000)⟩, ⟨127, false, (576989/1000000)⟩, ⟨247, true, (19611/100000)⟩, ⟨27, false, (1013/2000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [56, 41, 78, 80, 59, 43], ⟨146, false, (142243/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [0, 39, 12, 70, 59, 22, 79], ⟨279, false, (437637/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [1, 40, 13, 71, 79, 2], ⟨347, true, (136269/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [2, 41, 14, 72, 2], ⟨167, false, (352031/1000000)⟩⟩, ⟨.polynomial 0, [93, 92, 13], ⟨23, true, (313657/1000000)⟩⟩, ⟨.polynomial 42, [94, 42, 6], ⟨24, true, (243527/500000)⟩⟩, ⟨.polynomial 44, [95, 20, 85], ⟨27, true, (75939/250000)⟩⟩, ⟨.polynomial 47, [94, 26, 47], ⟨49, true, (370113/1000000)⟩⟩]
def state48 : List Endpoint := [⟨49, true, (370113/1000000)⟩, ⟨27, true, (75939/250000)⟩, ⟨24, true, (243527/500000)⟩, ⟨23, true, (313657/1000000)⟩, ⟨167, false, (352031/1000000)⟩, ⟨347, true, (136269/1000000)⟩, ⟨279, false, (437637/1000000)⟩, ⟨146, false, (142243/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 48, [16, 89, 81], ⟨235, true, (527247/1000000)⟩⟩, ⟨.polynomial 49, [18, 89, 42], ⟨123, true, (208187/500000)⟩⟩, ⟨.polynomial 61, [11, 90, 22], ⟨124, true, (180741/250000)⟩⟩, ⟨.polynomial 62, [17, 28, 51], ⟨249, true, (22491/50000)⟩⟩, ⟨.polynomial 50, [94, 92, 22], ⟨125, true, (216777/500000)⟩⟩, ⟨.polynomial 52, [24, 53, 17], ⟨469, true, (44367/125000)⟩⟩, ⟨.polynomial 63, [103, 50, 7, 102, 80], ⟨67, true, (11787/100000)⟩⟩, ⟨.polynomial 53, [10, 16, 104, 30, 80], ⟨236, true, (64017/500000)⟩⟩]
def state49 : List Endpoint := [⟨236, true, (64017/500000)⟩, ⟨67, true, (11787/100000)⟩, ⟨469, true, (44367/125000)⟩, ⟨125, true, (216777/500000)⟩, ⟨249, true, (22491/50000)⟩, ⟨124, true, (180741/250000)⟩, ⟨123, true, (208187/500000)⟩, ⟨235, true, (527247/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 10, [10, 85, 103, 5, 42], ⟨247, true, (196321/1000000)⟩⟩, ⟨.polynomial 55, [107, 94, 42, 7, 76], ⟨13, true, (207337/1000000)⟩⟩, ⟨.polynomial 11, [7, 86, 39, 52, 75], ⟨149, true, (152617/1000000)⟩⟩, ⟨.polynomial 56, [99, 5, 97, 31, 72], ⟨246, true, (38001/200000)⟩⟩, ⟨.polynomial 56, [100, 6, 98, 32, 33], ⟨169, true, (226511/1000000)⟩⟩, ⟨.polynomial 71, [90, 25, 32, 37, 17], ⟨479, true, (98369/1000000)⟩⟩, ⟨.polynomial 65, [10, 90, 43, 92, 77], ⟨259, true, (139037/1000000)⟩⟩, ⟨.polynomial 14, [103, 59, 102, 5, 45, 111, 89], ⟨167, true, (43547/250000)⟩⟩]
def state50 : List Endpoint := [⟨167, true, (43547/250000)⟩, ⟨259, true, (139037/1000000)⟩, ⟨479, true, (98369/1000000)⟩, ⟨169, true, (226511/1000000)⟩, ⟨246, true, (38001/200000)⟩, ⟨149, true, (152617/1000000)⟩, ⟨13, true, (207337/1000000)⟩, ⟨247, true, (196321/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨167, true, (43547/250000)⟩, ⟨259, true, (139037/1000000)⟩, ⟨479, true, (98369/1000000)⟩, ⟨169, true, (226511/1000000)⟩, ⟨246, true, (38001/200000)⟩, ⟨149, true, (152617/1000000)⟩, ⟨247, true, (196321/1000000)⟩, ⟨236, true, (64017/500000)⟩, ⟨67, true, (11787/100000)⟩, ⟨469, true, (44367/125000)⟩, ⟨125, true, (216777/500000)⟩, ⟨124, true, (180741/250000)⟩, ⟨123, true, (208187/500000)⟩, ⟨235, true, (527247/1000000)⟩, ⟨49, true, (370113/1000000)⟩, ⟨27, true, (75939/250000)⟩, ⟨23, true, (313657/1000000)⟩, ⟨347, true, (136269/1000000)⟩, ⟨279, false, (437637/1000000)⟩, ⟨146, false, (142243/250000)⟩, ⟨346, true, (10723/40000)⟩, ⟨579, true, (611/6250)⟩, ⟨569, true, (57787/500000)⟩, ⟨679, true, (67121/500000)⟩, ⟨127, false, (576989/1000000)⟩, ⟨27, false, (1013/2000)⟩, ⟨467, true, (123941/1000000)⟩, ⟨146, true, (441007/1000000)⟩, ⟨234, true, (78161/250000)⟩, ⟨129, true, (410689/1000000)⟩, ⟨127, true, (2871/8000)⟩, ⟨14, true, (170831/500000)⟩, ⟨29, true, (71527/200000)⟩, ⟨25, true, (190417/500000)⟩, ⟨17, true, (77831/500000)⟩, ⟨16, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 26, 27, 28, 29, 31, 35, 36, 39, 45, 46, 49, 51, 53, 59, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 16, [28, 70, 62, 74, 11, 73, 47], ⟨46, true, (102867/500000)⟩⟩, ⟨.polynomial 57, [14, 71, 60, 75, 11, 74, 48], ⟨56, true, (195193/1000000)⟩⟩, ⟨.polynomial 17, [30, 36, 64, 17, 14, 74, 46], ⟨37, true, (246789/1000000)⟩⟩, ⟨.polynomial 18, [31, 72, 65, 35, 15, 17, 47], ⟨39, true, (47771/125000)⟩⟩, ⟨.polynomial 19, [35, 70, 58, 37, 76, 14, 49], ⟨17, true, (31163/200000)⟩⟩, ⟨.polynomial 20, [4, 34, 14, 80, 19, 70, 49], ⟨69, true, (173329/1000000)⟩⟩, ⟨.polynomial 69, [59, 12, 11, 72, 61, 36, 24], ⟨145, true, (150413/1000000)⟩⟩, ⟨.polynomial 22, [18, 80, 38, 14, 82, 27, 57], ⟨136, true, (49243/250000)⟩⟩]
def state51 : List Endpoint := [⟨136, true, (49243/250000)⟩, ⟨145, true, (150413/1000000)⟩, ⟨69, true, (173329/1000000)⟩, ⟨17, true, (31163/200000)⟩, ⟨39, true, (47771/125000)⟩, ⟨37, true, (246789/1000000)⟩, ⟨56, true, (195193/1000000)⟩, ⟨46, true, (102867/500000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 72, [24, 29, 4, 74, 40, 66, 54], ⟨57, true, (132093/1000000)⟩⟩, ⟨.polynomial 59, [83, 82, 16], ⟨23, true, (157017/500000)⟩⟩, ⟨.polynomial 24, [84, 9, 14], ⟨24, true, (488739/1000000)⟩⟩, ⟨.polynomial 25, [85, 9, 78], ⟨25, true, (381193/1000000)⟩⟩, ⟨.polynomial 66, [86, 20, 76], ⟨27, true, (30387/100000)⟩⟩, ⟨.polynomial 26, [87, 7, 76], ⟨29, true, (359329/1000000)⟩⟩, ⟨.polynomial 60, [13, 49, 33], ⟨14, false, (286003/500000)⟩⟩, ⟨.polynomial 27, [87, 10, 69], ⟨14, true, (68363/200000)⟩⟩]
def state52 : List Endpoint := [⟨14, true, (68363/200000)⟩, ⟨14, false, (286003/500000)⟩, ⟨29, true, (359329/1000000)⟩, ⟨27, true, (30387/100000)⟩, ⟨25, true, (381193/1000000)⟩, ⟨24, true, (488739/1000000)⟩, ⟨23, true, (157017/500000)⟩, ⟨57, true, (132093/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 67, [20, 81, 43], ⟨124, true, (181003/250000)⟩⟩, ⟨.polynomial 32, [82, 81, 17], ⟨127, true, (90047/250000)⟩⟩, ⟨.polynomial 33, [83, 81, 21], ⟨129, true, (412511/1000000)⟩⟩, ⟨.polynomial 73, [45, 21, 42], ⟨469, true, (44569/125000)⟩⟩, ⟨.polynomial 68, [6, 45], ⟨79, true, (9071/50000)⟩⟩, ⟨.polynomial 34, [5, 70], ⟨15, true, (22253/200000)⟩⟩, ⟨.polynomial 35, [4, 63], ⟨279, true, (157531/1000000)⟩⟩, ⟨.polynomial 70, [4, 47], ⟨179, true, (179847/1000000)⟩⟩]
def state53 : List Endpoint := [⟨179, true, (179847/1000000)⟩, ⟨279, true, (157531/1000000)⟩, ⟨15, true, (22253/200000)⟩, ⟨79, true, (9071/50000)⟩, ⟨469, true, (44569/125000)⟩, ⟨129, true, (412511/1000000)⟩, ⟨127, true, (90047/250000)⟩, ⟨124, true, (181003/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 36, [14], ⟨234, true, (157017/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [76, 32, 98, 99, 12, 22], ⟨67, true, (1477/12500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,4, true⟩, [77, 33, 99, 100, 76, 1], ⟨246, false, (10203/31250)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [78, 34, 100, 101, 11, 10, 89], ⟨146, true, (441551/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [79, 35, 101, 102, 100, 34, 45], ⟨467, true, (24891/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [80, 36, 102, 103, 7, 39, 88], ⟨156, true, (247617/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [80, 34, 29, 104, 20, 5], ⟨236, true, (128801/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [80, 88, 22, 103, 21, 6, 44], ⟨237, true, (342771/1000000)⟩⟩]
def state54 : List Endpoint := [⟨237, true, (342771/1000000)⟩, ⟨236, true, (128801/1000000)⟩, ⟨156, true, (247617/1000000)⟩, ⟨467, true, (24891/200000)⟩, ⟨146, true, (441551/1000000)⟩, ⟨246, false, (10203/31250)⟩, ⟨67, true, (1477/12500)⟩, ⟨234, true, (157017/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨237, true, (342771/1000000)⟩, ⟨236, true, (128801/1000000)⟩, ⟨156, true, (247617/1000000)⟩, ⟨467, true, (24891/200000)⟩, ⟨146, true, (441551/1000000)⟩, ⟨246, false, (10203/31250)⟩, ⟨67, true, (1477/12500)⟩, ⟨234, true, (157017/500000)⟩, ⟨179, true, (179847/1000000)⟩, ⟨279, true, (157531/1000000)⟩, ⟨79, true, (9071/50000)⟩, ⟨469, true, (44569/125000)⟩, ⟨129, true, (412511/1000000)⟩, ⟨127, true, (90047/250000)⟩, ⟨124, true, (181003/250000)⟩, ⟨14, true, (68363/200000)⟩, ⟨14, false, (286003/500000)⟩, ⟨29, true, (359329/1000000)⟩, ⟨25, true, (381193/1000000)⟩, ⟨24, true, (488739/1000000)⟩, ⟨136, true, (49243/250000)⟩, ⟨145, true, (150413/1000000)⟩, ⟨17, true, (31163/200000)⟩, ⟨37, true, (246789/1000000)⟩, ⟨167, true, (43547/250000)⟩, ⟨259, true, (139037/1000000)⟩, ⟨479, true, (98369/1000000)⟩, ⟨169, true, (226511/1000000)⟩, ⟨246, true, (38001/200000)⟩, ⟨149, true, (152617/1000000)⟩, ⟨569, true, (57787/500000)⟩, ⟨16, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 24, 25, 27, 29, 32, 33, 34, 35, 36, 37, 54, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [16, 50, 22, 68, 46, 32], ⟨27, false, (126529/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [17, 51, 23, 69, 20, 15], ⟨247, true, (7887/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [18, 52, 24, 70, 73, 42], ⟨127, false, (576363/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [44, 56, 65, 1, 62, 14, 33], ⟨679, true, (33743/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [44, 8, 65, 32, 29, 55, 53], ⟨569, true, (3631/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [45, 55, 18, 3, 30, 56, 54], ⟨579, true, (24471/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [43, 33, 65, 67, 13, 64, 62], ⟨346, true, (33633/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [44, 34, 66, 68, 47, 36], ⟨146, false, (113719/200000)⟩⟩]
def state55 : List Endpoint := [⟨146, false, (113719/200000)⟩, ⟨346, true, (33633/125000)⟩, ⟨579, true, (24471/250000)⟩, ⟨569, true, (3631/31250)⟩, ⟨679, true, (33743/250000)⟩, ⟨127, false, (576363/1000000)⟩, ⟨247, true, (7887/40000)⟩, ⟨27, false, (126529/250000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [0, 32, 11, 58, 47, 20, 67], ⟨279, false, (54473/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [1, 33, 12, 59, 67, 2], ⟨347, true, (27381/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [2, 34, 13, 60, 2], ⟨167, false, (17557/50000)⟩⟩, ⟨.polynomial 0, [81, 80, 12], ⟨23, true, (314801/1000000)⟩⟩, ⟨.polynomial 44, [82, 18, 72], ⟨27, true, (1901/6250)⟩⟩, ⟨.polynomial 47, [81, 23, 39], ⟨49, true, (372789/1000000)⟩⟩, ⟨.polynomial 48, [14, 76, 68], ⟨235, true, (528771/1000000)⟩⟩, ⟨.polynomial 49, [16, 76, 35], ⟨123, true, (418773/1000000)⟩⟩]
def state56 : List Endpoint := [⟨123, true, (418773/1000000)⟩, ⟨235, true, (528771/1000000)⟩, ⟨49, true, (372789/1000000)⟩, ⟨27, true, (1901/6250)⟩, ⟨23, true, (314801/1000000)⟩, ⟨167, false, (17557/50000)⟩, ⟨347, true, (27381/200000)⟩, ⟨279, false, (54473/125000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 61, [44, 77, 20], ⟨124, true, (181139/250000)⟩⟩, ⟨.polynomial 62, [15, 26, 43], ⟨249, true, (18123/40000)⟩⟩, ⟨.polynomial 50, [81, 79, 20], ⟨125, true, (433617/1000000)⟩⟩, ⟨.polynomial 52, [22, 45, 15], ⟨469, true, (89449/250000)⟩⟩, ⟨.polynomial 63, [90, 43, 7, 89, 67], ⟨67, true, (59111/500000)⟩⟩, ⟨.polynomial 53, [9, 49, 91, 28, 67], ⟨236, true, (32253/250000)⟩⟩, ⟨.polynomial 10, [41, 72, 90, 5, 38], ⟨247, true, (12329/62500)⟩⟩, ⟨.polynomial 55, [94, 81, 38, 7, 63], ⟨13, true, (41669/200000)⟩⟩]
def state57 : List Endpoint := [⟨13, true, (41669/200000)⟩, ⟨247, true, (12329/62500)⟩, ⟨236, true, (32253/250000)⟩, ⟨67, true, (59111/500000)⟩, ⟨469, true, (89449/250000)⟩, ⟨125, true, (433617/1000000)⟩, ⟨249, true, (18123/40000)⟩, ⟨124, true, (181139/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 11, [7, 73, 36, 45, 62], ⟨149, true, (154207/1000000)⟩⟩, ⟨.polynomial 56, [86, 5, 84, 29, 59], ⟨246, true, (95409/500000)⟩⟩, ⟨.polynomial 56, [87, 6, 85, 30, 31], ⟨169, true, (28461/125000)⟩⟩, ⟨.polynomial 71, [77, 23, 30, 35, 16], ⟨479, true, (9949/100000)⟩⟩, ⟨.polynomial 65, [10, 77, 40, 79, 64], ⟨259, true, (139857/1000000)⟩⟩, ⟨.polynomial 14, [90, 52, 89, 5, 42, 98, 76], ⟨167, true, (174951/1000000)⟩⟩, ⟨.polynomial 16, [37, 96, 88, 100, 13, 99, 73], ⟨46, true, (103077/500000)⟩⟩, ⟨.polynomial 57, [16, 97, 86, 101, 12, 100, 74], ⟨56, true, (24427/125000)⟩⟩]
def state58 : List Endpoint := [⟨56, true, (24427/125000)⟩, ⟨46, true, (103077/500000)⟩, ⟨167, true, (174951/1000000)⟩, ⟨259, true, (139857/1000000)⟩, ⟨479, true, (9949/100000)⟩, ⟨169, true, (28461/125000)⟩, ⟨246, true, (95409/500000)⟩, ⟨149, true, (154207/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 17, [39, 54, 90, 19, 16, 100, 72], ⟨37, true, (12377/50000)⟩⟩, ⟨.polynomial 18, [40, 98, 91, 50, 17, 19, 73], ⟨39, true, (385427/1000000)⟩⟩, ⟨.polynomial 19, [49, 96, 84, 52, 102, 15, 75], ⟨17, true, (38973/250000)⟩⟩, ⟨.polynomial 20, [4, 47, 15, 106, 21, 96, 75], ⟨69, true, (87271/500000)⟩⟩, ⟨.polynomial 69, [85, 13, 11, 98, 87, 49, 27], ⟨145, true, (75937/500000)⟩⟩, ⟨.polynomial 22, [20, 106, 52, 15, 108, 30, 83], ⟨136, true, (197833/1000000)⟩⟩, ⟨.polynomial 72, [26, 32, 4, 100, 55, 92, 80], ⟨57, true, (26581/200000)⟩⟩, ⟨.polynomial 59, [109, 108, 17], ⟨23, true, (78753/250000)⟩⟩]
def state59 : List Endpoint := [⟨23, true, (78753/250000)⟩, ⟨57, true, (26581/200000)⟩, ⟨136, true, (197833/1000000)⟩, ⟨145, true, (75937/500000)⟩, ⟨69, true, (87271/500000)⟩, ⟨17, true, (38973/250000)⟩, ⟨39, true, (385427/1000000)⟩, ⟨37, true, (12377/50000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨23, true, (78753/250000)⟩, ⟨57, true, (26581/200000)⟩, ⟨136, true, (197833/1000000)⟩, ⟨145, true, (75937/500000)⟩, ⟨69, true, (87271/500000)⟩, ⟨17, true, (38973/250000)⟩, ⟨37, true, (12377/50000)⟩, ⟨56, true, (24427/125000)⟩, ⟨46, true, (103077/500000)⟩, ⟨167, true, (174951/1000000)⟩, ⟨259, true, (139857/1000000)⟩, ⟨479, true, (9949/100000)⟩, ⟨169, true, (28461/125000)⟩, ⟨246, true, (95409/500000)⟩, ⟨149, true, (154207/1000000)⟩, ⟨247, true, (12329/62500)⟩, ⟨236, true, (32253/250000)⟩, ⟨67, true, (59111/500000)⟩, ⟨125, true, (433617/1000000)⟩, ⟨235, true, (528771/1000000)⟩, ⟨347, true, (27381/200000)⟩, ⟨146, false, (113719/200000)⟩, ⟨569, true, (3631/31250)⟩, ⟨679, true, (33743/250000)⟩, ⟨127, false, (576363/1000000)⟩, ⟨27, false, (126529/250000)⟩, ⟨467, true, (24891/200000)⟩, ⟨146, true, (441551/1000000)⟩, ⟨16, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 25, 30, 32, 35, 36, 37, 39, 43, 44, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 24, [67, 8, 13], ⟨24, true, (122493/250000)⟩⟩, ⟨.polynomial 25, [68, 8, 61], ⟨25, true, (47677/125000)⟩⟩, ⟨.polynomial 66, [69, 19, 59], ⟨27, true, (152111/500000)⟩⟩, ⟨.polynomial 26, [70, 7, 59], ⟨29, true, (180271/500000)⟩⟩, ⟨.polynomial 60, [12, 32, 25], ⟨14, false, (571209/1000000)⟩⟩, ⟨.polynomial 27, [70, 10, 52], ⟨14, true, (85473/250000)⟩⟩, ⟨.polynomial 67, [19, 64, 33], ⟨124, true, (725369/1000000)⟩⟩, ⟨.polynomial 32, [65, 64, 16], ⟨127, true, (360951/1000000)⟩⟩]
def state60 : List Endpoint := [⟨127, true, (360951/1000000)⟩, ⟨124, true, (725369/1000000)⟩, ⟨14, true, (85473/250000)⟩, ⟨14, false, (571209/1000000)⟩, ⟨29, true, (180271/500000)⟩, ⟨27, true, (152111/500000)⟩, ⟨25, true, (47677/125000)⟩, ⟨24, true, (122493/250000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 33, [66, 64, 20], ⟨129, true, (51711/125000)⟩⟩, ⟨.polynomial 73, [35, 20, 32], ⟨469, true, (358917/1000000)⟩⟩, ⟨.polynomial 68, [6, 35], ⟨79, true, (22771/125000)⟩⟩, ⟨.polynomial 34, [5, 53], ⟨15, true, (11129/100000)⟩⟩, ⟨.polynomial 35, [4, 46], ⟨279, true, (31573/200000)⟩⟩, ⟨.polynomial 70, [4, 37], ⟨179, true, (90307/500000)⟩⟩, ⟨.polynomial 36, [14], ⟨234, true, (78753/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [59, 31, 81, 82, 12, 21], ⟨67, true, (29599/250000)⟩⟩]
def state61 : List Endpoint := [⟨67, true, (29599/250000)⟩, ⟨234, true, (78753/250000)⟩, ⟨179, true, (90307/500000)⟩, ⟨279, true, (31573/200000)⟩, ⟨15, true, (11129/100000)⟩, ⟨79, true, (22771/125000)⟩, ⟨469, true, (358917/1000000)⟩, ⟨129, true, (51711/125000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 2,4, true⟩, [60, 32, 82, 83, 59, 1], ⟨246, false, (163143/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [61, 33, 83, 84, 11, 10, 72], ⟨146, true, (220943/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [62, 34, 84, 85, 83, 33, 38], ⟨467, true, (124793/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [63, 35, 85, 86, 7, 37, 71], ⟨156, true, (49529/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [63, 33, 28, 87, 20, 5], ⟨236, true, (64787/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [63, 71, 22, 86, 21, 6, 40], ⟨237, true, (171911/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [17, 69, 27, 87, 65, 51], ⟨27, false, (505859/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [18, 70, 28, 88, 22, 16], ⟨247, true, (12367/62500)⟩⟩]
def state62 : List Endpoint := [⟨247, true, (12367/62500)⟩, ⟨27, false, (505859/1000000)⟩, ⟨237, true, (171911/500000)⟩, ⟨236, true, (64787/500000)⟩, ⟨156, true, (49529/200000)⟩, ⟨467, true, (124793/1000000)⟩, ⟨146, true, (220943/500000)⟩, ⟨246, false, (163143/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [19, 71, 29, 89, 92, 61], ⟨127, false, (71993/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [63, 75, 84, 1, 81, 15, 47], ⟨679, true, (135491/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [63, 8, 84, 39, 36, 74, 72], ⟨569, true, (116623/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [64, 74, 19, 3, 37, 75, 73], ⟨579, true, (97971/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [62, 40, 84, 86, 13, 83, 81], ⟨346, true, (13487/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [63, 41, 85, 87, 66, 43], ⟨146, false, (284169/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [0, 39, 11, 77, 66, 21, 86], ⟨279, false, (434559/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [1, 40, 12, 78, 86, 2], ⟨347, true, (13733/100000)⟩⟩]
def state63 : List Endpoint := [⟨347, true, (13733/100000)⟩, ⟨279, false, (434559/1000000)⟩, ⟨146, false, (284169/500000)⟩, ⟨346, true, (13487/50000)⟩, ⟨579, true, (97971/1000000)⟩, ⟨569, true, (116623/1000000)⟩, ⟨679, true, (135491/1000000)⟩, ⟨127, false, (71993/125000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [2, 41, 13, 79, 2], ⟨167, false, (70109/200000)⟩⟩, ⟨.polynomial 0, [100, 99, 12], ⟨23, true, (157787/500000)⟩⟩, ⟨.polynomial 44, [101, 18, 91], ⟨27, true, (76099/250000)⟩⟩, ⟨.polynomial 47, [100, 24, 46], ⟨49, true, (187329/500000)⟩⟩, ⟨.polynomial 48, [14, 95, 87], ⟨235, true, (264911/500000)⟩⟩, ⟨.polynomial 49, [16, 95, 39], ⟨123, true, (420407/1000000)⟩⟩, ⟨.polynomial 61, [51, 96, 20], ⟨124, true, (90713/125000)⟩⟩, ⟨.polynomial 62, [15, 26, 50], ⟨249, true, (455227/1000000)⟩⟩]
def state64 : List Endpoint := [⟨249, true, (455227/1000000)⟩, ⟨124, true, (90713/125000)⟩, ⟨123, true, (420407/1000000)⟩, ⟨235, true, (264911/500000)⟩, ⟨49, true, (187329/500000)⟩, ⟨27, true, (76099/250000)⟩, ⟨23, true, (157787/500000)⟩, ⟨167, false, (70109/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨249, true, (455227/1000000)⟩, ⟨124, true, (90713/125000)⟩, ⟨123, true, (420407/1000000)⟩, ⟨235, true, (264911/500000)⟩, ⟨49, true, (187329/500000)⟩, ⟨27, true, (76099/250000)⟩, ⟨23, true, (157787/500000)⟩, ⟨167, false, (70109/200000)⟩, ⟨347, true, (13733/100000)⟩, ⟨279, false, (434559/1000000)⟩, ⟨146, false, (284169/500000)⟩, ⟨346, true, (13487/50000)⟩, ⟨579, true, (97971/1000000)⟩, ⟨569, true, (116623/1000000)⟩, ⟨679, true, (135491/1000000)⟩, ⟨127, false, (71993/125000)⟩, ⟨27, false, (505859/1000000)⟩, ⟨237, true, (171911/500000)⟩, ⟨156, true, (49529/200000)⟩, ⟨467, true, (124793/1000000)⟩, ⟨146, true, (220943/500000)⟩, ⟨246, false, (163143/500000)⟩, ⟨234, true, (78753/250000)⟩, ⟨179, true, (90307/500000)⟩, ⟨129, true, (51711/125000)⟩, ⟨127, true, (360951/1000000)⟩, ⟨14, true, (85473/250000)⟩, ⟨14, false, (571209/1000000)⟩, ⟨29, true, (180271/500000)⟩, ⟨25, true, (47677/125000)⟩, ⟨24, true, (122493/250000)⟩, ⟨145, true, (75937/500000)⟩, ⟨17, true, (38973/250000)⟩, ⟨37, true, (12377/50000)⟩, ⟨479, true, (9949/100000)⟩, ⟨246, true, (95409/500000)⟩, ⟨16, false, (3262/15625)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 25, 26, 31, 32, 34, 35, 36, 38, 39, 43, 45, 46, 51, 53, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 50, [67, 65, 18], ⟨125, true, (86729/200000)⟩⟩, ⟨.polynomial 52, [20, 35, 15], ⟨469, true, (179887/500000)⟩⟩, ⟨.polynomial 63, [76, 35, 7, 75, 53], ⟨67, true, (59217/500000)⟩⟩, ⟨.polynomial 53, [9, 38, 77, 25, 53], ⟨236, true, (129729/1000000)⟩⟩, ⟨.polynomial 10, [34, 58, 76, 5, 31], ⟨247, true, (197927/1000000)⟩⟩, ⟨.polynomial 55, [80, 67, 31, 7, 49], ⟨13, true, (209019/1000000)⟩⟩, ⟨.polynomial 11, [7, 59, 30, 37, 48], ⟨149, true, (31053/200000)⟩⟩, ⟨.polynomial 56, [72, 5, 70, 27, 45], ⟨246, true, (19137/100000)⟩⟩]
def state65 : List Endpoint := [⟨246, true, (19137/100000)⟩, ⟨149, true, (31053/200000)⟩, ⟨13, true, (209019/1000000)⟩, ⟨247, true, (197927/1000000)⟩, ⟨236, true, (129729/1000000)⟩, ⟨67, true, (59217/500000)⟩, ⟨469, true, (179887/500000)⟩, ⟨125, true, (86729/200000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 56, [73, 6, 71, 28, 29], ⟨169, true, (228493/1000000)⟩⟩, ⟨.polynomial 71, [63, 23, 28, 32, 16], ⟨479, true, (100243/1000000)⟩⟩, ⟨.polynomial 65, [10, 63, 34, 65, 50], ⟨259, true, (28079/200000)⟩⟩, ⟨.polynomial 14, [76, 44, 75, 5, 36, 84, 62], ⟨167, true, (8771/50000)⟩⟩, ⟨.polynomial 16, [34, 82, 74, 86, 13, 85, 59], ⟨46, true, (103227/500000)⟩⟩, ⟨.polynomial 57, [16, 83, 72, 87, 12, 86, 60], ⟨56, true, (12223/62500)⟩⟩, ⟨.polynomial 17, [36, 46, 76, 19, 16, 86, 58], ⟨37, true, (24803/100000)⟩⟩, ⟨.polynomial 18, [37, 84, 77, 43, 17, 19, 59], ⟨39, true, (38771/100000)⟩⟩]
def state66 : List Endpoint := [⟨39, true, (38771/100000)⟩, ⟨37, true, (24803/100000)⟩, ⟨56, true, (12223/62500)⟩, ⟨46, true, (103227/500000)⟩, ⟨167, true, (8771/50000)⟩, ⟨259, true, (28079/200000)⟩, ⟨479, true, (100243/1000000)⟩, ⟨169, true, (228493/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 19, [42, 82, 70, 45, 88, 15, 61], ⟨17, true, (155937/1000000)⟩⟩, ⟨.polynomial 20, [4, 41, 15, 92, 21, 82, 61], ⟨69, true, (21921/125000)⟩⟩, ⟨.polynomial 69, [71, 13, 11, 84, 73, 43, 27], ⟨145, true, (152833/1000000)⟩⟩, ⟨.polynomial 22, [20, 92, 45, 15, 94, 30, 69], ⟨136, true, (12403/62500)⟩⟩, ⟨.polynomial 72, [26, 32, 4, 86, 48, 78, 66], ⟨57, true, (66737/500000)⟩⟩, ⟨.polynomial 74, [22, 33, 14, 87, 45, 78, 64], ⟨157, true, (35371/250000)⟩⟩, ⟨.polynomial 59, [96, 95, 18], ⟨23, true, (315729/1000000)⟩⟩, ⟨.polynomial 24, [97, 10, 15], ⟨24, true, (61353/125000)⟩⟩]
def state67 : List Endpoint := [⟨24, true, (61353/125000)⟩, ⟨23, true, (315729/1000000)⟩, ⟨157, true, (35371/250000)⟩, ⟨57, true, (66737/500000)⟩, ⟨136, true, (12403/62500)⟩, ⟨145, true, (152833/1000000)⟩, ⟨69, true, (21921/125000)⟩, ⟨17, true, (155937/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 25, [98, 10, 91], ⟨25, true, (5962/15625)⟩⟩, ⟨.polynomial 66, [99, 22, 89], ⟨27, true, (152217/500000)⟩⟩, ⟨.polynomial 26, [100, 8, 89], ⟨29, true, (45171/125000)⟩⟩, ⟨.polynomial 60, [14, 63, 37], ⟨14, false, (142663/250000)⟩⟩, ⟨.polynomial 27, [100, 11, 82], ⟨14, true, (341937/1000000)⟩⟩, ⟨.polynomial 67, [21, 94, 49], ⟨124, true, (45391/62500)⟩⟩, ⟨.polynomial 32, [95, 94, 18], ⟨127, true, (18071/50000)⟩⟩, ⟨.polynomial 33, [96, 94, 22], ⟨129, true, (414493/1000000)⟩⟩]
def state68 : List Endpoint := [⟨129, true, (414493/1000000)⟩, ⟨127, true, (18071/50000)⟩, ⟨124, true, (45391/62500)⟩, ⟨14, true, (341937/1000000)⟩, ⟨14, false, (142663/250000)⟩, ⟨29, true, (45171/125000)⟩, ⟨27, true, (152217/500000)⟩, ⟨25, true, (5962/15625)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨129, true, (414493/1000000)⟩, ⟨127, true, (18071/50000)⟩, ⟨124, true, (45391/62500)⟩, ⟨14, true, (341937/1000000)⟩, ⟨14, false, (142663/250000)⟩, ⟨29, true, (45171/125000)⟩, ⟨27, true, (152217/500000)⟩, ⟨25, true, (5962/15625)⟩, ⟨24, true, (61353/125000)⟩, ⟨23, true, (315729/1000000)⟩, ⟨157, true, (35371/250000)⟩, ⟨57, true, (66737/500000)⟩, ⟨136, true, (12403/62500)⟩, ⟨145, true, (152833/1000000)⟩, ⟨17, true, (155937/1000000)⟩, ⟨37, true, (24803/100000)⟩, ⟨46, true, (103227/500000)⟩, ⟨167, true, (8771/50000)⟩, ⟨259, true, (28079/200000)⟩, ⟨479, true, (100243/1000000)⟩, ⟨169, true, (228493/1000000)⟩, ⟨246, true, (19137/100000)⟩, ⟨149, true, (31053/200000)⟩, ⟨247, true, (197927/1000000)⟩, ⟨236, true, (129729/1000000)⟩, ⟨125, true, (86729/200000)⟩, ⟨235, true, (264911/500000)⟩, ⟨347, true, (13733/100000)⟩, ⟨569, true, (116623/1000000)⟩, ⟨679, true, (135491/1000000)⟩, ⟨127, false, (71993/125000)⟩, ⟨27, false, (505859/1000000)⟩, ⟨237, true, (171911/500000)⟩, ⟨467, true, (124793/1000000)⟩, ⟨16, false, (3262/15625)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 19, 20, 21, 22, 23, 24, 25, 27, 28, 31, 35, 40, 45, 46, 47, 48, 49, 51, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 73, [33, 19, 29], ⟨469, true, (360527/1000000)⟩⟩, ⟨.polynomial 68, [6, 32], ⟨79, true, (45669/250000)⟩⟩, ⟨.polynomial 34, [5, 49], ⟨15, true, (22261/200000)⟩⟩, ⟨.polynomial 75, [35, 38], ⟨278, true, (52027/200000)⟩⟩, ⟨.polynomial 35, [5, 43], ⟨279, true, (15807/100000)⟩⟩, ⟨.polynomial 70, [5, 35], ⟨179, true, (36227/200000)⟩⟩, ⟨.polynomial 36, [15], ⟨234, true, (315729/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [56, 31, 78, 79, 13, 22], ⟨67, true, (118547/1000000)⟩⟩]
def state69 : List Endpoint := [⟨67, true, (118547/1000000)⟩, ⟨234, true, (315729/1000000)⟩, ⟨179, true, (36227/200000)⟩, ⟨279, true, (15807/100000)⟩, ⟨278, true, (52027/200000)⟩, ⟨15, true, (22261/200000)⟩, ⟨79, true, (45669/250000)⟩, ⟨469, true, (360527/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 2,4, true⟩, [57, 32, 79, 80, 56, 1], ⟨246, false, (81533/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [58, 33, 80, 81, 12, 11, 69], ⟨146, true, (221051/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [59, 34, 81, 82, 80, 33, 37], ⟨467, true, (125027/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [60, 35, 82, 83, 8, 36, 68], ⟨156, true, (12383/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [60, 33, 28, 84, 21, 5], ⟨236, true, (130121/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [60, 68, 24, 83, 22, 6, 39], ⟨237, true, (68917/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [18, 66, 28, 84, 22, 16], ⟨247, true, (198349/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [58, 70, 79, 0, 76, 14, 43], ⟨679, true, (16981/125000)⟩⟩]
def state70 : List Endpoint := [⟨679, true, (16981/125000)⟩, ⟨247, true, (198349/1000000)⟩, ⟨237, true, (68917/200000)⟩, ⟨236, true, (130121/1000000)⟩, ⟨156, true, (12383/50000)⟩, ⟨467, true, (125027/1000000)⟩, ⟨146, true, (221051/500000)⟩, ⟨246, false, (81533/250000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [58, 68, 17, 1, 34, 69, 67], ⟨579, true, (24507/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [56, 37, 78, 80, 10, 77, 75], ⟨346, true, (270223/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [57, 38, 79, 81, 60, 40], ⟨146, false, (568167/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [58, 39, 80, 82, 83, 29, 2], ⟨567, true, (50823/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [1, 37, 9, 72, 1], ⟨167, false, (17507/50000)⟩⟩, ⟨.polynomial 0, [93, 92, 8], ⟨23, true, (316121/1000000)⟩⟩, ⟨.polynomial 44, [94, 14, 84], ⟨27, true, (304547/1000000)⟩⟩, ⟨.polynomial 47, [93, 21, 42], ⟨49, true, (375919/1000000)⟩⟩]
def state71 : List Endpoint := [⟨49, true, (375919/1000000)⟩, ⟨27, true, (304547/1000000)⟩, ⟨23, true, (316121/1000000)⟩, ⟨167, false, (17507/50000)⟩, ⟨567, true, (50823/500000)⟩, ⟨146, false, (568167/1000000)⟩, ⟨346, true, (270223/1000000)⟩, ⟨579, true, (24507/250000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 48, [10, 88, 80], ⟨235, true, (106117/200000)⟩⟩, ⟨.polynomial 49, [12, 88, 37], ⟨123, true, (421569/1000000)⟩⟩, ⟨.polynomial 61, [47, 89, 16], ⟨124, true, (90809/125000)⟩⟩, ⟨.polynomial 62, [12, 22, 46], ⟨249, true, (228331/500000)⟩⟩, ⟨.polynomial 50, [93, 91, 16], ⟨125, true, (21683/50000)⟩⟩, ⟨.polynomial 76, [93, 25, 79], ⟨258, true, (89227/200000)⟩⟩, ⟨.polynomial 77, [85, 19, 10], ⟨456, true, (319673/1000000)⟩⟩, ⟨.polynomial 52, [20, 50, 15], ⟨469, true, (180559/500000)⟩⟩]
def state72 : List Endpoint := [⟨469, true, (180559/500000)⟩, ⟨456, true, (319673/1000000)⟩, ⟨258, true, (89227/200000)⟩, ⟨125, true, (21683/50000)⟩, ⟨249, true, (228331/500000)⟩, ⟨124, true, (90809/125000)⟩, ⟨123, true, (421569/1000000)⟩, ⟨235, true, (106117/200000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨469, true, (180559/500000)⟩, ⟨456, true, (319673/1000000)⟩, ⟨258, true, (89227/200000)⟩, ⟨125, true, (21683/50000)⟩, ⟨249, true, (228331/500000)⟩, ⟨124, true, (90809/125000)⟩, ⟨123, true, (421569/1000000)⟩, ⟨235, true, (106117/200000)⟩, ⟨49, true, (375919/1000000)⟩, ⟨27, true, (304547/1000000)⟩, ⟨23, true, (316121/1000000)⟩, ⟨167, false, (17507/50000)⟩, ⟨146, false, (568167/1000000)⟩, ⟨346, true, (270223/1000000)⟩, ⟨579, true, (24507/250000)⟩, ⟨679, true, (16981/125000)⟩, ⟨467, true, (125027/1000000)⟩, ⟨146, true, (221051/500000)⟩, ⟨246, false, (81533/250000)⟩, ⟨234, true, (315729/1000000)⟩, ⟨179, true, (36227/200000)⟩, ⟨79, true, (45669/250000)⟩, ⟨129, true, (414493/1000000)⟩, ⟨127, true, (18071/50000)⟩, ⟨14, true, (341937/1000000)⟩, ⟨29, true, (45171/125000)⟩, ⟨25, true, (5962/15625)⟩, ⟨145, true, (152833/1000000)⟩, ⟨37, true, (24803/100000)⟩, ⟨246, true, (19137/100000)⟩, ⟨16, false, (3262/15625)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 21, 22, 23, 25, 26, 30, 32, 33, 35, 37, 39, 45, 47, 53, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 63, [64, 28, 9, 63, 45], ⟨67, true, (118571/1000000)⟩⟩, ⟨.polynomial 53, [11, 30, 65, 20, 45], ⟨236, true, (13023/100000)⟩⟩, ⟨.polynomial 55, [67, 55, 26, 8, 40], ⟨13, true, (104747/500000)⟩⟩, ⟨.polynomial 11, [8, 49, 25, 30, 39], ⟨149, true, (155969/1000000)⟩⟩, ⟨.polynomial 56, [60, 4, 58, 21, 36], ⟨246, true, (95871/500000)⟩⟩, ⟨.polynomial 56, [61, 5, 59, 22, 23], ⟨169, true, (114523/500000)⟩⟩, ⟨.polynomial 71, [53, 21, 22, 26, 17], ⟨479, true, (100761/1000000)⟩⟩, ⟨.polynomial 65, [11, 53, 29, 55, 41], ⟨259, true, (140757/1000000)⟩⟩]
def state73 : List Endpoint := [⟨259, true, (140757/1000000)⟩, ⟨479, true, (100761/1000000)⟩, ⟨169, true, (114523/500000)⟩, ⟨246, true, (95871/500000)⟩, ⟨149, true, (155969/1000000)⟩, ⟨13, true, (104747/500000)⟩, ⟨236, true, (13023/100000)⟩, ⟨67, true, (118571/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 14, [64, 36, 63, 5, 31, 71, 53], ⟨167, true, (10983/62500)⟩⟩, ⟨.polynomial 16, [28, 69, 62, 73, 14, 72, 50], ⟨46, true, (206663/1000000)⟩⟩, ⟨.polynomial 18, [29, 69, 63, 35, 16, 18, 48], ⟨39, true, (389289/1000000)⟩⟩, ⟨.polynomial 19, [35, 68, 58, 37, 73, 14, 50], ⟨17, true, (31193/200000)⟩⟩, ⟨.polynomial 20, [2, 34, 12, 77, 20, 68, 50], ⟨69, true, (175933/1000000)⟩⟩, ⟨.polynomial 22, [18, 76, 37, 11, 78, 26, 57], ⟨136, true, (99437/500000)⟩⟩, ⟨.polynomial 72, [24, 28, 3, 71, 39, 65, 54], ⟨57, true, (66933/500000)⟩⟩, ⟨.polynomial 74, [20, 29, 11, 72, 37, 65, 52], ⟨157, true, (141777/1000000)⟩⟩]
def state74 : List Endpoint := [⟨157, true, (141777/1000000)⟩, ⟨57, true, (66933/500000)⟩, ⟨136, true, (99437/500000)⟩, ⟨69, true, (175933/1000000)⟩, ⟨17, true, (31193/200000)⟩, ⟨39, true, (389289/1000000)⟩, ⟨46, true, (206663/1000000)⟩, ⟨167, true, (10983/62500)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨157, true, (141777/1000000)⟩, ⟨57, true, (66933/500000)⟩, ⟨136, true, (99437/500000)⟩, ⟨69, true, (175933/1000000)⟩, ⟨17, true, (31193/200000)⟩, ⟨46, true, (206663/1000000)⟩, ⟨167, true, (10983/62500)⟩, ⟨259, true, (140757/1000000)⟩, ⟨479, true, (100761/1000000)⟩, ⟨169, true, (114523/500000)⟩, ⟨246, true, (95871/500000)⟩, ⟨236, true, (13023/100000)⟩, ⟨67, true, (118571/1000000)⟩, ⟨456, true, (319673/1000000)⟩, ⟨258, true, (89227/200000)⟩, ⟨235, true, (106117/200000)⟩, ⟨146, false, (568167/1000000)⟩, ⟨146, true, (221051/500000)⟩, ⟨234, true, (315729/1000000)⟩, ⟨79, true, (45669/250000)⟩, ⟨16, false, (3262/15625)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 14, 15, 17, 18, 23, 28, 33, 35, 37, 46, 47, 49, 51, 54, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 59, [45, 44, 11], ⟨23, true, (31623/100000)⟩⟩, ⟨.polynomial 59, [29, 45, 12], ⟨26, false, (210177/1000000)⟩⟩, ⟨.polynomial 24, [47, 7, 12], ⟨24, true, (98281/200000)⟩⟩, ⟨.polynomial 66, [48, 15, 40], ⟨27, true, (304571/1000000)⟩⟩, ⟨.polynomial 26, [49, 7, 40], ⟨29, true, (361933/1000000)⟩⟩, ⟨.polynomial 60, [10, 25, 21], ⟨14, false, (17821/31250)⟩⟩, ⟨.polynomial 27, [49, 10, 36], ⟨14, true, (68393/200000)⟩⟩, ⟨.polynomial 28, [50, 26, 15], ⟨49, true, (376437/1000000)⟩⟩]
def state75 : List Endpoint := [⟨49, true, (376437/1000000)⟩, ⟨14, true, (68393/200000)⟩, ⟨14, false, (17821/31250)⟩, ⟨29, true, (361933/1000000)⟩, ⟨27, true, (304571/1000000)⟩, ⟨24, true, (98281/200000)⟩, ⟨26, false, (210177/1000000)⟩, ⟨23, true, (31623/100000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 78, [26, 29, 43], ⟨248, true, (159729/1000000)⟩⟩, ⟨.polynomial 67, [19, 47, 26], ⟨124, true, (181711/250000)⟩⟩, ⟨.polynomial 32, [48, 47, 16], ⟨127, true, (5652/15625)⟩⟩, ⟨.polynomial 33, [49, 47, 20], ⟨129, true, (207523/500000)⟩⟩, ⟨.polynomial 36, [11], ⟨234, true, (31623/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [40, 23, 18, 58, 12, 0], ⟨236, true, (65249/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [40, 47, 15, 57, 13, 1, 29], ⟨237, true, (345121/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [9, 45, 19, 58, 12, 5], ⟨247, true, (12417/62500)⟩⟩]
def state76 : List Endpoint := [⟨247, true, (12417/62500)⟩, ⟨237, true, (345121/1000000)⟩, ⟨236, true, (65249/500000)⟩, ⟨234, true, (31623/100000)⟩, ⟨129, true, (207523/500000)⟩, ⟨127, true, (5652/15625)⟩, ⟨124, true, (181711/250000)⟩, ⟨248, true, (159729/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [41, 50, 55, 1, 7, 51, 48], ⟨478, true, (101241/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [41, 47, 6, 1, 24, 48, 46], ⟨579, true, (98067/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [41, 27, 54, 56, 57, 18, 0], ⟨567, true, (101699/1000000)⟩⟩]
def state77 : List Endpoint := [⟨567, true, (101699/1000000)⟩, ⟨579, true, (98067/1000000)⟩, ⟨478, true, (101241/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-31623/100000),[])]
def factor1 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-361933/1000000),[])]
def factor2 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-376437/1000000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[0]), ((-68393/200000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-31623/100000),[])]
def factor8 : Polynomial := [(1,[2]), (-1,[1]), ((-106117/200000),[])]
def factor9 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-89227/200000),[])]
def factor10 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-207523/500000),[])]
def factor11 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6]), ((210177/1000000),[])]
def factor14 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-65249/500000),[])]
def factor15 : Polynomial := [(-1,[2, 7]), (1,[1, 7]), ((247407/1000000),[])]
def factor16 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((680327/1000000),[]), (1,[3, 6])]
def factor17 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-114523/500000),[])]
def factor18 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-99437/500000),[])]
def factor20 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-95871/500000),[])]
def factor21 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-304571/1000000),[])]
def factor22 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-345121/1000000),[])]
def factor23 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-101241/1000000),[])]
def factor24 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((907/1000),[]), (1,[3, 8])]
def factor25 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-98067/1000000),[])]
def factor26 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-31193/200000),[])]
def factor27 : Polynomial := [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-101699/1000000),[])]
def factor29 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor32 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor35 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[2]),(-1,[4])]
def factor37 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (31623/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((31623/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (361933/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((361933/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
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
  · have he := hb (⟨49, true, (376437/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((376437/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (68393/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((68393/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨234, true, (31623/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((31623/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (106117/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((106117/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨258, true, (89227/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((89227/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (207523/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((207523/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨26, false, (210177/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,6)) ≤ (((210177/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (65249/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((65249/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, false, (247407/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,3,6)) ≤ (((247407/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨456, true, (319673/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((319673/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (114523/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((114523/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (99437/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((99437/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (95871/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((95871/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨27, true, (304571/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((304571/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (345121/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((345121/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (101241/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((101241/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (98067/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((98067/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (31193/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((31193/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (101699/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((101699/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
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
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((426279/1000000),(242661/500000)), ((288911/1000000),(65417/200000)), ((818083/1000000),(33247/40000)), ((167541/250000),(354903/500000)), ((818083/1000000),(33247/40000)), ((761931/1000000),(769651/1000000)), ((250191/1000000),(69461/250000)), ((198251/1000000),(8613/31250)), ((2109/3125),(782697/1000000)), ((553637/1000000),(67649/100000)), ((13786/15625),1), ((79471/500000),(24823/125000)), ((5343/12500),(110133/250000)), ((492067/500000),1)]

def box0 : Box := [((209983/500000),(31657/55000)), ((203711/1000000),(65417/200000)), ((134583/200000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((140859/200000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((96907/250000),(31657/55000)), ((49883/62500),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(209983/500000)⟩, ⟨0,1,false,(65417/200000)⟩, ⟨0,2,true,(134583/200000)⟩, ⟨1,12,true,(96907/250000)⟩, ⟨1,13,true,(669253/1000000)⟩, ⟨2,1,true,(203711/1000000)⟩, ⟨2,5,true,(140859/200000)⟩, ⟨3,13,true,(49883/62500)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((209983/500000),(53453/100000)), ((203711/1000000),(65417/200000)), ((91787/125000),(220/251)), ((29377/62500),(220/251)), ((547963/1000000),(220/251)), ((761931/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((87179/125000),1), ((138231/1000000),(31657/55000)), ((5343/12500),(31657/55000)), ((49883/62500),1)]
def cutGroup1 : List Cut := [⟨4,0,false,(53453/100000)⟩, ⟨4,5,true,(761931/1000000)⟩, ⟨5,4,true,(547963/1000000)⟩, ⟨6,11,true,(138231/1000000)⟩, ⟨7,3,true,(29377/62500)⟩, ⟨8,2,true,(91787/125000)⟩, ⟨9,10,true,(87179/125000)⟩, ⟨10,12,true,(5343/12500)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((209983/500000),(53453/100000)), ((203711/1000000),(65417/200000)), ((91787/125000),(874029/1000000)), ((122061/250000),(220/251)), ((818083/1000000),(220/251)), ((761931/1000000),(396449/500000)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((13786/15625),1), ((138231/1000000),(526481/1000000)), ((5343/12500),(485851/1000000)), ((492067/500000),1)]
def cutGroup2 : List Cut := [⟨11,2,false,(874029/1000000)⟩, ⟨11,3,true,(122061/250000)⟩, ⟨11,10,true,(13786/15625)⟩, ⟨11,11,false,(526481/1000000)⟩, ⟨12,4,true,(818083/1000000)⟩, ⟨12,5,false,(396449/500000)⟩, ⟨12,12,false,(485851/1000000)⟩, ⟨12,13,true,(492067/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((209983/500000),(53453/100000)), ((203711/1000000),(65417/200000)), ((91787/125000),(874029/1000000)), ((122061/250000),(750681/1000000)), ((818083/1000000),(220/251)), ((761931/1000000),(396449/500000)), ((399/1600),(40861/100000)), ((4867/25000),(65743/125000)), ((31/251),(220/251)), ((31/251),(220/251)), ((13786/15625),1), ((138231/1000000),(526481/1000000)), ((5343/12500),(485851/1000000)), ((492067/500000),1)]
def cutGroup3 : List Cut := [⟨13,6,false,(182839/250000)⟩, ⟨14,7,true,(4867/25000)⟩, ⟨15,7,false,(121513/200000)⟩, ⟨16,3,false,(750681/1000000)⟩, ⟨16,6,false,(29981/62500)⟩, ⟨17,7,false,(65743/125000)⟩, ⟨18,6,true,(399/1600)⟩, ⟨19,6,false,(40861/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((209983/500000),(53453/100000)), ((203711/1000000),(65417/200000)), ((91787/125000),(874029/1000000)), ((122061/250000),(750681/1000000)), ((818083/1000000),(220/251)), ((761931/1000000),(396449/500000)), ((399/1600),(200887/500000)), ((198251/1000000),(169567/500000)), ((18027/50000),(16237/20000)), ((514861/1000000),(156323/200000)), ((13786/15625),1), ((138231/1000000),(526481/1000000)), ((5343/12500),(485851/1000000)), ((492067/500000),1)]
def cutGroup4 : List Cut := [⟨19,7,false,(169567/500000)⟩, ⟨20,6,false,(200887/500000)⟩, ⟨20,7,true,(198251/1000000)⟩, ⟨21,8,true,(18027/50000)⟩, ⟨22,9,true,(514861/1000000)⟩, ⟨23,8,false,(858873/1000000)⟩, ⟨24,8,false,(16237/20000)⟩, ⟨25,9,false,(156323/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((426279/1000000),(53453/100000)), ((203711/1000000),(65417/200000)), ((91787/125000),(874029/1000000)), ((122061/250000),(750681/1000000)), ((818083/1000000),(220/251)), ((761931/1000000),(396449/500000)), ((250191/1000000),(187939/500000)), ((198251/1000000),(8613/31250)), ((138621/250000),(16237/20000)), ((514861/1000000),(67649/100000)), ((13786/15625),1), ((138231/1000000),(526481/1000000)), ((5343/12500),(485851/1000000)), ((492067/500000),1)]
def cutGroup5 : List Cut := [⟨26,8,true,(104553/250000)⟩, ⟨27,8,true,(422211/1000000)⟩, ⟨28,8,true,(138621/250000)⟩, ⟨29,9,false,(67649/100000)⟩, ⟨30,0,true,(426279/1000000)⟩, ⟨30,6,false,(187939/500000)⟩, ⟨30,7,false,(8613/31250)⟩, ⟨31,6,true,(250191/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((426279/1000000),(53453/100000)), ((288911/1000000),(65417/200000)), ((818083/1000000),(874029/1000000)), ((122061/250000),(354903/500000)), ((818083/1000000),(874029/1000000)), ((761931/1000000),(396449/500000)), ((250191/1000000),(69461/250000)), ((198251/1000000),(8613/31250)), ((2109/3125),(782697/1000000)), ((553637/1000000),(67649/100000)), ((13786/15625),1), ((138231/1000000),(526481/1000000)), ((5343/12500),(485851/1000000)), ((492067/500000),1)]
def cutGroup6 : List Cut := [⟨32,1,true,(288911/1000000)⟩, ⟨32,6,false,(69461/250000)⟩, ⟨33,8,false,(782697/1000000)⟩, ⟨34,3,false,(354903/500000)⟩, ⟨34,9,true,(553637/1000000)⟩, ⟨35,8,true,(2109/3125)⟩, ⟨36,2,true,(818083/1000000)⟩, ⟨36,4,false,(874029/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨37,11,true,(79471/500000)⟩, ⟨38,2,false,(33247/40000)⟩, ⟨38,3,true,(167541/250000)⟩, ⟨38,11,false,(24823/125000)⟩, ⟨39,4,false,(33247/40000)⟩, ⟨40,5,false,(769651/1000000)⟩, ⟨40,12,false,(110133/250000)⟩, ⟨41,0,false,(242661/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) :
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
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor0.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor0 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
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
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hkept6 := retain_endpoints hstate5 retainChecked6
  have hstate6 := replayWithCorners_sound hs hx hr hkept6 checked6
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
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  exact coordinate_false p hs hstate77

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rpmmmp
